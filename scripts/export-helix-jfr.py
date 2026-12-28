#!/usr/bin/env python3
"""Clean-room JFR v2.0 (.jfr) offline exporter for Scala Native Helix GC.

Converts Helix GC telemetry into a standard Flight Recorder v2.0 binary file
(`FLR\\0`) readable by YourKit GUI / YourKit MCP Server, JDK Mission Control
(JMC), IntelliJ IDEA Profiler, and the standard `jfr` CLI (`jfr summary`,
`jfr print`, `jfr metadata`).

Note: This is an offline GC/safepoint telemetry exporter (no CPU stack-trace
sampling); standard `jdk.*` GC/safepoint events include `eventThread`
(`java.lang.Thread`) and standard `jdk.types.VirtualSpace` heap summaries,
while omitting `stackTrace`.

Supported inputs (any combination, at least one required):
  --stats-csv <path>      GC_STATS_FILE CSV (`event_type,phase,start_ns,ttsp_ns,work_ns,time_ns`)
  --diag-log <path>       Stderr log containing `[HELIX_DIAG_STW]` micro-breakdowns
  --ftrace <path>         Linux `GC_HELIX_FTRACE_PATH` capture (`B|`, `E|`, `I|`)
  --signpost-xml <path>   macOS `xctrace export` XML for `os-signpost` table
  --perfetto <path>       Perfetto / Chrome Trace Event JSON (`GC_HELIX_PERFETTO_PATH`)

Zero external dependencies (Python 3 stdlib only). Apache-2.0 clean-room.
"""

from __future__ import annotations

import argparse
import csv
import json
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import time
import xml.etree.ElementTree as ET
from collections import deque
from dataclasses import dataclass, field
from pathlib import Path
from typing import Deque, Dict, List, Optional, Sequence, Tuple


# =============================================================================
# JFR v2.0 Wire Primitives (Clean-Room LEB128 + Chunk / Metadata / ConstantPool)
# =============================================================================

JFR_MAGIC = b"FLR\x00"
JFR_MAJOR = 2
JFR_MINOR = 0
JFR_FEATURE_COMPRESSED_INTS = 1

JFR_STR_NULL = 0
JFR_STR_EMPTY = 1
JFR_STR_CONST_POOL = 2
JFR_STR_UTF8 = 3

# Built-in primitive & standard type IDs (start at 2 so 0=Metadata and
# 1=Checkpoint stay strictly reserved per JFR v2.0 spec)
TYPE_BYTE = 2
TYPE_CHAR = 3
TYPE_DOUBLE = 4
TYPE_FLOAT = 5
TYPE_INT = 6
TYPE_LONG = 7
TYPE_SHORT = 8
TYPE_BOOLEAN = 9
TYPE_STRING = 10

# Annotation base & standard annotations
TYPE_ANNOTATION_SUPER = 19
ANNO_NAME = 20
ANNO_LABEL = 21
ANNO_DESCRIPTION = 22
ANNO_CATEGORY = 23
ANNO_TIMESTAMP = 24
ANNO_TIMESPAN = 25
ANNO_DATA_AMOUNT = 26
ANNO_UNSIGNED = 27
ANNO_CONTENT_TYPE = 28
ANNO_RELATION = 29
ANNO_MEMORY_ADDRESS = 30

# Base event supertype & constant-pool / struct value types
TYPE_EVENT_SUPER = 40
TYPE_GC_NAME = 41
TYPE_GC_CAUSE = 42
TYPE_GC_WHEN = 43
TYPE_VIRTUAL_SPACE = 44
TYPE_THREAD = 45

# Standard JFR event types (recognized by YourKit / JMC / IDEA)
EVT_GARBAGE_COLLECTION = 100
EVT_GC_PHASE_PAUSE = 101
EVT_GC_PHASE_CONCURRENT = 102
EVT_SAFEPOINT_BEGIN = 103
EVT_GC_HEAP_SUMMARY = 104

# Helix-specific forensic event types (rich sub-phase & straggler attribution)
EVT_HELIX_SLOW_STW = 110
EVT_HELIX_STRAGGLER = 111
EVT_HELIX_STW_SUMMARY = 112
EVT_HELIX_NATIVE_MEMORY = 113
EVT_HELIX_ALLOC_STALL = 114


def encode_uvarint(value: int) -> bytes:
    """Encode an unsigned 64-bit integer using JFR v2.0 LEB128 (up to 9 bytes)."""
    if value < 0:
        value &= (1 << 64) - 1
    out = bytearray()
    for _ in range(8):
        b = value & 0x7F
        value >>= 7
        if value == 0:
            out.append(b)
            return bytes(out)
        out.append(b | 0x80)
    out.append(value & 0xFF)
    return bytes(out)


def encode_u32_varint(value: int) -> bytes:
    """Encode a 32-bit JFR TYPE_INT varint (clamped to [0, 0xFFFFFFFF], <= 5 bytes)."""
    if value < 0:
        value = 0
    elif value > 0xFFFFFFFF:
        value = 0xFFFFFFFF
    return encode_uvarint(value)


def encode_svarint(value: int) -> bytes:
    """Encode a signed 64-bit integer in JFR compressed int form."""
    if value < 0:
        value &= (1 << 64) - 1
    return encode_uvarint(value)


def encode_string_utf8(s: Optional[str]) -> bytes:
    if s is None:
        return bytes([JFR_STR_NULL])
    if s == "":
        return bytes([JFR_STR_EMPTY])
    raw = s.encode("utf-8")
    return bytes([JFR_STR_UTF8]) + encode_uvarint(len(raw)) + raw


def wrap_event_record(type_id: int, payload: bytes) -> bytes:
    """Wrap a JFR event record with its self-inclusive varint size prefix."""
    body = encode_uvarint(type_id) + payload
    # Compute fixed-point size including the varint length prefix itself.
    size_len = 1
    while True:
        total = len(body) + size_len
        prefix = encode_uvarint(total)
        if len(prefix) == size_len:
            return prefix + body
        size_len = len(prefix)


class MetadataElement:
    def __init__(
        self,
        name: str,
        attrs: Optional[Dict[str, str]] = None,
        children: Optional[List["MetadataElement"]] = None,
    ) -> None:
        self.name = name
        self.attrs = attrs or {}
        self.children = children or []

    def add(self, child: "MetadataElement") -> "MetadataElement":
        self.children.append(child)
        return child


def _collect_strings(elem: MetadataElement, table: List[str], index: Dict[str, int]) -> None:
    def intern(s: str) -> int:
        idx = index.get(s)
        if idx is None:
            idx = len(table)
            table.append(s)
            index[s] = idx
        return idx

    intern(elem.name)
    for k, v in elem.attrs.items():
        intern(k)
        intern(v)
    for ch in elem.children:
        _collect_strings(ch, table, index)


def _encode_element(elem: MetadataElement, index: Dict[str, int], out: bytearray) -> None:
    out.extend(encode_uvarint(index[elem.name]))
    out.extend(encode_uvarint(len(elem.attrs)))
    for k, v in elem.attrs.items():
        out.extend(encode_uvarint(index[k]))
        out.extend(encode_uvarint(index[v]))
    out.extend(encode_uvarint(len(elem.children)))
    for ch in elem.children:
        _encode_element(ch, index, out)


def _cls(
    type_id: int,
    name: str,
    super_type: Optional[str] = None,
    simple_type: bool = False,
    annotations: Optional[Sequence[Tuple[int, Optional[str]]]] = None,
    fields: Optional[Sequence[Tuple[str, int, Sequence[Tuple[int, Optional[str]]], bool]]] = None,
    array_fields: Optional[Sequence[Tuple[str, int]]] = None,
) -> MetadataElement:
    attrs: Dict[str, str] = {"id": str(type_id), "name": name}
    if super_type is not None:
        attrs["superType"] = super_type
    if simple_type:
        attrs["simpleType"] = "true"
    el = MetadataElement("class", attrs)
    for anno_id, val in annotations or ():
        a_attrs: Dict[str, str] = {"class": str(anno_id)}
        if val is not None:
            if anno_id == ANNO_CATEGORY:
                a_attrs["value-0"] = val
            else:
                a_attrs["value"] = val
        el.add(MetadataElement("annotation", a_attrs))
    for fname, ftype, fannos, is_cp in fields or ():
        f_attrs: Dict[str, str] = {"name": fname, "class": str(ftype)}
        if is_cp:
            f_attrs["constantPool"] = "true"
        fel = MetadataElement("field", f_attrs)
        for anno_id, val in fannos:
            a_attrs = {"class": str(anno_id)}
            if val is not None:
                if anno_id == ANNO_CATEGORY:
                    a_attrs["value-0"] = val
                else:
                    a_attrs["value"] = val
            fel.add(MetadataElement("annotation", a_attrs))
        el.add(fel)
    for fname, ftype in array_fields or ():
        el.add(MetadataElement("field", {"name": fname, "class": str(ftype), "dimension": "1"}))
    return el


def build_metadata_event(start_ticks: int) -> bytes:
    """Build JFR v2.0 Metadata event (type ID 0) describing all emitted events."""
    root = MetadataElement("root")
    meta = root.add(MetadataElement("metadata"))

    # Primitives & String
    for tid, tname in [
        (TYPE_BYTE, "byte"),
        (TYPE_CHAR, "char"),
        (TYPE_DOUBLE, "double"),
        (TYPE_FLOAT, "float"),
        (TYPE_INT, "int"),
        (TYPE_LONG, "long"),
        (TYPE_SHORT, "short"),
        (TYPE_BOOLEAN, "boolean"),
        (TYPE_STRING, "java.lang.String"),
    ]:
        meta.add(_cls(tid, tname))

    # Annotation base & classes (declare `java.lang.annotation.Annotation` and
    # `value` fields so strict JFR parsers resolve supertypes & proxies cleanly)
    meta.add(_cls(TYPE_ANNOTATION_SUPER, "java.lang.annotation.Annotation"))
    meta.add(_cls(ANNO_CONTENT_TYPE, "jdk.jfr.ContentType", super_type="java.lang.annotation.Annotation"))
    meta.add(_cls(ANNO_RELATION, "jdk.jfr.Relational", super_type="java.lang.annotation.Annotation"))
    meta.add(_cls(ANNO_UNSIGNED, "jdk.jfr.Unsigned", super_type="java.lang.annotation.Annotation", annotations=[(ANNO_CONTENT_TYPE, None)]))
    meta.add(_cls(ANNO_MEMORY_ADDRESS, "jdk.jfr.MemoryAddress", super_type="java.lang.annotation.Annotation", annotations=[(ANNO_CONTENT_TYPE, None)]))
    for tid, tname in [
        (ANNO_NAME, "jdk.jfr.Name"),
        (ANNO_LABEL, "jdk.jfr.Label"),
        (ANNO_DESCRIPTION, "jdk.jfr.Description"),
    ]:
        meta.add(_cls(tid, tname, super_type="java.lang.annotation.Annotation", fields=[("value", TYPE_STRING, [], False)]))
    meta.add(_cls(ANNO_CATEGORY, "jdk.jfr.Category", super_type="java.lang.annotation.Annotation", array_fields=[("value", TYPE_STRING)]))
    for tid, tname in [
        (ANNO_TIMESTAMP, "jdk.jfr.Timestamp"),
        (ANNO_TIMESPAN, "jdk.jfr.Timespan"),
        (ANNO_DATA_AMOUNT, "jdk.jfr.DataAmount"),
    ]:
        meta.add(
            _cls(
                tid,
                tname,
                super_type="java.lang.annotation.Annotation",
                annotations=[(ANNO_CONTENT_TYPE, None)],
                fields=[("value", TYPE_STRING, [], False)],
            )
        )

    # Base Event supertype
    meta.add(_cls(TYPE_EVENT_SUPER, "jdk.jfr.Event"))

    # Constant-pool enum/string types & VirtualSpace struct for standard GC events
    for tid, tname in [
        (TYPE_GC_NAME, "jdk.types.GCName"),
        (TYPE_GC_CAUSE, "jdk.types.GCCause"),
        (TYPE_GC_WHEN, "jdk.types.GCWhen"),
    ]:
        meta.add(
            _cls(
                tid,
                tname,
                simple_type=True,
                fields=[("string", TYPE_STRING, [], False)],
            )
        )

    meta.add(
        _cls(
            TYPE_VIRTUAL_SPACE,
            "jdk.types.VirtualSpace",
            fields=[
                ("start", TYPE_LONG, [(ANNO_UNSIGNED, None), (ANNO_MEMORY_ADDRESS, None), (ANNO_LABEL, "Start Address")], False),
                ("committedEnd", TYPE_LONG, [(ANNO_UNSIGNED, None), (ANNO_MEMORY_ADDRESS, None), (ANNO_LABEL, "Committed End Address")], False),
                ("committedSize", TYPE_LONG, [(ANNO_UNSIGNED, None), (ANNO_DATA_AMOUNT, "BYTES"), (ANNO_LABEL, "Committed Size")], False),
                ("reservedEnd", TYPE_LONG, [(ANNO_UNSIGNED, None), (ANNO_MEMORY_ADDRESS, None), (ANNO_LABEL, "Reserved End Address")], False),
                ("reservedSize", TYPE_LONG, [(ANNO_UNSIGNED, None), (ANNO_DATA_AMOUNT, "BYTES"), (ANNO_LABEL, "Reserved Size")], False),
            ],
        )
    )

    meta.add(
        _cls(
            TYPE_THREAD,
            "java.lang.Thread",
            fields=[
                ("osName", TYPE_STRING, [(ANNO_LABEL, "OS Thread Name")], False),
                ("osThreadId", TYPE_LONG, [(ANNO_LABEL, "OS Thread Id")], False),
                ("javaName", TYPE_STRING, [(ANNO_LABEL, "Java Thread Name")], False),
                ("javaThreadId", TYPE_LONG, [(ANNO_LABEL, "Java Thread Id")], False),
            ],
        )
    )

    ts_field = ("startTime", TYPE_LONG, [(ANNO_TIMESTAMP, "TICKS")], False)
    dur_field = ("duration", TYPE_LONG, [(ANNO_TIMESPAN, "TICKS")], False)
    thread_field = ("eventThread", TYPE_THREAD, [(ANNO_LABEL, "Event Thread")], True)
    gc_id_field = ("gcId", TYPE_INT, [(ANNO_UNSIGNED, None), (ANNO_LABEL, "GC Identifier")], False)

    # 1. jdk.GarbageCollection
    meta.add(
        _cls(
            EVT_GARBAGE_COLLECTION,
            "jdk.GarbageCollection",
            super_type="jdk.jfr.Event",
            annotations=[
                (ANNO_LABEL, "Garbage Collection"),
                (ANNO_CATEGORY, "GC"),
                (ANNO_DESCRIPTION, "Helix GC collection cycle"),
            ],
            fields=[
                ts_field,
                dur_field,
                thread_field,
                gc_id_field,
                ("name", TYPE_GC_NAME, [(ANNO_LABEL, "Name")], True),
                ("cause", TYPE_GC_CAUSE, [(ANNO_LABEL, "Cause")], True),
                ("sumOfPauses", TYPE_LONG, [(ANNO_UNSIGNED, None), (ANNO_TIMESPAN, "TICKS"), (ANNO_LABEL, "Sum of Pauses")], False),
                ("longestPause", TYPE_LONG, [(ANNO_UNSIGNED, None), (ANNO_TIMESPAN, "TICKS"), (ANNO_LABEL, "Longest Pause")], False),
            ],
        )
    )

    # 2. jdk.GCPhasePause
    meta.add(
        _cls(
            EVT_GC_PHASE_PAUSE,
            "jdk.GCPhasePause",
            super_type="jdk.jfr.Event",
            annotations=[
                (ANNO_LABEL, "GC Phase Pause"),
                (ANNO_CATEGORY, "GC"),
                (ANNO_DESCRIPTION, "Helix GC stop-the-world pause phase"),
            ],
            fields=[
                ts_field,
                dur_field,
                thread_field,
                gc_id_field,
                ("name", TYPE_STRING, [(ANNO_LABEL, "Name")], False),
            ],
        )
    )

    # 3. jdk.GCPhaseConcurrent
    meta.add(
        _cls(
            EVT_GC_PHASE_CONCURRENT,
            "jdk.GCPhaseConcurrent",
            super_type="jdk.jfr.Event",
            annotations=[
                (ANNO_LABEL, "GC Phase Concurrent"),
                (ANNO_CATEGORY, "GC"),
                (ANNO_DESCRIPTION, "Helix GC concurrent background phase"),
            ],
            fields=[
                ts_field,
                dur_field,
                thread_field,
                gc_id_field,
                ("name", TYPE_STRING, [(ANNO_LABEL, "Name")], False),
            ],
        )
    )

    # 4. jdk.SafepointBegin (models TTSP latency cleanly in standard JFR viewers)
    meta.add(
        _cls(
            EVT_SAFEPOINT_BEGIN,
            "jdk.SafepointBegin",
            super_type="jdk.jfr.Event",
            annotations=[
                (ANNO_LABEL, "Safepoint Begin"),
                (ANNO_CATEGORY, "GC"),
                (ANNO_DESCRIPTION, "Helix GC time-to-safepoint (TTSP) synchronization"),
            ],
            fields=[
                ts_field,
                dur_field,
                thread_field,
                ("safepointId", TYPE_LONG, [(ANNO_UNSIGNED, None), (ANNO_LABEL, "Safepoint Identifier")], False),
                ("totalThreadCount", TYPE_INT, [(ANNO_LABEL, "Total Threads")], False),
                ("jniCriticalThreadCount", TYPE_INT, [(ANNO_LABEL, "Active Threads")], False),
            ],
        )
    )

    # 5. jdk.GCHeapSummary (standard VirtualSpace + heapUsed schema for YourKit/JMC)
    meta.add(
        _cls(
            EVT_GC_HEAP_SUMMARY,
            "jdk.GCHeapSummary",
            super_type="jdk.jfr.Event",
            annotations=[
                (ANNO_LABEL, "Heap Summary"),
                (ANNO_CATEGORY, "GC"),
                (ANNO_DESCRIPTION, "Helix GC heap region usage summary"),
            ],
            fields=[
                ts_field,
                gc_id_field,
                ("when", TYPE_GC_WHEN, [(ANNO_LABEL, "When")], True),
                ("heapSpace", TYPE_VIRTUAL_SPACE, [(ANNO_LABEL, "Heap Space")], False),
                ("heapUsed", TYPE_LONG, [(ANNO_UNSIGNED, None), (ANNO_DATA_AMOUNT, "BYTES"), (ANNO_LABEL, "Heap Used")], False),
            ],
        )
    )

    # 6. helix.SlowStwBreakdown (from [HELIX_DIAG_STW])
    meta.add(
        _cls(
            EVT_HELIX_SLOW_STW,
            "helix.SlowStwBreakdown",
            super_type="jdk.jfr.Event",
            annotations=[
                (ANNO_LABEL, "Helix Slow STW Breakdown"),
                (ANNO_CATEGORY, "Helix GC"),
                (ANNO_DESCRIPTION, "Per-subphase breakdown of slow Helix STW pauses"),
            ],
            fields=[
                ts_field,
                dur_field,
                ("phase", TYPE_STRING, [(ANNO_LABEL, "Phase")], False),
                ("ttspNs", TYPE_LONG, [(ANNO_TIMESPAN, "NANOSECONDS")], False),
                ("workNs", TYPE_LONG, [(ANNO_TIMESPAN, "NANOSECONDS")], False),
                ("preRelNs", TYPE_LONG, [(ANNO_TIMESPAN, "NANOSECONDS")], False),
                ("disarmNs", TYPE_LONG, [(ANNO_TIMESPAN, "NANOSECONDS")], False),
                ("wakeNs", TYPE_LONG, [(ANNO_TIMESPAN, "NANOSECONDS")], False),
                ("lockNs", TYPE_LONG, [(ANNO_TIMESPAN, "NANOSECONDS")], False),
                ("machNs", TYPE_LONG, [(ANNO_TIMESPAN, "NANOSECONDS")], False),
                ("armNs", TYPE_LONG, [(ANNO_TIMESPAN, "NANOSECONDS")], False),
                ("heavyNs", TYPE_LONG, [(ANNO_TIMESPAN, "NANOSECONDS")], False),
                ("pollNs", TYPE_LONG, [(ANNO_TIMESPAN, "NANOSECONDS")], False),
                ("maxStragglerNs", TYPE_LONG, [(ANNO_TIMESPAN, "NANOSECONDS")], False),
                ("firstActive", TYPE_INT, [], False),
                ("mutatorCount", TYPE_INT, [], False),
                ("yields", TYPE_INT, [], False),
                ("stwWorkers", TYPE_INT, [], False),
                ("freeRegions", TYPE_INT, [], False),
                ("committedRegions", TYPE_INT, [], False),
            ],
        )
    )

    # 7. helix.StwStraggler (from ftrace / os_signpost HelixSTW_Straggler)
    meta.add(
        _cls(
            EVT_HELIX_STRAGGLER,
            "helix.StwStraggler",
            super_type="jdk.jfr.Event",
            annotations=[
                (ANNO_LABEL, "Helix STW Straggler"),
                (ANNO_CATEGORY, "Helix GC"),
                (ANNO_DESCRIPTION, "Slowest mutator thread delaying Helix safepoint completion"),
            ],
            fields=[
                ts_field,
                ("phase", TYPE_STRING, [(ANNO_LABEL, "Phase")], False),
                ("ttspNs", TYPE_LONG, [(ANNO_TIMESPAN, "NANOSECONDS")], False),
                ("maxTargetNs", TYPE_LONG, [(ANNO_TIMESPAN, "NANOSECONDS")], False),
                ("stragglerThread", TYPE_STRING, [(ANNO_LABEL, "Straggler Thread Handle")], False),
                ("firstActive", TYPE_INT, [], False),
                ("mutatorCount", TYPE_INT, [], False),
            ],
        )
    )

    # 8. helix.StwSummary (from ftrace / os_signpost HelixSTW_Work / HelixSTW_End)
    meta.add(
        _cls(
            EVT_HELIX_STW_SUMMARY,
            "helix.StwSummary",
            super_type="jdk.jfr.Event",
            annotations=[
                (ANNO_LABEL, "Helix STW Summary"),
                (ANNO_CATEGORY, "Helix GC"),
                (ANNO_DESCRIPTION, "End-of-STW pause summary with region pressure counters"),
            ],
            fields=[
                ts_field,
                dur_field,
                ("phase", TYPE_STRING, [(ANNO_LABEL, "Phase")], False),
                ("ttspNs", TYPE_LONG, [(ANNO_TIMESPAN, "NANOSECONDS")], False),
                ("workNs", TYPE_LONG, [(ANNO_TIMESPAN, "NANOSECONDS")], False),
                ("freeRegions", TYPE_INT, [], False),
                ("committedRegions", TYPE_INT, [], False),
                ("pinnedRegions", TYPE_INT, [], False),
            ],
        )
    )

    # 9. helix.NativeMemorySummary (from Perfetto `HelixNativeMemory` counter events)
    meta.add(
        _cls(
            EVT_HELIX_NATIVE_MEMORY,
            "helix.NativeMemorySummary",
            super_type="jdk.jfr.Event",
            annotations=[
                (ANNO_LABEL, "Helix Native Memory Summary"),
                (ANNO_CATEGORY, "Helix GC"),
                (ANNO_DESCRIPTION, "Per-cycle Helix mapped metadata, internal buffer, and physical page ledger counters"),
            ],
            fields=[
                ts_field,
                ("metaBytes", TYPE_LONG, [(ANNO_DATA_AMOUNT, "BYTES")], False),
                ("runtimeBuffersBytes", TYPE_LONG, [(ANNO_DATA_AMOUNT, "BYTES")], False),
                ("diagnosticsBytes", TYPE_LONG, [(ANNO_DATA_AMOUNT, "BYTES")], False),
                ("heapFreeMuzzyBytes", TYPE_LONG, [(ANNO_DATA_AMOUNT, "BYTES")], False),
                ("heapFreeCleanBytes", TYPE_LONG, [(ANNO_DATA_AMOUNT, "BYTES")], False),
            ],
        )
    )

    # 10. helix.AllocationStall (from CSV `alloc_stall`, `[HELIX_DIAG_STALL]`, or Perfetto `HelixAllocStall`)
    meta.add(
        _cls(
            EVT_HELIX_ALLOC_STALL,
            "helix.AllocationStall",
            super_type="jdk.jfr.Event",
            annotations=[
                (ANNO_LABEL, "Helix Allocation Stall"),
                (ANNO_CATEGORY, "Helix GC"),
                (ANNO_DESCRIPTION, "Non-STW mutator allocation stall attributing wall, on-CPU, off-CPU, assist, and Young/Old wait time"),
            ],
            fields=[
                ts_field,
                dur_field,
                thread_field,
                ("cause", TYPE_STRING, [(ANNO_LABEL, "Cause")], False),
                ("cpuNs", TYPE_LONG, [(ANNO_TIMESPAN, "NANOSECONDS"), (ANNO_LABEL, "Thread On-CPU Time")], False),
                ("offCpuNs", TYPE_LONG, [(ANNO_TIMESPAN, "NANOSECONDS"), (ANNO_LABEL, "Off-CPU Wait / Preemption Time")], False),
                ("assistNs", TYPE_LONG, [(ANNO_TIMESPAN, "NANOSECONDS"), (ANNO_LABEL, "Mutator GC Assist Time")], False),
                ("youngWaitNs", TYPE_LONG, [(ANNO_TIMESPAN, "NANOSECONDS"), (ANNO_LABEL, "Young GC Wait Time")], False),
                ("oldWaitNs", TYPE_LONG, [(ANNO_TIMESPAN, "NANOSECONDS"), (ANNO_LABEL, "Old GC Wait Time")], False),
                ("minRegions", TYPE_INT, [(ANNO_LABEL, "Min Regions Needed")], False),
            ],
        )
    )

    # Required <region> sibling for JFR metadata schema compliance
    root.add(MetadataElement("region", {"locale": "en_US", "gmtOffset": "0"}))

    strings: List[str] = []
    index: Dict[str, int] = {}
    _collect_strings(root, strings, index)

    payload = bytearray()
    payload.extend(encode_uvarint(start_ticks))
    payload.extend(encode_uvarint(0))  # duration
    payload.extend(encode_uvarint(1))  # metadataId
    payload.extend(encode_uvarint(len(strings)))
    for s in strings:
        payload.extend(encode_string_utf8(s))
    _encode_element(root, index, payload)
    return wrap_event_record(0, bytes(payload))


class ConstantPoolBuilder:
    def __init__(self) -> None:
        self._pools: Dict[int, Dict[str, int]] = {
            TYPE_GC_NAME: {},
            TYPE_GC_CAUSE: {},
            TYPE_GC_WHEN: {},
        }
        self._threads: Dict[str, Tuple[int, int]] = {}  # name -> (cid, tid)

    def intern(self, type_id: int, label: str) -> int:
        pool = self._pools[type_id]
        cid = pool.get(label)
        if cid is None:
            cid = len(pool) + 1
            pool[label] = cid
        return cid

    def intern_thread(self, name: str, os_tid: int = 1) -> int:
        existing = self._threads.get(name)
        if existing is not None:
            return existing[0]
        cid = len(self._threads) + 1
        self._threads[name] = (cid, os_tid)
        return cid

    def build_checkpoint_event(self, start_ticks: int) -> bytes:
        non_empty = [(tid, items) for tid, items in self._pools.items() if items]
        pool_count = len(non_empty) + (1 if self._threads else 0)
        payload = bytearray()
        payload.extend(encode_uvarint(start_ticks))  # startTime
        payload.extend(encode_uvarint(0))  # duration
        payload.extend(encode_svarint(0))  # deltaToNextCheckpoint (0 = last)
        payload.extend(encode_uvarint(2))  # typeMask=2 (chunk-header checkpoint)
        payload.extend(encode_uvarint(pool_count))
        for tid, items in non_empty:
            payload.extend(encode_uvarint(tid))
            payload.extend(encode_uvarint(len(items)))
            for label, cid in items.items():
                payload.extend(encode_uvarint(cid))
                payload.extend(encode_string_utf8(label))
        if self._threads:
            payload.extend(encode_uvarint(TYPE_THREAD))
            payload.extend(encode_uvarint(len(self._threads)))
            for name, (cid, os_tid) in self._threads.items():
                payload.extend(encode_uvarint(cid))
                payload.extend(encode_string_utf8(name))
                payload.extend(encode_uvarint(os_tid))
                payload.extend(encode_string_utf8(name))
                payload.extend(encode_uvarint(cid))
        return wrap_event_record(1, bytes(payload))


# =============================================================================
# Helix Input Parsers (CSV, [HELIX_DIAG_STW], Linux ftrace, Apple xctrace XML)
# =============================================================================

@dataclass
class CsvRecord:
    event_type: str
    phase: str
    start_ns: int
    ttsp_ns: int
    work_ns: int
    time_ns: int


@dataclass
class DiagStwRecord:
    seq_index: int
    phase: str
    total_ns: int
    ttsp_ns: int
    work_ns: int
    pre_rel_ns: int
    disarm_ns: int
    wake_ns: int
    lock_ns: int
    mach_ns: int
    arm_ns: int
    heavy_ns: int
    poll_ns: int
    max_strag_ns: int
    first_active: int
    mutator_count: int
    yields: int
    stw_workers: int
    free_regions: int
    committed_regions: int


@dataclass
class StragglerRecord:
    timestamp_ns: Optional[int]
    phase: str
    ttsp_ns: int
    max_target_ns: int
    tid_hex: str
    first_active: int
    mutator_count: int
    source: str = ""


@dataclass
class StwSummaryRecord:
    timestamp_ns: Optional[int]
    phase: str
    ttsp_ns: int
    work_ns: int
    free_regions: int
    committed_regions: int
    pinned_regions: int
    source: str = ""


@dataclass
class ConcSpanRecord:
    timestamp_ns: Optional[int]
    duration_ns: int
    name: str
    source: str = ""


@dataclass
class NativeMemoryRecord:
    timestamp_ns: Optional[int]
    meta_bytes: int
    runtime_buffers_bytes: int
    diagnostics_bytes: int
    heap_free_muzzy_bytes: int
    heap_free_clean_bytes: int
    source: str = "perfetto"


@dataclass
class AllocStallRecord:
    timestamp_ns: Optional[int]
    wall_ns: int
    cpu_ns: int
    assist_ns: int
    young_wait_ns: int
    old_wait_ns: int
    min_regions: int
    cause: str
    tid: int = 0
    source: str = ""


@dataclass
class ParsedTelemetry:
    csv_records: List[CsvRecord] = field(default_factory=list)
    diag_records: List[DiagStwRecord] = field(default_factory=list)
    diag_stalls: List[AllocStallRecord] = field(default_factory=list)
    stragglers: List[StragglerRecord] = field(default_factory=list)
    stw_summaries: List[StwSummaryRecord] = field(default_factory=list)
    conc_spans: List[ConcSpanRecord] = field(default_factory=list)
    native_memory_records: List[NativeMemoryRecord] = field(default_factory=list)
    perfetto_stalls: List[AllocStallRecord] = field(default_factory=list)


def _parse_perfetto_all(
    path: Path,
) -> Tuple[
    List[StragglerRecord],
    List[StwSummaryRecord],
    List[ConcSpanRecord],
    List[NativeMemoryRecord],
    List[AllocStallRecord],
]:
    """Parse STW, straggler, concurrent-phase, native-memory, and alloc-stall events from Perfetto JSON."""
    data = json.loads(path.read_text(encoding="utf-8", errors="replace"))
    if isinstance(data, dict):
        raw_events = data.get("traceEvents", [])
        events = raw_events if isinstance(raw_events, list) else []
    elif isinstance(data, list):
        events = data
    else:
        events = []

    def parse_nonneg_int(val: object) -> int:
        if val is None or isinstance(val, bool):
            return 0
        try:
            return max(int(val), 0)  # type: ignore[arg-type]
        except (ValueError, TypeError):
            return 0

    def parse_ts_ns(val: object) -> Optional[int]:
        if isinstance(val, (int, float)) and not isinstance(val, bool):
            return max(int(round(float(val) * 1000.0)), 0)
        return None

    stragglers: List[StragglerRecord] = []
    summaries: List[StwSummaryRecord] = []
    conc_spans: List[ConcSpanRecord] = []
    native_mem: List[NativeMemoryRecord] = []
    alloc_stalls: List[AllocStallRecord] = []

    for ev in events:
        if not isinstance(ev, dict):
            continue
        ph = ev.get("ph")
        name = ev.get("name")
        if not isinstance(name, str):
            continue
        ts_ns = parse_ts_ns(ev.get("ts"))
        args = ev.get("args")
        args_dict = args if isinstance(args, dict) else {}

        if ph == "C" and name == "HelixNativeMemory":
            if not isinstance(args, dict):
                continue
            native_mem.append(
                NativeMemoryRecord(
                    timestamp_ns=ts_ns,
                    meta_bytes=parse_nonneg_int(args_dict.get("metaBytes", 0)),
                    runtime_buffers_bytes=parse_nonneg_int(
                        args_dict.get("runtimeBuffersBytes", 0)
                    ),
                    diagnostics_bytes=parse_nonneg_int(
                        args_dict.get("diagnosticsBytes", 0)
                    ),
                    heap_free_muzzy_bytes=parse_nonneg_int(
                        args_dict.get("heapFreeMuzzyBytes", 0)
                    ),
                    heap_free_clean_bytes=parse_nonneg_int(
                        args_dict.get("heapFreeCleanBytes", 0)
                    ),
                    source="perfetto",
                )
            )
        elif ph == "i" and name == "HelixSTW_Straggler":
            phase = str(args_dict.get("phase") or "stw")
            tid_raw = args_dict.get("stragglerTid")
            if isinstance(tid_raw, str) and tid_raw:
                tid_hex = tid_raw
            else:
                ktid = parse_nonneg_int(args_dict.get("stragglerKernelTid", 0))
                tid_hex = f"0x{ktid:x}"
            stragglers.append(
                StragglerRecord(
                    timestamp_ns=ts_ns,
                    phase=phase,
                    ttsp_ns=parse_nonneg_int(args_dict.get("ttspUs", 0)) * 1000,
                    max_target_ns=parse_nonneg_int(
                        args_dict.get("maxTargetUs", 0)
                    )
                    * 1000,
                    tid_hex=tid_hex,
                    first_active=parse_nonneg_int(args_dict.get("active", 0)),
                    mutator_count=parse_nonneg_int(args_dict.get("mutators", 0)),
                    source="perfetto",
                )
            )
        elif ph == "X" and name == "HelixSTW_Work":
            dur_ns = parse_ts_ns(ev.get("dur")) or 0
            end_ts = (ts_ns + dur_ns) if ts_ns is not None else None
            phase = str(args_dict.get("phase") or "stw")
            summaries.append(
                StwSummaryRecord(
                    timestamp_ns=end_ts,
                    phase=phase,
                    ttsp_ns=parse_nonneg_int(args_dict.get("ttspUs", 0)) * 1000,
                    work_ns=dur_ns,
                    free_regions=parse_nonneg_int(
                        args_dict.get("freeRegions", 0)
                    ),
                    committed_regions=parse_nonneg_int(
                        args_dict.get("committedRegions", 0)
                    ),
                    pinned_regions=parse_nonneg_int(
                        args_dict.get("pinnedRegions", 0)
                    ),
                    source="perfetto",
                )
            )
        elif ph == "X" and name.startswith("HelixConc_"):
            dur_ns = parse_ts_ns(ev.get("dur")) or 0
            conc_spans.append(
                ConcSpanRecord(
                    timestamp_ns=ts_ns,
                    duration_ns=dur_ns,
                    name=name,
                    source="perfetto",
                )
            )
        elif ph == "X" and name == "HelixAllocStall":
            dur_ns = parse_ts_ns(ev.get("dur")) or 0
            cause_raw = args_dict.get("cause")
            cause_str = (
                str(cause_raw).strip()
                if isinstance(cause_raw, str) and cause_raw.strip()
                else "alloc_stall"
            )
            alloc_stalls.append(
                AllocStallRecord(
                    timestamp_ns=ts_ns,
                    wall_ns=dur_ns,
                    cpu_ns=parse_nonneg_int(args_dict.get("cpuNs", 0)),
                    assist_ns=parse_nonneg_int(args_dict.get("assistNs", 0)),
                    young_wait_ns=parse_nonneg_int(args_dict.get("youngWaitNs", 0)),
                    old_wait_ns=parse_nonneg_int(args_dict.get("oldWaitNs", 0)),
                    min_regions=parse_nonneg_int(args_dict.get("minRegions", 1)) or 1,
                    cause=cause_str,
                    tid=parse_nonneg_int(ev.get("tid", 0)),
                    source="perfetto",
                )
            )

    return stragglers, summaries, conc_spans, native_mem, alloc_stalls


def parse_perfetto_trace(
    path: Path,
) -> Tuple[
    List[StragglerRecord],
    List[StwSummaryRecord],
    List[ConcSpanRecord],
    List[NativeMemoryRecord],
]:
    """Parse STW, straggler, concurrent-phase, and native-memory events from Perfetto JSON."""
    s, u, c, nm, _ = _parse_perfetto_all(path)
    return s, u, c, nm


def parse_perfetto_events(path: Path) -> Tuple[List[NativeMemoryRecord], List[AllocStallRecord]]:
    """Parse `HelixNativeMemory` counters and `HelixAllocStall` spans from Perfetto JSON."""
    _, _, _, nm, stalls = _parse_perfetto_all(path)
    return nm, stalls


def parse_perfetto_json(path: Path) -> List[NativeMemoryRecord]:
    """Parse periodic `HelixNativeMemory` counter events from Perfetto JSON."""
    return _parse_perfetto_all(path)[3]


def parse_stats_csv(path: Path) -> List[CsvRecord]:
    out: List[CsvRecord] = []
    with path.open("r", encoding="utf-8", errors="replace", newline="") as fp:
        reader = csv.DictReader(fp)
        for row in reader:
            try:
                et = (row.get("event_type") or "").strip()
                ph = (row.get("phase") or "stw").strip()
                if not et:
                    continue
                out.append(
                    CsvRecord(
                        event_type=et,
                        phase=ph,
                        start_ns=int(row["start_ns"]),
                        ttsp_ns=int(row.get("ttsp_ns") or 0),
                        work_ns=int(row.get("work_ns") or 0),
                        time_ns=int(row.get("time_ns") or 0),
                    )
                )
            except (KeyError, ValueError, TypeError):
                continue
    return out


_DIAG_RE = re.compile(
    r"\[HELIX_DIAG_STW\]\s+phase=(\S+)\s+total=([\d.]+)ms\s+ttsp=([\d.]+)ms\s+"
    r"work=([\d.]+)ms\s+\(preRel=([\d.]+)\s+disarm=([\d.]+)\s+wake=([\d.]+)\s+"
    r"post=[\d.]+\s+woke=\d+\s*\|\s*lock=([\d.]+)\s+mach=([\d.]+)\s+arm=([\d.]+)\s+"
    r"heavy=([\d.]+)\s+poll=([\d.]+)\s+firstAct=(\d+)/(\d+)\s+yields=(\d+)\s+"
    r"maxStrag=([\d.]+)\s*\|\s*stwW=(\d+)\s+join=[\d.]+\s+concW=-?\d+\s+"
    r"drains=\d+\s+steals=\d+\s+stalled=-?\d+\s+chase=\d+\s+free=(\d+)/(\d+)\)"
)


def _ms_to_ns(s: str) -> int:
    return int(round(float(s) * 1_000_000.0))


_DIAG_STALL_RE = re.compile(
    r"\[HELIX_DIAG_STALL\]\s+cause=(\S+)\s+wall=([\d.]+)ms\s+cpu=([\d.]+)ms\s+"
    r"youngWait=([\d.]+)ms\s+oldWait=([\d.]+)ms\s+assist=([\d.]+)ms\s+"
    r"minReg=(\d+)\s+free=\d+/\d+"
)


def parse_diag_stalls(path: Path) -> List[AllocStallRecord]:
    out: List[AllocStallRecord] = []
    with path.open("r", encoding="utf-8", errors="replace") as fp:
        for line in fp:
            m = _DIAG_STALL_RE.search(line)
            if not m:
                continue
            try:
                out.append(
                    AllocStallRecord(
                        timestamp_ns=None,
                        cause=m.group(1),
                        wall_ns=_ms_to_ns(m.group(2)),
                        cpu_ns=_ms_to_ns(m.group(3)),
                        young_wait_ns=_ms_to_ns(m.group(4)),
                        old_wait_ns=_ms_to_ns(m.group(5)),
                        assist_ns=_ms_to_ns(m.group(6)),
                        min_regions=max(int(m.group(7)), 1),
                        source="diag",
                    )
                )
            except ValueError:
                continue
    return out


def parse_diag_log(path: Path) -> List[DiagStwRecord]:
    out: List[DiagStwRecord] = []
    with path.open("r", encoding="utf-8", errors="replace") as fp:
        for line in fp:
            m = _DIAG_RE.search(line)
            if not m:
                continue
            try:
                out.append(
                    DiagStwRecord(
                        seq_index=len(out),
                        phase=m.group(1),
                        total_ns=_ms_to_ns(m.group(2)),
                        ttsp_ns=_ms_to_ns(m.group(3)),
                        work_ns=_ms_to_ns(m.group(4)),
                        pre_rel_ns=_ms_to_ns(m.group(5)),
                        disarm_ns=_ms_to_ns(m.group(6)),
                        wake_ns=_ms_to_ns(m.group(7)),
                        lock_ns=_ms_to_ns(m.group(8)),
                        mach_ns=_ms_to_ns(m.group(9)),
                        arm_ns=_ms_to_ns(m.group(10)),
                        heavy_ns=_ms_to_ns(m.group(11)),
                        poll_ns=_ms_to_ns(m.group(12)),
                        first_active=int(m.group(13)),
                        mutator_count=int(m.group(14)),
                        yields=int(m.group(15)),
                        max_strag_ns=_ms_to_ns(m.group(16)),
                        stw_workers=int(m.group(17)),
                        free_regions=int(m.group(18)),
                        committed_regions=int(m.group(19)),
                    )
                )
            except ValueError:
                continue
    return out


_FTRACE_STRAG_RE = re.compile(
    r"I\|\d+\|HelixSTW_Straggler:(\S+)\s+ttsp_us=(\d+)\s+max_target_us=(\d+)\s+"
    r"tid=(0x[0-9a-fA-F]+)\s+active=(\d+)/(\d+)(?:\s+ktid=(\d+))?"
)
_FTRACE_END_RE = re.compile(
    r"(?:I\|\d+\|HelixSTW_End:(\S+)|E\|\d+\|phase=(\S+))\s+"
    r"ttsp_us=(\d+)\s+work_us=(\d+)\s+free_reg=(\d+)\s+comm_reg=(\d+)\s+pinned_reg=(\d+)"
)
_FTRACE_COUNTER_RE = re.compile(
    r"C\|\d+\|(Helix(?:Heap|Mem)_[A-Za-z0-9_]+)\|(\d+)"
)
_FTRACE_ANY_B_RE = re.compile(r"B\|\d+\|([^\s|]+)")
_FTRACE_END_SLICE_RE = re.compile(r"(?:^|:\s+tracing_mark_write:\s+)E\|\d+")
_FTRACE_TID_RE = re.compile(r"^\s*.*?-(\d+)\s+\[\d+\]")
_FTRACE_TS_RE = re.compile(r"\s(\d+\.\d+):\s+tracing_mark_write:")


def parse_ftrace_log(path: Path) -> Tuple[List[StragglerRecord], List[StwSummaryRecord], List[ConcSpanRecord]]:
    stragglers: List[StragglerRecord] = []
    summaries: List[StwSummaryRecord] = []
    conc_spans: List[ConcSpanRecord] = []
    open_slices_by_tid: Dict[str, List[Tuple[str, Optional[int]]]] = {}
    with path.open("r", encoding="utf-8", errors="replace") as fp:
        for line in fp:
            tid_m = _FTRACE_TID_RE.match(line)
            tid_key = tid_m.group(1) if tid_m else ""
            ts_ns: Optional[int] = None
            tm = _FTRACE_TS_RE.search(line)
            if tm:
                ts_ns = int(round(float(tm.group(1)) * 1_000_000_000.0))
            sm = _FTRACE_STRAG_RE.search(line)
            if sm:
                stragglers.append(
                    StragglerRecord(
                        timestamp_ns=ts_ns,
                        phase=sm.group(1),
                        ttsp_ns=int(sm.group(2)) * 1000,
                        max_target_ns=int(sm.group(3)) * 1000,
                        tid_hex=sm.group(4),
                        first_active=int(sm.group(5)),
                        mutator_count=int(sm.group(6)),
                        source="ftrace",
                    )
                )
                continue
            em = _FTRACE_END_RE.search(line)
            if em:
                phase = em.group(1) or em.group(2) or "stw"
                summaries.append(
                    StwSummaryRecord(
                        timestamp_ns=ts_ns,
                        phase=phase,
                        ttsp_ns=int(em.group(3)) * 1000,
                        work_ns=int(em.group(4)) * 1000,
                        free_regions=int(em.group(5)),
                        committed_regions=int(em.group(6)),
                        pinned_regions=int(em.group(7)),
                        source="ftrace",
                    )
                )
                if em.group(2) is not None:
                    # Legacy `E|<pid>|phase=...` line closes the top slice directly;
                    # modern `I|<pid>|HelixSTW_End:...` is always followed by a
                    # separate bare `E|<pid>` line handled below.
                    stack = open_slices_by_tid.get(tid_key)
                    if stack:
                        cname, start_ts = stack.pop()
                        if cname.startswith("HelixConc_"):
                            dur = (ts_ns - start_ts) if (ts_ns is not None and start_ts is not None and ts_ns >= start_ts) else 0
                            conc_spans.append(ConcSpanRecord(timestamp_ns=start_ts, duration_ns=dur, name=cname, source="ftrace"))
                continue
            bm = _FTRACE_ANY_B_RE.search(line)
            if bm:
                open_slices_by_tid.setdefault(tid_key, []).append((bm.group(1), ts_ns))
                continue
            if _FTRACE_END_SLICE_RE.search(line):
                stack = open_slices_by_tid.get(tid_key)
                if stack:
                    cname, start_ts = stack.pop()
                    if cname.startswith("HelixConc_"):
                        dur = (ts_ns - start_ts) if (ts_ns is not None and start_ts is not None and ts_ns >= start_ts) else 0
                        conc_spans.append(ConcSpanRecord(timestamp_ns=start_ts, duration_ns=dur, name=cname, source="ftrace"))
    return stragglers, summaries, conc_spans


def parse_ftrace_native_memory(path: Path) -> List[NativeMemoryRecord]:
    """Parse Linux ftrace `C|<pid>|HelixMem_*KiB|<val>` counter groups."""
    out: List[NativeMemoryRecord] = []
    cur: Dict[str, int] = {}
    cur_ts: Optional[int] = None

    def flush() -> None:
        nonlocal cur, cur_ts
        if not cur:
            return
        out.append(
            NativeMemoryRecord(
                timestamp_ns=cur_ts,
                meta_bytes=cur.get("HelixMem_MetaKiB", 0) * 1024,
                runtime_buffers_bytes=cur.get("HelixMem_RuntimeBufKiB", 0) * 1024,
                diagnostics_bytes=cur.get("HelixMem_DiagBufKiB", 0) * 1024,
                heap_free_muzzy_bytes=cur.get("HelixMem_FreeMuzzyKiB", 0) * 1024,
                heap_free_clean_bytes=cur.get("HelixMem_FreeCleanKiB", 0) * 1024,
                source="ftrace",
            )
        )
        cur = {}
        cur_ts = None

    with path.open("r", encoding="utf-8", errors="replace") as fp:
        for line in fp:
            cm = _FTRACE_COUNTER_RE.search(line)
            if not cm:
                continue
            cname, val_s = cm.group(1), cm.group(2)
            if not cname.startswith("HelixMem_"):
                continue
            tm = _FTRACE_TS_RE.search(line)
            ts_ns = int(round(float(tm.group(1)) * 1_000_000_000.0)) if tm else None
            if cname in cur:
                flush()
            if cur_ts is None:
                cur_ts = ts_ns
            cur[cname] = int(val_s)
            if cname == "HelixMem_FreeCleanKiB":
                flush()
    flush()
    return out


_SP_STRAG_RE = re.compile(
    r"phase=(\S+)\s+ttsp_us=(\d+)\s+max_target_us=(\d+)\s+straggler_tid=(0x[0-9a-fA-F]+)\s+active=(\d+)/(\d+)"
)
_SP_END_RE = re.compile(
    r"phase=(\S+)\s+ttsp_us=(\d+)\s+work_us=(\d+)\s+free_reg=(\d+)\s+comm_reg=(\d+)\s+pinned_reg=(\d+)"
)


def parse_signpost_xml(path: Path) -> Tuple[List[StragglerRecord], List[StwSummaryRecord]]:
    """Parse `xctrace export` os-signpost XML rows for HelixSTW_Straggler & HelixSTW_Work."""
    stragglers: List[StragglerRecord] = []
    summaries: List[StwSummaryRecord] = []
    tree = ET.parse(path)
    root = tree.getroot()
    id_text: Dict[str, str] = {}
    id_raw_text: Dict[str, str] = {}
    for elem in root.iter():
        eid = elem.attrib.get("id")
        if eid is None:
            continue
        raw = (elem.text or "").strip()
        fmt = elem.attrib.get("fmt", "").strip()
        if raw:
            id_raw_text[eid] = raw
        combined = " ".join(x for x in (raw, fmt) if x)
        if combined:
            id_text[eid] = combined

    def resolve_numeric(el: ET.Element) -> str:
        raw = (el.text or "").strip()
        if raw:
            return raw
        ref = el.attrib.get("ref")
        return id_raw_text.get(ref, "") if ref else ""

    def collect_strings(el: ET.Element) -> List[str]:
        parts: List[str] = []
        raw = (el.text or "").strip()
        fmt = el.attrib.get("fmt", "").strip()
        if raw:
            parts.append(raw)
        if fmt and fmt != raw:
            parts.append(fmt)
        ref = el.attrib.get("ref")
        if ref and ref in id_text:
            parts.append(id_text[ref])
        return parts

    for row in root.iter("row"):
        ts_ns: Optional[int] = None
        row_texts: List[str] = []
        for el in row.iter():
            if el is row:
                continue
            if ts_ns is None and el.tag in ("event-time", "start-time"):
                num = resolve_numeric(el)
                try:
                    ts_ns = int(num)
                except ValueError:
                    pass
            row_texts.extend(collect_strings(el))
        joined = " ".join(row_texts)
        sm = _SP_STRAG_RE.search(joined)
        if sm:
            stragglers.append(
                StragglerRecord(
                    timestamp_ns=ts_ns,
                    phase=sm.group(1),
                    ttsp_ns=int(sm.group(2)) * 1000,
                    max_target_ns=int(sm.group(3)) * 1000,
                    tid_hex=sm.group(4),
                    first_active=int(sm.group(5)),
                    mutator_count=int(sm.group(6)),
                    source="signpost",
                )
            )
            continue
        em = _SP_END_RE.search(joined)
        if em:
            summaries.append(
                StwSummaryRecord(
                    timestamp_ns=ts_ns,
                    phase=em.group(1),
                    ttsp_ns=int(em.group(2)) * 1000,
                    work_ns=int(em.group(3)) * 1000,
                    free_regions=int(em.group(4)),
                    committed_regions=int(em.group(5)),
                    pinned_regions=int(em.group(6)),
                    source="signpost",
                )
            )
    return stragglers, summaries


# =============================================================================
# JFR Chunk Builder
# =============================================================================

def _gc_name_for_phase(phase: str) -> str:
    if phase == "full_stw":
        return "HelixFullGC"
    if phase == "young_stw":
        return "HelixYoungGC"
    if phase.startswith("old_"):
        return "HelixOldGC"
    return "HelixGC"


def _gc_cause_for_phase(phase: str) -> str:
    if phase == "full_stw":
        return "Full Collection"
    if phase == "young_stw":
        return "Young Generation Allocation"
    if phase == "old_crdt_stw" or phase == "old_crdt":
        return "Old Remembered Set Build"
    if phase == "old_group_stw":
        return "Old Group Evacuation"
    if phase == "old_mark_stw":
        return "Old Concurrent Mark"
    return "Helix GC"


_TRACE_RELATIVE_CEIL_NS = 1_000_000_000_000  # 1,000 s (trace-relative domain)
_UPTIME_FLOOR_NS = 10_000_000_000_000  # 10,000 s (~2.8 h monotonic uptime)


def _reanchor_secondary_timestamps(
    primary_base: int,
    stragglers: Sequence[StragglerRecord],
    summaries: Sequence[StwSummaryRecord],
    conc_spans: Sequence[ConcSpanRecord],
    native_memory: Sequence[NativeMemoryRecord] = (),
    perfetto_stalls: Sequence[AllocStallRecord] = (),
    reanchor_mode: str = "auto",
) -> Tuple[Dict[int, int], Dict[int, int], Dict[int, int], Dict[int, int]]:
    """Align secondary clock sources onto `primary_base` per `reanchor_mode`.

    - `"auto"` (default): re-anchor a secondary source only when it is clearly
      in a trace-relative / low-origin clock (`s_min < 1,000s`) while the
      primary clock is machine uptime (`primary_base >= 10,000s`). This avoids
      falsely shifting late-starting captures that share the primary clock.
    - `"always"`: shift every secondary source so its first event lands at
      `primary_base`.
    - `"never"`: keep raw timestamps untouched.
    """
    min_by_source: Dict[str, int] = {}
    for rec in (
        list(stragglers)
        + list(summaries)
        + list(conc_spans)
        + list(native_memory)
        + list(perfetto_stalls)
    ):
        if rec.timestamp_ns is None:
            continue
        src = rec.source
        cur = min_by_source.get(src)
        if cur is None or rec.timestamp_ns < cur:
            min_by_source[src] = rec.timestamp_ns

    shift_by_source: Dict[str, int] = {}
    for src, s_min in min_by_source.items():
        if reanchor_mode == "always":
            shift_by_source[src] = primary_base - s_min
        elif (
            reanchor_mode == "auto"
            and primary_base >= _UPTIME_FLOOR_NS
            and s_min < _TRACE_RELATIVE_CEIL_NS
        ):
            shift_by_source[src] = primary_base - s_min
        else:
            shift_by_source[src] = 0

    def map_ts(ts: int, src: str) -> int:
        sh = shift_by_source.get(src, 0)
        if sh != 0:
            return max(ts + sh, primary_base)
        return max(ts, 0)

    s_map = {
        i: map_ts(s.timestamp_ns, s.source)
        for i, s in enumerate(stragglers)
        if s.timestamp_ns is not None
    }
    u_map = {
        i: map_ts(u.timestamp_ns, u.source)
        for i, u in enumerate(summaries)
        if u.timestamp_ns is not None
    }
    c_map = {
        i: map_ts(c.timestamp_ns, c.source)
        for i, c in enumerate(conc_spans)
        if c.timestamp_ns is not None
    }
    nm_map = {
        i: map_ts(m.timestamp_ns, m.source)
        for i, m in enumerate(native_memory)
        if m.timestamp_ns is not None
    }
    return s_map, u_map, c_map, nm_map


def _encode_heap_summary(
    ts: int,
    gc_id: int,
    when_id: int,
    used_bytes: int,
    comm_bytes: int,
) -> bytes:
    p_hs = bytearray()
    p_hs.extend(encode_uvarint(ts))
    p_hs.extend(encode_u32_varint(gc_id))
    p_hs.extend(encode_uvarint(when_id))
    # Inline jdk.types.VirtualSpace: start, committedEnd, committedSize, reservedEnd, reservedSize
    p_hs.extend(encode_uvarint(0))
    p_hs.extend(encode_uvarint(comm_bytes))
    p_hs.extend(encode_uvarint(comm_bytes))
    p_hs.extend(encode_uvarint(comm_bytes))
    p_hs.extend(encode_uvarint(comm_bytes))
    p_hs.extend(encode_uvarint(used_bytes))
    return wrap_event_record(EVT_GC_HEAP_SUMMARY, bytes(p_hs))


def write_jfr(
    telemetry: ParsedTelemetry,
    out_path: Path,
    region_size_bytes: int = 0,
    epoch_start_ns: Optional[int] = None,
    reanchor_mode: str = "auto",
) -> Dict[str, int]:
    """Serialize parsed Helix telemetry into a single valid JFR v2.0 chunk."""
    csv_ts = [max(r.start_ns, 0) for r in telemetry.csv_records]
    if csv_ts:
        base_tick = min(csv_ts)
    else:
        sec_ts = [
            max(ts, 0)
            for ts in (
                [s.timestamp_ns for s in telemetry.stragglers]
                + [u.timestamp_ns for u in telemetry.stw_summaries]
                + [c.timestamp_ns for c in telemetry.conc_spans]
                + [m.timestamp_ns for m in telemetry.native_memory_records]
                + [a.timestamp_ns for a in telemetry.perfetto_stalls]
            )
            if ts is not None
        ]
        base_tick = min(sec_ts) if sec_ts else 0

    s_ts_map, u_ts_map, c_ts_map, nm_ts_map = _reanchor_secondary_timestamps(
        base_tick,
        telemetry.stragglers,
        telemetry.stw_summaries,
        telemetry.conc_spans,
        telemetry.native_memory_records,
        telemetry.perfetto_stalls,
        reanchor_mode=reanchor_mode,
    )
    ps_shift = 0
    perf_ts_vals = [
        t for t in (
            [m.timestamp_ns for m in telemetry.native_memory_records]
            + [a.timestamp_ns for a in telemetry.perfetto_stalls]
        )
        if t is not None
    ]
    if perf_ts_vals:
        p_min = min(perf_ts_vals)
        if reanchor_mode == "always":
            ps_shift = base_tick - p_min
        elif reanchor_mode == "auto" and base_tick >= _UPTIME_FLOOR_NS and p_min < _TRACE_RELATIVE_CEIL_NS:
            ps_shift = base_tick - p_min
    ps_ts_map = {
        i: (max(a.timestamp_ns + ps_shift, base_tick) if ps_shift != 0 else max(a.timestamp_ns, 0))
        for i, a in enumerate(telemetry.perfetto_stalls)
        if a.timestamp_ns is not None
    }
    all_mapped = (
        list(s_ts_map.values())
        + list(u_ts_map.values())
        + list(c_ts_map.values())
        + list(nm_ts_map.values())
        + list(ps_ts_map.values())
    )
    if all_mapped:
        base_tick = min(base_tick, min(all_mapped))

    cp = ConstantPoolBuilder()
    event_blobs = bytearray()
    counts: Dict[str, int] = {
        "jdk.GarbageCollection": 0,
        "jdk.GCPhasePause": 0,
        "jdk.GCPhaseConcurrent": 0,
        "jdk.SafepointBegin": 0,
        "jdk.GCHeapSummary": 0,
        "helix.SlowStwBreakdown": 0,
        "helix.StwStraggler": 0,
        "helix.StwSummary": 0,
        "helix.NativeMemorySummary": 0,
        "helix.AllocationStall": 0,
    }

    gc_id = 0
    last_gc_id = 0
    safepoint_id = 0
    synth_tick = base_tick
    max_end_tick = base_tick

    def emit_gc_cycle(st: int, total_ns: int, phase: str, pause_ns: Optional[int] = None) -> int:
        nonlocal gc_id, last_gc_id
        gc_id += 1
        last_gc_id = gc_id
        eff_pause = total_ns if pause_ns is None else max(pause_ns, 0)
        gc_tid = cp.intern_thread("Helix GC Coordinator", os_tid=1)
        gc_name_id = cp.intern(TYPE_GC_NAME, _gc_name_for_phase(phase))
        gc_cause_id = cp.intern(TYPE_GC_CAUSE, _gc_cause_for_phase(phase))
        p_gc = bytearray()
        p_gc.extend(encode_uvarint(st))
        p_gc.extend(encode_uvarint(total_ns))
        p_gc.extend(encode_uvarint(gc_tid))
        p_gc.extend(encode_u32_varint(gc_id))
        p_gc.extend(encode_uvarint(gc_name_id))
        p_gc.extend(encode_uvarint(gc_cause_id))
        p_gc.extend(encode_uvarint(eff_pause))
        p_gc.extend(encode_uvarint(eff_pause))
        event_blobs.extend(wrap_event_record(EVT_GARBAGE_COLLECTION, bytes(p_gc)))
        counts["jdk.GarbageCollection"] += 1
        return gc_id

    def emit_alloc_stall_event(
        st_ns: int,
        wall_ns: int,
        cause: str,
        cpu_ns: int,
        assist_ns: int,
        young_wait_ns: int,
        old_wait_ns: int,
        min_regions: int,
        os_tid: int = 3,
    ) -> None:
        t_label = f"Helix Mutator ({os_tid})" if os_tid > 3 else "Helix Mutator"
        mut_tid = cp.intern_thread(t_label, os_tid=max(os_tid, 3))
        w_clamped = max(wall_ns, 0)
        c_clamped = max(cpu_ns, 0)
        off_cpu = max(w_clamped - c_clamped, 0)
        p_as = bytearray()
        p_as.extend(encode_uvarint(st_ns))
        p_as.extend(encode_uvarint(w_clamped))
        p_as.extend(encode_uvarint(mut_tid))
        p_as.extend(encode_string_utf8(cause or "alloc_stall"))
        p_as.extend(encode_uvarint(c_clamped))
        p_as.extend(encode_uvarint(off_cpu))
        p_as.extend(encode_uvarint(max(assist_ns, 0)))
        p_as.extend(encode_uvarint(max(young_wait_ns, 0)))
        p_as.extend(encode_uvarint(max(old_wait_ns, 0)))
        p_as.extend(encode_u32_varint(max(min_regions, 1)))
        event_blobs.extend(wrap_event_record(EVT_HELIX_ALLOC_STALL, bytes(p_as)))
        counts["helix.AllocationStall"] += 1

    has_csv_alloc_stalls = any(r.event_type == "alloc_stall" for r in telemetry.csv_records)
    has_perfetto_stalls = bool(telemetry.perfetto_stalls)

    # Index `[HELIX_DIAG_STALL]` lines (formatted by `HelixAlloc.c` as
    # `wall=%.3fms`, i.e., exact 1 us multiples) by `(cause, max(wall_ns, 0) // 1000)`
    # so O(1) enrichment of CSV or Perfetto allocation-stall records tolerates
    # concurrent mutator stderr reordering without cursor overshoot or O(N * M)
    # scans. Because every `[HELIX_DIAG_STALL]` line has exact 1 us resolution,
    # all records in one bucket share the same `wall_ns`, so inspecting
    # `bucket[0]` is exact for runtime logs (and best-effort FIFO for synthetic
    # sub-us programmatic records).
    diag_stall_buckets: Dict[Tuple[str, int], Deque[Tuple[int, AllocStallRecord]]] = {}
    if (has_csv_alloc_stalls or has_perfetto_stalls) and telemetry.diag_stalls:
        for g_idx, ds in enumerate(telemetry.diag_stalls):
            diag_stall_buckets.setdefault((ds.cause, max(ds.wall_ns, 0) // 1000), deque()).append(
                (g_idx, ds)
            )

    def pop_matching_diag_stall(cause: str, wall_ns: int) -> Optional[AllocStallRecord]:
        if not diag_stall_buckets:
            return None
        wall_clamped = max(wall_ns, 0)
        wall_us = wall_clamped // 1000
        best_key: Optional[Tuple[int, int]] = None
        best_bucket: Optional[Deque[Tuple[int, AllocStallRecord]]] = None
        for delta_us in (0, 1, -1, 2, -2):
            bucket = diag_stall_buckets.get((cause, wall_us + delta_us))
            if not bucket:
                continue
            g_cand, cand = bucket[0]
            diff_ns = abs(max(cand.wall_ns, 0) - wall_clamped)
            if diff_ns <= 2000:
                cand_key = (diff_ns, g_cand)
                if best_key is None or cand_key < best_key:
                    best_key = cand_key
                    best_bucket = bucket
        if best_bucket is not None:
            _, matched_ds = best_bucket.popleft()
            return matched_ds
        return None

    # Index CSV STW rows by phase: (start_ns, total_ns, ttsp_ns, gc_id)
    csv_by_phase: Dict[str, List[Tuple[int, int, int, int]]] = {}
    csv_cursor: Dict[str, int] = {}

    # 1. Emit CSV STW, concurrent phase, and mutator allocation-stall events
    for rec in telemetry.csv_records:
        st = max(rec.start_ns, base_tick)
        ttsp_clamped = max(rec.ttsp_ns, 0)
        work_clamped = max(rec.work_ns, 0)
        if rec.event_type == "alloc_stall":
            wall_ns = max(rec.time_ns, 0)
            cpu_ns = ttsp_clamped
            assist_ns = work_clamped
            y_wait_ns = 0
            o_wait_ns = max(wall_ns - assist_ns, 0) if rec.phase.startswith(("old_", "sync_old")) else 0
            if rec.phase == "young_gc":
                y_wait_ns = max(wall_ns - assist_ns, 0)
            min_reg = 1
            matched_ds = pop_matching_diag_stall(rec.phase, wall_ns)
            if matched_ds is not None:
                y_wait_ns = matched_ds.young_wait_ns
                o_wait_ns = matched_ds.old_wait_ns
                min_reg = matched_ds.min_regions
            emit_alloc_stall_event(
                st,
                wall_ns,
                rec.phase,
                cpu_ns,
                assist_ns,
                y_wait_ns,
                o_wait_ns,
                min_reg,
            )
            end_t = st + wall_ns
            synth_tick = max(synth_tick, end_t)
            max_end_tick = max(max_end_tick, end_t)
            continue
        total_ns = max(rec.time_ns, ttsp_clamped + work_clamped, 0)
        if rec.event_type == "concurrent_phase":
            owner_gc_id = last_gc_id if last_gc_id > 0 else emit_gc_cycle(st, total_ns, rec.phase, pause_ns=0)
            conc_tid = cp.intern_thread("Helix GC Background", os_tid=2)
            p = bytearray()
            p.extend(encode_uvarint(st))
            p.extend(encode_uvarint(total_ns))
            p.extend(encode_uvarint(conc_tid))
            p.extend(encode_u32_varint(owner_gc_id))
            p.extend(encode_string_utf8(rec.phase))
            event_blobs.extend(wrap_event_record(EVT_GC_PHASE_CONCURRENT, bytes(p)))
            counts["jdk.GCPhaseConcurrent"] += 1
        elif rec.event_type == "stw_pause":
            cur_gc_id = emit_gc_cycle(st, total_ns, rec.phase)
            coord_tid = cp.intern_thread("Helix GC Coordinator", os_tid=1)
            csv_by_phase.setdefault(rec.phase, []).append((st, total_ns, ttsp_clamped, cur_gc_id))

            # jdk.SafepointBegin (TTSP sub-interval)
            safepoint_id += 1
            p_sp = bytearray()
            p_sp.extend(encode_uvarint(st))
            p_sp.extend(encode_uvarint(ttsp_clamped))
            p_sp.extend(encode_uvarint(coord_tid))
            p_sp.extend(encode_uvarint(safepoint_id))
            p_sp.extend(encode_u32_varint(0))
            p_sp.extend(encode_u32_varint(0))
            event_blobs.extend(wrap_event_record(EVT_SAFEPOINT_BEGIN, bytes(p_sp)))
            counts["jdk.SafepointBegin"] += 1

            # jdk.GCPhasePause (actual STW work sub-interval)
            p_pw = bytearray()
            p_pw.extend(encode_uvarint(st + ttsp_clamped))
            p_pw.extend(encode_uvarint(work_clamped))
            p_pw.extend(encode_uvarint(coord_tid))
            p_pw.extend(encode_u32_varint(cur_gc_id))
            p_pw.extend(encode_string_utf8(rec.phase))
            event_blobs.extend(wrap_event_record(EVT_GC_PHASE_PAUSE, bytes(p_pw)))
            counts["jdk.GCPhasePause"] += 1
        end_t = st + total_ns
        synth_tick = max(synth_tick, end_t)
        max_end_tick = max(max_end_tick, end_t)

    # 2. Emit [HELIX_DIAG_STW] micro-breakdowns in O(N + M)
    for d in telemetry.diag_records:
        matched_ts: Optional[int] = None
        matched_gc_id: Optional[int] = None
        rows = csv_by_phase.get(d.phase)
        if rows:
            cur = csv_cursor.get(d.phase, 0)
            for idx in range(cur, len(rows)):
                r_st, r_tot, r_ttsp, r_gc_id = rows[idx]
                if abs(r_tot - d.total_ns) <= 2000 and abs(r_ttsp - d.ttsp_ns) <= 2000:
                    csv_cursor[d.phase] = idx + 1
                    matched_ts = r_st
                    matched_gc_id = r_gc_id
                    break
        if matched_ts is not None:
            d_ts = matched_ts
        else:
            synth_tick += 1000
            d_ts = synth_tick
        d_dur = max(d.total_ns, 0)
        p = bytearray()
        p.extend(encode_uvarint(d_ts))
        p.extend(encode_uvarint(d_dur))
        p.extend(encode_string_utf8(d.phase))
        for val in (
            d.ttsp_ns,
            d.work_ns,
            d.pre_rel_ns,
            d.disarm_ns,
            d.wake_ns,
            d.lock_ns,
            d.mach_ns,
            d.arm_ns,
            d.heavy_ns,
            d.poll_ns,
            d.max_strag_ns,
        ):
            p.extend(encode_uvarint(max(val, 0)))
        for val32 in (
            d.first_active,
            d.mutator_count,
            d.yields,
            d.stw_workers,
            d.free_regions,
            d.committed_regions,
        ):
            p.extend(encode_u32_varint(val32))
        event_blobs.extend(wrap_event_record(EVT_HELIX_SLOW_STW, bytes(p)))
        counts["helix.SlowStwBreakdown"] += 1
        max_end_tick = max(max_end_tick, d_ts + d_dur)

        if region_size_bytes > 0 and d.committed_regions > 0:
            owner_gc_id = (
                matched_gc_id
                if matched_gc_id is not None
                else (last_gc_id if last_gc_id > 0 else emit_gc_cycle(d_ts, d_dur, d.phase))
            )
            when_id = cp.intern(TYPE_GC_WHEN, "After GC")
            used_reg = max(d.committed_regions - d.free_regions, 0)
            event_blobs.extend(
                _encode_heap_summary(
                    d_ts + d_dur,
                    owner_gc_id,
                    when_id,
                    used_reg * region_size_bytes,
                    d.committed_regions * region_size_bytes,
                )
            )
            counts["jdk.GCHeapSummary"] += 1

    # 3. Emit HelixSTW_Straggler events
    for idx, s in enumerate(telemetry.stragglers):
        ts = s_ts_map.get(idx)
        if ts is None:
            synth_tick += 1000
            ts = synth_tick
        synth_tick = max(synth_tick, ts)
        max_end_tick = max(max_end_tick, ts)
        p = bytearray()
        p.extend(encode_uvarint(ts))
        p.extend(encode_string_utf8(s.phase))
        p.extend(encode_uvarint(max(s.ttsp_ns, 0)))
        p.extend(encode_uvarint(max(s.max_target_ns, 0)))
        p.extend(encode_string_utf8(s.tid_hex))
        p.extend(encode_u32_varint(s.first_active))
        p.extend(encode_u32_varint(s.mutator_count))
        event_blobs.extend(wrap_event_record(EVT_HELIX_STRAGGLER, bytes(p)))
        counts["helix.StwStraggler"] += 1

    # 4. Emit HelixSTW_End / Work summary events (+ optional jdk.GCHeapSummary;
    #    when no `--stats-csv` was supplied, also synthesize standard
    #    `jdk.GarbageCollection` / `jdk.SafepointBegin` / `jdk.GCPhasePause`
    #    events so standalone `--perfetto` or `--ftrace` captures produce a full
    #    JFR GC timeline).
    synthesize_gc_from_summaries = len(telemetry.csv_records) == 0
    for idx, u in enumerate(telemetry.stw_summaries):
        ttsp_clamped = max(u.ttsp_ns, 0)
        work_clamped = max(u.work_ns, 0)
        dur = max(ttsp_clamped + work_clamped, 0)
        end_ts = u_ts_map.get(idx)
        if end_ts is not None:
            # `HelixSTW_End` timestamp is pause-end; anchor interval at start
            # and shrink `dur` if clamping to `base_tick` so end stays exact.
            start_ts = max(end_ts - dur, base_tick)
            dur = max(end_ts - start_ts, 0)
        else:
            synth_tick += 1000
            start_ts = synth_tick
            end_ts = start_ts + dur
        synth_tick = max(synth_tick, end_ts)
        max_end_tick = max(max_end_tick, start_ts + dur)

        summary_gc_id: Optional[int] = None
        if synthesize_gc_from_summaries:
            summary_gc_id = emit_gc_cycle(start_ts, dur, u.phase)
            coord_tid = cp.intern_thread("Helix GC Coordinator", os_tid=1)
            safepoint_id += 1
            eff_ttsp = min(ttsp_clamped, dur)
            eff_work = max(dur - eff_ttsp, 0)
            p_sp = bytearray()
            p_sp.extend(encode_uvarint(start_ts))
            p_sp.extend(encode_uvarint(eff_ttsp))
            p_sp.extend(encode_uvarint(coord_tid))
            p_sp.extend(encode_uvarint(safepoint_id))
            p_sp.extend(encode_u32_varint(0))
            p_sp.extend(encode_u32_varint(0))
            event_blobs.extend(wrap_event_record(EVT_SAFEPOINT_BEGIN, bytes(p_sp)))
            counts["jdk.SafepointBegin"] += 1

            p_pw = bytearray()
            p_pw.extend(encode_uvarint(start_ts + eff_ttsp))
            p_pw.extend(encode_uvarint(eff_work))
            p_pw.extend(encode_uvarint(coord_tid))
            p_pw.extend(encode_u32_varint(summary_gc_id))
            p_pw.extend(encode_string_utf8(u.phase))
            event_blobs.extend(wrap_event_record(EVT_GC_PHASE_PAUSE, bytes(p_pw)))
            counts["jdk.GCPhasePause"] += 1

        p = bytearray()
        p.extend(encode_uvarint(start_ts))
        p.extend(encode_uvarint(dur))
        p.extend(encode_string_utf8(u.phase))
        p.extend(encode_uvarint(ttsp_clamped))
        p.extend(encode_uvarint(work_clamped))
        p.extend(encode_u32_varint(u.free_regions))
        p.extend(encode_u32_varint(u.committed_regions))
        p.extend(encode_u32_varint(u.pinned_regions))
        event_blobs.extend(wrap_event_record(EVT_HELIX_STW_SUMMARY, bytes(p)))
        counts["helix.StwSummary"] += 1

        if region_size_bytes > 0 and u.committed_regions > 0:
            owner_gc_id = (
                summary_gc_id
                if summary_gc_id is not None
                else (last_gc_id if last_gc_id > 0 else emit_gc_cycle(start_ts, dur, u.phase))
            )
            when_id = cp.intern(TYPE_GC_WHEN, "After GC")
            used_reg = max(u.committed_regions - u.free_regions, 0)
            event_blobs.extend(
                _encode_heap_summary(
                    start_ts + dur,
                    owner_gc_id,
                    when_id,
                    used_reg * region_size_bytes,
                    u.committed_regions * region_size_bytes,
                )
            )
            counts["jdk.GCHeapSummary"] += 1

    # 5. Emit concurrent spans parsed from ftrace
    for idx, c in enumerate(telemetry.conc_spans):
        dur = max(c.duration_ns, 0)
        ts = c_ts_map.get(idx)
        if ts is None:
            synth_tick += 1000
            ts = synth_tick
        synth_tick = max(synth_tick, ts + dur)
        max_end_tick = max(max_end_tick, ts + dur)
        owner_gc_id = last_gc_id if last_gc_id > 0 else emit_gc_cycle(ts, dur, c.name, pause_ns=0)
        conc_tid = cp.intern_thread("Helix GC Background", os_tid=2)
        p = bytearray()
        p.extend(encode_uvarint(ts))
        p.extend(encode_uvarint(dur))
        p.extend(encode_uvarint(conc_tid))
        p.extend(encode_u32_varint(owner_gc_id))
        p.extend(encode_string_utf8(c.name))
        event_blobs.extend(wrap_event_record(EVT_GC_PHASE_CONCURRENT, bytes(p)))
        counts["jdk.GCPhaseConcurrent"] += 1

    # 6. Emit periodic native memory footprint summary events parsed from Perfetto
    for idx, m in enumerate(telemetry.native_memory_records):
        if idx in nm_ts_map:
            ts = nm_ts_map[idx]
        else:
            synth_tick += 1000
            ts = synth_tick
        synth_tick = max(synth_tick, ts)
        max_end_tick = max(max_end_tick, ts)
        p_nm = bytearray()
        p_nm.extend(encode_uvarint(ts))
        p_nm.extend(encode_uvarint(max(m.meta_bytes, 0)))
        p_nm.extend(encode_uvarint(max(m.runtime_buffers_bytes, 0)))
        p_nm.extend(encode_uvarint(max(m.diagnostics_bytes, 0)))
        p_nm.extend(encode_uvarint(max(m.heap_free_muzzy_bytes, 0)))
        p_nm.extend(encode_uvarint(max(m.heap_free_clean_bytes, 0)))
        event_blobs.extend(wrap_event_record(EVT_HELIX_NATIVE_MEMORY, bytes(p_nm)))
        counts["helix.NativeMemorySummary"] += 1

    # 7. Emit standalone `[HELIX_DIAG_STALL]` or Perfetto `HelixAllocStall` records
    #    only when CSV lacks `alloc_stall` rows. In `HelixAlloc.c` (lines
    #    1142-1173), every stall emits Perfetto `HelixAllocStall` and CSV
    #    `alloc_stall` before the threshold-filtered `[HELIX_DIAG_STALL]` stderr
    #    line. Therefore `[HELIX_DIAG_STALL]` has no timestamp of its own and
    #    only enriches whichever timestamped primary stall source (`CSV` >
    #    windowed `Perfetto` ring) is present; unmatched lines (e.g., outside a
    #    ring-buffered Perfetto window) are not synthesized past capture end.
    if not has_csv_alloc_stalls:
        if has_perfetto_stalls:
            for idx, ps in enumerate(telemetry.perfetto_stalls):
                if idx in ps_ts_map:
                    p_st = ps_ts_map[idx]
                else:
                    synth_tick += 1000
                    p_st = synth_tick
                y_w = ps.young_wait_ns
                o_w = ps.old_wait_ns
                min_reg = ps.min_regions
                matched_ds = pop_matching_diag_stall(ps.cause, ps.wall_ns)
                if matched_ds is not None:
                    y_w = matched_ds.young_wait_ns
                    o_w = matched_ds.old_wait_ns
                    min_reg = matched_ds.min_regions
                elif y_w == 0 and o_w == 0:
                    if ps.cause.startswith(("old_", "sync_old")):
                        o_w = max(ps.wall_ns - ps.assist_ns, 0)
                    elif ps.cause == "young_gc":
                        y_w = max(ps.wall_ns - ps.assist_ns, 0)
                emit_alloc_stall_event(
                    p_st,
                    ps.wall_ns,
                    ps.cause,
                    ps.cpu_ns,
                    ps.assist_ns,
                    y_w,
                    o_w,
                    min_reg,
                    os_tid=ps.tid if ps.tid >= 3 else 3,
                )
                synth_tick = max(synth_tick, p_st + max(ps.wall_ns, 0))
                max_end_tick = max(max_end_tick, p_st + max(ps.wall_ns, 0))
        else:
            for ds in telemetry.diag_stalls:
                synth_tick += 1000
                d_st = synth_tick
                emit_alloc_stall_event(
                    d_st,
                    ds.wall_ns,
                    ds.cause,
                    ds.cpu_ns,
                    ds.assist_ns,
                    ds.young_wait_ns,
                    ds.old_wait_ns,
                    ds.min_regions,
                )
                synth_tick = max(synth_tick, d_st + max(ds.wall_ns, 0))
                max_end_tick = max(max_end_tick, d_st + max(ds.wall_ns, 0))

    final_duration_ns = min(max(max_end_tick - base_tick, 1_000_000), (1 << 62) - 1)
    if epoch_start_ns is None:
        epoch_start_ns = max(0, time.time_ns() - final_duration_ns)
    else:
        epoch_start_ns = max(0, min(epoch_start_ns, (1 << 62) - 1))
    safe_base_tick = max(0, min(base_tick, (1 << 62) - 1))

    checkpoint_blob = cp.build_checkpoint_event(safe_base_tick)
    metadata_blob = build_metadata_event(safe_base_tick)

    header_len = 68
    cp_offset = header_len + len(event_blobs)
    meta_offset = cp_offset + len(checkpoint_blob)
    chunk_size = meta_offset + len(metadata_blob)

    header = struct.pack(
        ">4sHHQQQqqqqI",
        JFR_MAGIC,
        JFR_MAJOR,
        JFR_MINOR,
        chunk_size,
        cp_offset,
        meta_offset,
        epoch_start_ns,
        final_duration_ns,
        safe_base_tick,
        1_000_000_000,
        JFR_FEATURE_COMPRESSED_INTS,
    )
    if len(header) != header_len:
        raise RuntimeError(f"Unexpected JFR header length: {len(header)}")

    out_path.parent.mkdir(parents=True, exist_ok=True)
    with out_path.open("wb") as fp:
        fp.write(header)
        fp.write(event_blobs)
        fp.write(checkpoint_blob)
        fp.write(metadata_blob)
    return counts


# =============================================================================
# Built-In Deterministic Self-Test (incl. real `jfr` CLI binary validation)
# =============================================================================

def run_self_test() -> int:
    tmp_base = Path(os.environ.get("TMPDIR") or (Path.cwd() / "target/Debug"))
    tmp_base.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="helix_jfr_selftest_", dir=str(tmp_base)) as td:
        d = Path(td)
        csv_p = d / "gc.csv"
        # Use realistic machine-uptime monotonic timestamps (e.g. ~5 days uptime)
        # to verify cross-clock-domain re-anchoring against trace-relative XML.
        uptime_ns = 432_000_000_000_000
        csv_p.write_text(
            "event_type,phase,start_ns,ttsp_ns,work_ns,time_ns\n"
            f"stw_pause,young_stw,{uptime_ns},25000,85000,110000\n"
            f"concurrent_phase,old_crdt,{uptime_ns + 5_000_000},0,420000,420000\n"
            f"stw_pause,old_group_stw,{uptime_ns + 10_000_000},650000,140000,790000\n"
            f"alloc_stall,old_mark,{uptime_ns + 12_000_000},1850000,450000,340000000\n"
            f"stw_pause,full_stw,{uptime_ns + 20_000_000},40000,2100000,2140000\n",
            encoding="utf-8",
        )
        diag_p = d / "diag.log"
        diag_p.write_text(
            "[HELIX_DIAG_STW] phase=old_group_stw total=0.790ms ttsp=0.650ms "
            "work=0.140ms (preRel=0.120 disarm=0.010 wake=0.010 post=0.005 woke=2 | "
            "lock=0.005 mach=0.012 arm=0.008 heavy=0.020 poll=0.605 firstAct=2/4 "
            "yields=3 maxStrag=0.590 | stwW=2 join=0.015 concW=1 drains=0 steals=0 "
            "stalled=0 chase=0 free=12/64)\n"
            "[HELIX_DIAG_STALL] cause=old_mark wall=340.000ms cpu=1.850ms "
            "youngWait=4.200ms oldWait=335.350ms assist=0.450ms minReg=2 free=6/64\n",
            encoding="utf-8",
        )
        ftrace_p = d / "ftrace.log"
        # Include overlapping multi-TID kernel ftrace lines, Linux kernel
        # `ktid=` suffix, and `C|` native-memory counters.
        ftrace_p.write_text(
            "  gc-bg-2001  [001] ..... 100.000000: tracing_mark_write: B|1234|HelixConc_OldMark\n"
            "  worker-2002 [002] ..... 100.001000: tracing_mark_write: B|1234|HelixConc_Assist\n"
            "  gc-bg-2001  [001] ..... 100.001200: tracing_mark_write: B|1234|HelixSTW_TTSP:old_group_stw\n"
            "  gc-bg-2001  [001] ..... 100.001850: tracing_mark_write: I|1234|HelixSTW_Straggler:old_group_stw ttsp_us=650 max_target_us=590 tid=0x16b7eb000 active=2/4 ktid=2002\n"
            "  gc-bg-2001  [001] ..... 100.001850: tracing_mark_write: E|1234\n"
            "  gc-bg-2001  [001] ..... 100.001850: tracing_mark_write: B|1234|HelixSTW_Work:old_group_stw\n"
            "  gc-bg-2001  [001] ..... 100.001990: tracing_mark_write: I|1234|HelixSTW_End:old_group_stw ttsp_us=650 work_us=140 free_reg=12 comm_reg=64 pinned_reg=2\n"
            "  gc-bg-2001  [001] ..... 100.001990: tracing_mark_write: E|1234\n"
            "  gc-bg-2001  [001] ..... 100.001991: tracing_mark_write: C|1234|HelixMem_MetaKiB|2048\n"
            "  gc-bg-2001  [001] ..... 100.001992: tracing_mark_write: C|1234|HelixMem_RuntimeBufKiB|64\n"
            "  gc-bg-2001  [001] ..... 100.001993: tracing_mark_write: C|1234|HelixMem_DiagBufKiB|384\n"
            "  gc-bg-2001  [001] ..... 100.001994: tracing_mark_write: C|1234|HelixMem_FreeMuzzyKiB|512\n"
            "  gc-bg-2001  [001] ..... 100.001995: tracing_mark_write: C|1234|HelixMem_FreeCleanKiB|1024\n"
            "  gc-bg-2001  [001] ..... 100.002000: tracing_mark_write: E|1234\n"
            "  worker-2002 [002] ..... 100.005000: tracing_mark_write: E|1234\n",
            encoding="utf-8",
        )
        xml_p = d / "signposts.xml"
        # Nested xctrace-style narrative with `fmt` attribute & trace-relative timestamp (15 ms).
        xml_p.write_text(
            "<trace-query-result><node><row>"
            "<start-time id=\"t1\">15000000</start-time>"
            "<narrative><string fmt=\"phase=young_stw ttsp_us=520 max_target_us=505 straggler_tid=0x16f001000 active=1/8\">msg</string></narrative>"
            "</row></node></trace-query-result>\n",
            encoding="utf-8",
        )

        def check(cond: bool, msg: str) -> None:
            if not cond:
                raise RuntimeError(f"SELF-TEST FAIL: {msg}")

        # Verify 32-bit varint clamp stays <= 5 bytes even on >32-bit inputs.
        check(len(encode_u32_varint(1 << 40)) <= 5, "encode_u32_varint exceeded 5 bytes")
        check(encode_u32_varint(-5) == b"\x00", "encode_u32_varint negative clamp")
        # Verify "never" re-anchor preserves earlier raw timestamps without clamping to primary_base.
        never_s, _, _, _ = _reanchor_secondary_timestamps(
            500_000_000_000_000,
            [StragglerRecord(15_000_000, "young_stw", 1000, 1000, "0x1", 1, 2, source="signpost")],
            [],
            [],
            reanchor_mode="never",
        )
        check(never_s[0] == 15_000_000, f"never mode mutated raw timestamp: {never_s}")

        tel = ParsedTelemetry()
        tel.csv_records.extend(parse_stats_csv(csv_p))
        tel.diag_records.extend(parse_diag_log(diag_p))
        tel.diag_stalls.extend(parse_diag_stalls(diag_p))
        ft_s, ft_u, ft_c = parse_ftrace_log(ftrace_p)
        ft_nm = parse_ftrace_native_memory(ftrace_p)
        check(
            len(ft_nm) == 1
            and ft_nm[0].meta_bytes == 2048 * 1024
            and ft_nm[0].heap_free_clean_bytes == 1024 * 1024,
            f"ftrace C| native memory mismatch: {ft_nm}",
        )
        check(
            [(c.name, c.duration_ns) for c in ft_c]
            == [("HelixConc_OldMark", 2_000_000), ("HelixConc_Assist", 4_000_000)],
            f"per-TID ftrace mismatch: {ft_c}",
        )
        tel.stragglers.extend(ft_s)
        tel.stw_summaries.extend(ft_u)
        tel.conc_spans.extend(ft_c)
        sp_s, sp_u = parse_signpost_xml(xml_p)
        check(len(sp_s) == 1 and sp_s[0].tid_hex == "0x16f001000", f"signpost xml mismatch: {sp_s}")
        tel.stragglers.extend(sp_s)
        tel.stw_summaries.extend(sp_u)

        perf_p = d / "perfetto.json"
        perf_p.write_text(
            json.dumps(
                {
                    "displayTimeUnit": "ms",
                    "traceEvents": [
                        {
                            "name": "thread_name",
                            "ph": "M",
                            "pid": 1234,
                            "tid": 4660,
                            "args": {"name": "helix-gc-bg"},
                        },
                        {
                            "name": "HelixSTW_Straggler",
                            "cat": "gc,stw",
                            "ph": "i",
                            "s": "t",
                            "ts": 1000.25,
                            "pid": 1234,
                            "tid": 4660,
                            "args": {
                                "phase": "young_stw",
                                "ttspUs": 610,
                                "maxTargetUs": 580,
                                "stragglerTid": "0x1234",
                                "stragglerKernelTid": 4660,
                                "active": 1,
                                "mutators": 4,
                            },
                        },
                        {
                            "name": "HelixSTW_Work",
                            "cat": "gc,stw",
                            "ph": "X",
                            "ts": 1000.61,
                            "dur": 120.5,
                            "pid": 1234,
                            "tid": 4660,
                            "args": {
                                "phase": "young_stw",
                                "ttspUs": 610,
                                "freeRegions": 40,
                                "committedRegions": 64,
                                "pinnedRegions": 1,
                            },
                        },
                        {
                            "name": "HelixConc_OldMark",
                            "cat": "gc,conc",
                            "ph": "X",
                            "ts": 1150.0,
                            "dur": 850.0,
                            "pid": 1234,
                            "tid": 4661,
                        },
                        {
                            "name": "HelixNativeMemory",
                            "cat": "gc,memory",
                            "ph": "C",
                            "ts": 1200.5,
                            "pid": 1234,
                            "tid": 1,
                            "args": {
                                "metaBytes": 2097152,
                                "runtimeBuffersBytes": 65536,
                                "diagnosticsBytes": 393216,
                                "heapFreeMuzzyBytes": 524288,
                                "heapFreeCleanBytes": 1048576,
                            },
                        },
                        {
                            "name": "HelixAllocStall",
                            "cat": "gc,alloc",
                            "ph": "X",
                            "ts": 1250.0,
                            "dur": 85000.0,
                            "pid": 1234,
                            "tid": 7,
                            "args": {
                                "cause": "old_evac",
                                "cpuNs": 600000,
                                "assistNs": 200000,
                                "minRegions": 1,
                            },
                        },
                    ],
                }
            ),
            encoding="utf-8",
        )
        nm_recs, ps_recs = parse_perfetto_events(perf_p)
        check(len(ps_recs) == 1 and ps_recs[0].cause == "old_evac", f"ps_recs={ps_recs}")
        tel.native_memory_records.extend(nm_recs)
        tel.perfetto_stalls.extend(ps_recs)

        out_jfr = d / "helix_selftest.jfr"
        counts = write_jfr(tel, out_jfr, region_size_bytes=262144, epoch_start_ns=1_700_000_000_000_000_000)
        check(counts["jdk.GarbageCollection"] == 3, f"counts={counts}")
        check(counts["jdk.GCPhasePause"] == 3, f"counts={counts}")
        check(counts["jdk.GCPhaseConcurrent"] == 3, f"counts={counts}")
        check(counts["jdk.SafepointBegin"] == 3, f"counts={counts}")
        check(counts["jdk.GCHeapSummary"] == 2, f"counts={counts}")
        check(counts["helix.SlowStwBreakdown"] == 1, f"counts={counts}")
        check(counts["helix.StwStraggler"] == 2, f"counts={counts}")
        check(counts["helix.StwSummary"] == 1, f"counts={counts}")
        check(counts["helix.NativeMemorySummary"] == 1, f"counts={counts}")
        check(counts["helix.AllocationStall"] == 1, f"counts={counts}")

        tel_perf_only = ParsedTelemetry(native_memory_records=nm_recs, perfetto_stalls=ps_recs)
        c_perf_only = write_jfr(tel_perf_only, d / "helix_perf_only.jfr")
        check(c_perf_only["helix.AllocationStall"] == 1, f"c_perf_only={c_perf_only}")

        # Verify out-of-order concurrent `[HELIX_DIAG_STALL]` enrichment across
        # exact microsecond boundaries (`delta_us = 0, +1, -2` match at 2000ns,
        # rejection at 2001ns), same-bucket FIFO tie-break, negative-wall safety,
        # 3-way CSV > Perfetto > diag priority, and unstretched chunk duration.
        tel_ooo = ParsedTelemetry(
            csv_records=[
                CsvRecord("alloc_stall", "young_gc", uptime_ns, 100_000, 50_000, 6_000_200),
                CsvRecord("alloc_stall", "young_gc", uptime_ns + 5_000_000, 100_000, 50_000, 6_000_300),
                CsvRecord("alloc_stall", "young_gc", uptime_ns + 10_000_000, 200_000, 80_000, 7_500_700),
                CsvRecord("alloc_stall", "young_gc", uptime_ns + 20_000_000, 300_000, 90_000, 9_002_000),
                CsvRecord("alloc_stall", "young_gc", uptime_ns + 22_000_000, 300_000, 90_000, 12_002_001),
                CsvRecord("alloc_stall", "young_gc", uptime_ns + 25_000_000, 0, 0, 500),
            ],
            perfetto_stalls=ps_recs,  # 3-way priority: suppressed because CSV has alloc_stall rows
            diag_stalls=[
                # Reversed order + exact +1us & -2us (2000ns) match + 2001ns reject + same-bucket FIFO + negative wall + extra unmatched
                AllocStallRecord(None, 9_000_000, 300_000, 90_000, 8_910_000, 0, 2, "young_gc", source="diag"),
                AllocStallRecord(None, 6_000_000, 100_000, 50_000, 5_950_000, 0, 3, "young_gc", source="diag"),
                AllocStallRecord(None, 6_000_000, 100_000, 50_000, 5_950_000, 0, 8, "young_gc", source="diag"),
                AllocStallRecord(None, 7_501_000, 200_000, 80_000, 7_421_000, 0, 4, "young_gc", source="diag"),
                AllocStallRecord(None, 12_000_000, 300_000, 90_000, 11_910_000, 0, 7, "young_gc", source="diag"),
                AllocStallRecord(None, -5000, 0, 0, 0, 0, 6, "young_gc", source="diag"),
                AllocStallRecord(None, 500_000_000, 100_000, 0, 500_000_000, 0, 1, "young_gc", source="diag"),
            ],
        )
        ooo_jfr = d / "helix_ooo_stalls.jfr"
        c_ooo = write_jfr(tel_ooo, ooo_jfr)
        check(c_ooo["helix.AllocationStall"] == 6, f"ooo stall duplication: {c_ooo}")
        raw_ooo = ooo_jfr.read_bytes()
        dur_ooo = struct.unpack(">q", raw_ooo[40:48])[0]
        check(dur_ooo < 100_000_000, f"ooo stall chunk duration stretched: {dur_ooo}")
        # Perfetto + diag-log without CSV enriches Perfetto stalls without duplicating diag stalls.
        tel_perf_diag = ParsedTelemetry(
            native_memory_records=nm_recs,
            perfetto_stalls=ps_recs,
            diag_stalls=[
                AllocStallRecord(None, 85_000_000, 600_000, 200_000, 1_100_000, 83_700_000, 5, "old_evac", source="diag"),
                AllocStallRecord(None, 400_000_000, 100_000, 0, 0, 400_000_000, 1, "old_evac", source="diag"),
            ],
        )
        perf_diag_jfr = d / "helix_perf_diag.jfr"
        c_perf_diag = write_jfr(tel_perf_diag, perf_diag_jfr)
        check(c_perf_diag["helix.AllocationStall"] == 1, f"perf+diag duplication: {c_perf_diag}")
        dur_perf_diag = struct.unpack(">q", perf_diag_jfr.read_bytes()[40:48])[0]
        check(dur_perf_diag < 200_000_000, f"perf+diag chunk duration stretched: {dur_perf_diag}")
        # Standalone diag_stalls still emit when neither CSV nor Perfetto has stall rows.
        tel_diag_only = ParsedTelemetry(diag_stalls=tel_ooo.diag_stalls[:2])
        c_diag_only = write_jfr(tel_diag_only, d / "helix_diag_only.jfr")
        check(c_diag_only["helix.AllocationStall"] == 2, f"c_diag_only={c_diag_only}")

        # Standalone Perfetto JSON -> full JFR timeline (no CSV / ftrace).
        p_s, p_u, p_c, p_nm = parse_perfetto_trace(perf_p)
        check(
            len(p_s) == 1 and p_s[0].tid_hex == "0x1234"
            and len(p_u) == 1 and p_u[0].phase == "young_stw"
            and len(p_c) == 1 and p_c[0].name == "HelixConc_OldMark"
            and len(p_nm) == 1,
            f"parse_perfetto_trace mismatch: {(p_s, p_u, p_c, p_nm)}",
        )
        tel_perf_only = ParsedTelemetry(
            stragglers=p_s,
            stw_summaries=p_u,
            conc_spans=p_c,
            native_memory_records=p_nm,
        )
        perf_only_jfr = d / "helix_perfetto_only.jfr"
        p_counts = write_jfr(
            tel_perf_only,
            perf_only_jfr,
            region_size_bytes=262144,
            epoch_start_ns=1_700_000_000_000_000_000,
        )
        check(p_counts["jdk.GarbageCollection"] == 1, f"p_counts={p_counts}")
        check(p_counts["jdk.SafepointBegin"] == 1, f"p_counts={p_counts}")
        check(p_counts["jdk.GCPhasePause"] == 1, f"p_counts={p_counts}")
        check(p_counts["jdk.GCPhaseConcurrent"] == 1, f"p_counts={p_counts}")
        check(p_counts["jdk.GCHeapSummary"] == 1, f"p_counts={p_counts}")
        check(p_counts["helix.StwStraggler"] == 1, f"p_counts={p_counts}")
        check(p_counts["helix.StwSummary"] == 1, f"p_counts={p_counts}")
        check(p_counts["helix.NativeMemorySummary"] == 1, f"p_counts={p_counts}")

        raw = out_jfr.read_bytes()
        check(raw[:4] == JFR_MAGIC, "bad JFR magic")
        chunk_sz = struct.unpack(">Q", raw[8:16])[0]
        dur_ns = struct.unpack(">q", raw[40:48])[0]
        check(chunk_sz == len(raw), f"chunk_sz={chunk_sz} != len={len(raw)}")
        check(dur_ns < 60_000_000_000, f"re-anchored chunk duration stretched: {dur_ns}")

        # Verify Perfetto native memory timestamps never precede chunk.startTicks
        # under low-uptime CSV (< 1h) or `--reanchor-secondary never`, and verify
        # malformed/null/bool args degrade safely without raising.
        tel_low = ParsedTelemetry(
            csv_records=[
                CsvRecord("stw", "young_stw", 1_800_000_000_000, 50_000, 350_000, 400_000)
            ],
            native_memory_records=[
                NativeMemoryRecord(1_200_500, 2097152, 65536, 393216, 524288, 1048576)
            ],
        )
        for mode in ("auto", "never", "always"):
            jfr_mode = d / f"helix_nm_{mode}.jfr"
            c_mode = write_jfr(tel_low, jfr_mode, reanchor_mode=mode)
            check(c_mode["helix.NativeMemorySummary"] == 1, f"mode={mode} counts={c_mode}")
            raw_m = jfr_mode.read_bytes()
            start_ticks_m = struct.unpack(">q", raw_m[48:56])[0]
            expected_base = 1_800_000_000_000 if mode == "always" else 1_200_500
            check(start_ticks_m == expected_base, f"mode={mode} start_ticks={start_ticks_m} != {expected_base}")
        perf_edge = d / "perfetto_edge.json"
        perf_edge.write_text(
            json.dumps([
                {"name": "HelixNativeMemory", "ph": "C", "ts": True, "args": {"metaBytes": None, "runtimeBuffersBytes": "bad", "diagnosticsBytes": 128}}
            ]),
            encoding="utf-8",
        )
        edge_recs = parse_perfetto_json(perf_edge)
        check(len(edge_recs) == 1 and edge_recs[0].timestamp_ns is None and edge_recs[0].diagnostics_bytes == 128, f"edge_recs={edge_recs}")

        jfr_bin = shutil.which("jfr")
        if jfr_bin:
            for check_jfr in (out_jfr, perf_only_jfr, ooo_jfr, perf_diag_jfr):
                res_sum = subprocess.run(
                    [jfr_bin, "summary", str(check_jfr)],
                    capture_output=True,
                    text=True,
                    check=False,
                )
                if res_sum.returncode != 0:
                    print(f"FAIL: `jfr summary` failed on {check_jfr.name}:\n{res_sum.stdout}\n{res_sum.stderr}", file=sys.stderr)
                    return 1
            res_pr_ooo = subprocess.run(
                [jfr_bin, "print", str(ooo_jfr)],
                capture_output=True,
                text=True,
                check=False,
            )
            if res_pr_ooo.returncode != 0:
                print(f"FAIL: `jfr print` failed on ooo_stalls:\n{res_pr_ooo.stdout}\n{res_pr_ooo.stderr}", file=sys.stderr)
                return 1
            for expected in ("minRegions = 3", "minRegions = 8", "minRegions = 4", "minRegions = 2", "minRegions = 6"):
                if expected not in res_pr_ooo.stdout:
                    print(f"FAIL: missing `{expected}` in ooo_stalls `jfr print` output:\n{res_pr_ooo.stdout}", file=sys.stderr)
                    return 1
            if "minRegions = 7" in res_pr_ooo.stdout:
                print(f"FAIL: 2001ns out-of-tolerance diag stall unexpectedly matched:\n{res_pr_ooo.stdout}", file=sys.stderr)
                return 1
            res_pr_pd = subprocess.run(
                [jfr_bin, "print", str(perf_diag_jfr)],
                capture_output=True,
                text=True,
                check=False,
            )
            if res_pr_pd.returncode != 0:
                print(f"FAIL: `jfr print` failed on perf_diag:\n{res_pr_pd.stdout}\n{res_pr_pd.stderr}", file=sys.stderr)
                return 1
            if "minRegions = 5" not in res_pr_pd.stdout or not re.search(r"1\.1\d*\s*ms", res_pr_pd.stdout) or not re.search(r"83\.7\d*\s*ms", res_pr_pd.stdout):
                print(f"FAIL: missing enriched perf_diag fields in `jfr print` output:\n{res_pr_pd.stdout}", file=sys.stderr)
                return 1
            res_pr = subprocess.run(
                [jfr_bin, "print", str(out_jfr)],
                capture_output=True,
                text=True,
                check=False,
            )
            if res_pr.returncode != 0:
                print(f"FAIL: `jfr print` failed:\n{res_pr.stdout}\n{res_pr.stderr}", file=sys.stderr)
                return 1
            for expected in (
                "jdk.GarbageCollection",
                "HelixYoungGC",
                "HelixOldGC",
                "HelixFullGC",
                "jdk.GCPhasePause",
                "jdk.GCPhaseConcurrent",
                "jdk.SafepointBegin",
                "jdk.GCHeapSummary",
                "helix.SlowStwBreakdown",
                "helix.StwStraggler",
                "0x16b7eb000",
                "0x16f001000",
                "helix.StwSummary",
                "helix.NativeMemorySummary",
                "helix.AllocationStall",
                "old_mark",
            ):
                if expected not in res_pr.stdout:
                    print(f"FAIL: missing `{expected}` in `jfr print` output:\n{res_pr.stdout}", file=sys.stderr)
                    return 1
            res_pr_p = subprocess.run(
                [jfr_bin, "print", str(perf_only_jfr)],
                capture_output=True,
                text=True,
                check=False,
            )
            if res_pr_p.returncode != 0:
                print(f"FAIL: `jfr print` failed on perfetto-only:\n{res_pr_p.stdout}\n{res_pr_p.stderr}", file=sys.stderr)
                return 1
            for expected in (
                "jdk.GarbageCollection",
                "jdk.SafepointBegin",
                "jdk.GCPhasePause",
                "jdk.GCPhaseConcurrent",
                "HelixConc_OldMark",
                "helix.StwStraggler",
                "0x1234",
                "helix.NativeMemorySummary",
            ):
                if expected not in res_pr_p.stdout:
                    print(f"FAIL: missing `{expected}` in perfetto-only `jfr print`:\n{res_pr_p.stdout}", file=sys.stderr)
                    return 1
            print(f"[export-helix-jfr SELF-TEST PASS] validated with `{jfr_bin}` (events={sum(counts.values())}, perfetto_only={sum(p_counts.values())})")
        else:
            print(f"[export-helix-jfr SELF-TEST PASS] binary wire check OK (`jfr` CLI not on PATH; events={sum(counts.values())}, perfetto_only={sum(p_counts.values())})")
    return 0


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(
        description="Export Scala Native Helix GC telemetry to standard JFR v2.0 (.jfr)"
    )
    ap.add_argument("--self-test", action="store_true", help="Run built-in binary & `jfr` CLI round-trip self-test")
    ap.add_argument("--stats-csv", type=Path, help="Path to Helix GC_STATS_FILE CSV")
    ap.add_argument("--diag-log", type=Path, help="Path to stderr log containing [HELIX_DIAG_STW] lines")
    ap.add_argument("--ftrace", type=Path, help="Path to Linux GC_HELIX_FTRACE_PATH log")
    ap.add_argument("--signpost-xml", type=Path, help="Path to macOS `xctrace export` os-signpost XML")
    ap.add_argument("--perfetto", type=Path, help="Path to Helix Perfetto JSON trace (`GC_HELIX_PERFETTO_PATH`)")
    ap.add_argument("--region-size-bytes", type=int, default=0, help="Heap region size in bytes (enables jdk.GCHeapSummary)")
    ap.add_argument(
        "--reanchor-secondary",
        choices=("auto", "always", "never"),
        default="auto",
        help="Clock-domain alignment for ftrace/signpost inputs relative to primary clock (default: auto)",
    )
    ap.add_argument(
        "--epoch-start-ns",
        type=int,
        default=None,
        help="Optional explicit chunk start epoch in nanoseconds (for deterministic output)",
    )
    ap.add_argument("--out", "-o", type=Path, help="Output .jfr file path")
    args = ap.parse_args(argv)

    if args.self_test:
        try:
            return run_self_test()
        except RuntimeError as exc:
            print(str(exc), file=sys.stderr)
            return 1

    if not args.out:
        ap.error("--out is required unless --self-test is specified")
    if not any([args.stats_csv, args.diag_log, args.ftrace, args.signpost_xml, args.perfetto]):
        ap.error("Provide at least one input: --stats-csv, --diag-log, --ftrace, --signpost-xml, or --perfetto")
    if args.region_size_bytes < 0:
        ap.error("--region-size-bytes must be >= 0")

    tel = ParsedTelemetry()
    try:
        if args.stats_csv:
            tel.csv_records.extend(parse_stats_csv(args.stats_csv))
        if args.diag_log:
            tel.diag_records.extend(parse_diag_log(args.diag_log))
            tel.diag_stalls.extend(parse_diag_stalls(args.diag_log))
        if args.ftrace:
            s, u, c = parse_ftrace_log(args.ftrace)
            tel.stragglers.extend(s)
            tel.stw_summaries.extend(u)
            tel.conc_spans.extend(c)
            if not args.perfetto:
                tel.native_memory_records.extend(parse_ftrace_native_memory(args.ftrace))
        if args.signpost_xml:
            s, u = parse_signpost_xml(args.signpost_xml)
            tel.stragglers.extend(s)
            tel.stw_summaries.extend(u)
        if args.perfetto:
            p_s, p_u, p_c, p_nm, ps_r = _parse_perfetto_all(args.perfetto)
            tel.native_memory_records.extend(p_nm)
            tel.perfetto_stalls.extend(ps_r)
            if not args.ftrace and not args.signpost_xml:
                tel.stragglers.extend(p_s)
                tel.stw_summaries.extend(p_u)
                tel.conc_spans.extend(p_c)
        counts = write_jfr(
            tel,
            args.out,
            region_size_bytes=args.region_size_bytes,
            epoch_start_ns=args.epoch_start_ns,
            reanchor_mode=args.reanchor_secondary,
        )
        out_size = args.out.stat().st_size
    except (OSError, ET.ParseError, json.JSONDecodeError, ValueError, RuntimeError) as exc:
        print(f"ERROR: JFR export failed: {exc}", file=sys.stderr)
        return 2

    total = sum(counts.values())
    non_zero = [f"{k}={v}" for k, v in counts.items() if v > 0]
    detail = f": {', '.join(non_zero)}" if non_zero else ""
    print(f"Wrote {args.out} ({out_size} bytes, {total} events){detail}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
