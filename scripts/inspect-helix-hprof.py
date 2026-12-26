#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""
Clean-room HPROF 1.0.2 binary heap snapshot validator & forensic inspector for
Scala Native Helix GC (Apache-2.0).

Features:
  - Strict HPROF 1.0.2 binary framing, referential integrity, duplicate-ID
    detection, STACK_TRACE / LOAD_CLASS / UTF-8 / delta-field CLASS_DUMP +
    INSTANCE_DUMP conformance validation (--validate).
  - Supports both 64-bit (idSize=8) and 32-bit (idSize=4) snapshots, segmented
    (0x1C + 0x2C) and unsegmented (0x0C) heap dumps.
  - Per-class shallow histogram (--top N).
  - Exact Cooper-Harvey-Kennedy iterative dominator tree retained-size analysis
    (--dominators, with optional --no-pin-roots).
  - Helix Pin Forensics decoding ROOT_JNI_LOCAL sentinel threadSerial markers
    0x50494E01 (PERMANENT_PIN) and 0x50494E02 (CYCLE_PIN) with frameNumber =
    Helix regionId, plus exact non-double-counting per-region group retained
    size (--pins).
  - Shortest BFS path from GC roots to any object ID (--path-to-root 0x...).
  - Optional machine-readable JSON summary (--json).
"""

import argparse
from collections import defaultdict, deque
import json
import os
import re
import struct
import sys

HPROF_MAGIC = b"JAVA PROFILE 1.0.2\x00"

TAG_UTF8 = 0x01
TAG_LOAD_CLASS = 0x02
TAG_UNLOAD_CLASS = 0x03
TAG_STACK_FRAME = 0x04
TAG_STACK_TRACE = 0x05
TAG_HEAP_DUMP = 0x0C
TAG_HEAP_DUMP_SEGMENT = 0x1C
TAG_HEAP_DUMP_END = 0x2C

SUB_ROOT_UNKNOWN = 0xFF
SUB_ROOT_JNI_GLOBAL = 0x01
SUB_ROOT_JNI_LOCAL = 0x02
SUB_ROOT_JAVA_FRAME = 0x03
SUB_ROOT_NATIVE_STACK = 0x04
SUB_ROOT_STICKY_CLASS = 0x05
SUB_ROOT_THREAD_BLOCK = 0x06
SUB_ROOT_MONITOR_USED = 0x07
SUB_ROOT_THREAD_OBJ = 0x08
SUB_CLASS_DUMP = 0x20
SUB_INSTANCE_DUMP = 0x21
SUB_OBJECT_ARRAY_DUMP = 0x22
SUB_PRIMITIVE_ARRAY_DUMP = 0x23

TYPE_OBJECT = 2
PRIM_TYPES = {
    4: ("boolean", 1),
    5: ("char", 2),
    6: ("float", 4),
    7: ("double", 8),
    8: ("byte", 1),
    9: ("short", 2),
    10: ("int", 4),
    11: ("long", 8),
}

PERM_PIN_THREAD_SERIAL = 0x50494E01
CYCLE_PIN_THREAD_SERIAL = 0x50494E02

HEX_ID_RE = re.compile(r"^(?:0[xX])?[0-9a-fA-F]+$")


def type_byte_size(btype: int, id_size: int) -> int:
    if btype == TYPE_OBJECT:
        return id_size
    if btype in PRIM_TYPES:
        return PRIM_TYPES[btype][1]
    raise ValueError(f"unknown HPROF basic type code: {btype}")


def non_negative_int(value: str) -> int:
    try:
        v = int(value, 10)
    except ValueError as ex:
        raise argparse.ArgumentTypeError(f"invalid integer: {value!r}") from ex
    if v < 0:
        raise argparse.ArgumentTypeError(f"must be >= 0, got {v}")
    return v


def parse_hex_object_id(value: str) -> int:
    s = value.strip()
    if not HEX_ID_RE.match(s):
        raise ValueError(
            f"invalid object ID {value!r}: expected hexadecimal address (e.g. 0x104000100)"
        )
    return int(s, 16)


class HprofSnapshot:
    def __init__(self, path: str, strict: bool = False):
        self.path = path
        self.strict = strict
        self.errors = []
        self.id_size = 0
        self.epoch_ms = 0
        self.has_unsegmented = False
        self.unsegmented_count = 0
        self.has_segments = False
        self.has_heap_dump_end = False

        self.utf8 = {}  # id -> str
        self.stack_traces = set()  # stack_trace_serial
        self.load_classes = {}  # class_id -> (serial, name_utf8_id)
        self._load_class_serials = set()
        self.class_dumps = {}  # class_id -> dict(super_id, inst_size, own_fields, static_refs)
        self.class_names = {}  # class_id -> display name

        # Objects: id -> dict(kind, class_id, shallow, edges=[(label, target_id)], ...)
        self.objects = {}
        self.roots = []  # list of dict(kind, obj_id, thread_serial, frame)
        self.thread_objs = {}  # thread_serial -> thread_obj_id

        self._raw_instances = []
        self._raw_obj_arrays = []
        self._raw_prim_arrays = []

        self._parse_file()

    def _err(self, msg: str):
        self.errors.append(msg)

    def _read_id(self, buf: memoryview, off: int):
        if self.id_size == 8:
            return struct.unpack_from(">Q", buf, off)[0], off + 8
        return struct.unpack_from(">I", buf, off)[0], off + 4

    def _check_stack_serial(self, serial: int, ctx: str):
        if self.strict and serial != 0 and serial not in self.stack_traces:
            self._err(f"{ctx} references unknown stackTraceSerial {serial}")

    def _parse_file(self):
        with open(self.path, "rb") as f:
            raw = f.read()
        mv = memoryview(raw)
        n = len(mv)
        if n < len(HPROF_MAGIC) + 12:
            self._err(f"file too short ({n} bytes)")
            return
        if bytes(mv[: len(HPROF_MAGIC)]) != HPROF_MAGIC:
            self._err(f"invalid HPROF magic: {bytes(mv[:19])!r}")
            return
        off = len(HPROF_MAGIC)
        self.id_size, self.epoch_ms = struct.unpack_from(">IQ", mv, off)
        off += 12
        if self.id_size not in (4, 8):
            self._err(f"unsupported idSize={self.id_size} (expected 4 or 8)")
            return

        rec_idx = 0
        while off < n:
            if off + 9 > n:
                self._err(f"truncated record #{rec_idx} header at offset {off}")
                break
            tag, _micros, body_len = struct.unpack_from(">BII", mv, off)
            off += 9
            if off + body_len > n:
                self._err(
                    f"truncated record #{rec_idx} tag=0x{tag:02x} body_len={body_len} at offset {off} (file={n})"
                )
                break
            body = mv[off : off + body_len]
            off += body_len
            rec_idx += 1

            if tag == TAG_UTF8:
                if body_len < self.id_size:
                    self._err(f"UTF8 record too short ({body_len})")
                    continue
                sid, pos = self._read_id(body, 0)
                if self.strict and sid in self.utf8:
                    self._err(f"duplicate UTF8 id 0x{sid:x}")
                raw_bytes = bytes(body[pos:])
                if self.strict:
                    try:
                        self.utf8[sid] = raw_bytes.decode("utf-8", errors="strict")
                    except UnicodeDecodeError as ex:
                        self._err(f"invalid UTF-8 bytes in UTF8 id 0x{sid:x}: {ex}")
                        self.utf8[sid] = raw_bytes.decode("utf-8", errors="replace")
                else:
                    self.utf8[sid] = raw_bytes.decode("utf-8", errors="replace")
            elif tag == TAG_LOAD_CLASS:
                expected = 8 + 2 * self.id_size
                if body_len != expected:
                    self._err(f"LOAD_CLASS len={body_len}, expected {expected}")
                    continue
                serial = struct.unpack_from(">I", body, 0)[0]
                cid, pos = self._read_id(body, 4)
                st_serial = struct.unpack_from(">I", body, pos)[0]
                pos += 4
                name_id, _ = self._read_id(body, pos)
                self._check_stack_serial(st_serial, f"LOAD_CLASS 0x{cid:x}")
                if self.strict:
                    if cid in self.load_classes:
                        self._err(f"duplicate LOAD_CLASS classId 0x{cid:x}")
                    if serial in self._load_class_serials:
                        self._err(f"duplicate LOAD_CLASS serial {serial}")
                self._load_class_serials.add(serial)
                self.load_classes[cid] = (serial, name_id)
            elif tag == TAG_STACK_TRACE:
                if body_len < 12:
                    self._err(f"STACK_TRACE too short ({body_len})")
                    continue
                st_serial, _tser, nframes = struct.unpack_from(">III", body, 0)
                expected = 12 + nframes * self.id_size
                if body_len != expected:
                    self._err(
                        f"STACK_TRACE {st_serial} len={body_len}, expected {expected}"
                    )
                    continue
                self.stack_traces.add(st_serial)
            elif tag == TAG_HEAP_DUMP:
                self.has_unsegmented = True
                self.unsegmented_count += 1
                self._parse_heap_segment(body)
            elif tag == TAG_HEAP_DUMP_SEGMENT:
                self.has_segments = True
                self._parse_heap_segment(body)
            elif tag == TAG_HEAP_DUMP_END:
                self.has_heap_dump_end = True
                if body_len != 0:
                    self._err(f"HEAP_DUMP_END non-empty body_len={body_len}")
            else:
                pass

        if self.has_segments and not self.has_heap_dump_end:
            self._err("segmented HPROF missing terminating HEAP_DUMP_END (0x2C)")
        if self.strict:
            if self.has_segments and self.has_unsegmented:
                self._err("HPROF mixes unsegmented HEAP_DUMP (0x0C) and segmented (0x1C)")
            if self.unsegmented_count > 1:
                self._err(f"multiple unsegmented HEAP_DUMP records ({self.unsegmented_count})")
            if self.has_heap_dump_end and not self.has_segments:
                self._err("orphan HEAP_DUMP_END (0x2C) with no HEAP_DUMP_SEGMENT")

        self._finalize_graph()

    def _add_root(self, kind: str, oid: int, thread_serial: int, frame: int):
        if oid == 0:
            return
        self.roots.append(
            {
                "kind": kind,
                "obj_id": oid,
                "thread_serial": thread_serial,
                "frame": frame,
            }
        )

    def _parse_heap_segment(self, body: memoryview):
        pos = 0
        end = len(body)
        id_sz = self.id_size
        while pos < end:
            sub = body[pos]
            pos += 1
            if sub == SUB_ROOT_UNKNOWN:
                if pos + id_sz > end:
                    self._err("truncated ROOT_UNKNOWN")
                    return
                oid, pos = self._read_id(body, pos)
                self._add_root("UNKNOWN", oid, 0, -1)
            elif sub == SUB_ROOT_JNI_GLOBAL:
                if pos + 2 * id_sz > end:
                    self._err("truncated ROOT_JNI_GLOBAL")
                    return
                oid, pos = self._read_id(body, pos)
                _ref_id, pos = self._read_id(body, pos)
                self._add_root("JNI_GLOBAL", oid, 0, -1)
            elif sub == SUB_ROOT_JNI_LOCAL:
                if pos + id_sz + 8 > end:
                    self._err("truncated ROOT_JNI_LOCAL")
                    return
                oid, pos = self._read_id(body, pos)
                tser, frame = struct.unpack_from(">II", body, pos)
                pos += 8
                kind = "JNI_LOCAL"
                if tser == PERM_PIN_THREAD_SERIAL:
                    kind = "HELIX_PERMANENT_PIN"
                elif tser == CYCLE_PIN_THREAD_SERIAL:
                    kind = "HELIX_CYCLE_PIN"
                self._add_root(kind, oid, tser, frame)
            elif sub == SUB_ROOT_JAVA_FRAME:
                if pos + id_sz + 8 > end:
                    self._err("truncated ROOT_JAVA_FRAME")
                    return
                oid, pos = self._read_id(body, pos)
                tser, frame = struct.unpack_from(">Ii", body, pos)
                pos += 8
                self._add_root("JAVA_FRAME", oid, tser, frame)
            elif sub == SUB_ROOT_NATIVE_STACK:
                if pos + id_sz + 4 > end:
                    self._err("truncated ROOT_NATIVE_STACK")
                    return
                oid, pos = self._read_id(body, pos)
                tser = struct.unpack_from(">I", body, pos)[0]
                pos += 4
                self._add_root("NATIVE_STACK", oid, tser, -1)
            elif sub in (SUB_ROOT_STICKY_CLASS, SUB_ROOT_MONITOR_USED):
                if pos + id_sz > end:
                    self._err(f"truncated root sub-record 0x{sub:02x}")
                    return
                oid, pos = self._read_id(body, pos)
                self._add_root(
                    "STICKY_CLASS" if sub == SUB_ROOT_STICKY_CLASS else "MONITOR_USED",
                    oid,
                    0,
                    -1,
                )
            elif sub == SUB_ROOT_THREAD_BLOCK:
                if pos + id_sz + 4 > end:
                    self._err("truncated ROOT_THREAD_BLOCK")
                    return
                oid, pos = self._read_id(body, pos)
                tser = struct.unpack_from(">I", body, pos)[0]
                pos += 4
                self._add_root("THREAD_BLOCK", oid, tser, -1)
            elif sub == SUB_ROOT_THREAD_OBJ:
                if pos + id_sz + 8 > end:
                    self._err("truncated ROOT_THREAD_OBJ")
                    return
                oid, pos = self._read_id(body, pos)
                tser, st_serial = struct.unpack_from(">II", body, pos)
                pos += 8
                self._check_stack_serial(st_serial, f"ROOT_THREAD_OBJ 0x{oid:x}")
                self.thread_objs[tser] = oid
                self._add_root("THREAD_OBJ", oid, tser, -1)
            elif sub == SUB_CLASS_DUMP:
                min_hdr = 7 * id_sz + 14
                if pos + min_hdr > end:
                    self._err("truncated CLASS_DUMP header")
                    return
                cid, pos = self._read_id(body, pos)
                st_serial = struct.unpack_from(">I", body, pos)[0]
                pos += 4
                self._check_stack_serial(st_serial, f"CLASS_DUMP 0x{cid:x}")
                sup_id, pos = self._read_id(body, pos)
                pos += 5 * id_sz  # classLoader, signers, protDomain, res1, res2
                inst_size = struct.unpack_from(">I", body, pos)[0]
                pos += 4
                cp_cnt = struct.unpack_from(">H", body, pos)[0]
                pos += 2
                for _ in range(cp_cnt):
                    if pos + 3 > end:
                        self._err("truncated CLASS_DUMP constant pool")
                        return
                    _cp_idx, btype = struct.unpack_from(">HB", body, pos)
                    pos += 3
                    try:
                        vsz = type_byte_size(btype, id_sz)
                    except ValueError as ex:
                        self._err(str(ex))
                        return
                    if pos + vsz > end:
                        self._err("truncated CLASS_DUMP constant pool value")
                        return
                    pos += vsz
                if pos + 2 > end:
                    self._err("truncated CLASS_DUMP static count")
                    return
                st_cnt = struct.unpack_from(">H", body, pos)[0]
                pos += 2
                static_refs = []
                for _ in range(st_cnt):
                    if pos + id_sz + 1 > end:
                        self._err("truncated CLASS_DUMP static field")
                        return
                    fname_id, pos = self._read_id(body, pos)
                    btype = body[pos]
                    pos += 1
                    try:
                        vsz = type_byte_size(btype, id_sz)
                    except ValueError as ex:
                        self._err(str(ex))
                        return
                    if pos + vsz > end:
                        self._err("truncated CLASS_DUMP static field value")
                        return
                    if btype == TYPE_OBJECT:
                        target_id, pos = self._read_id(body, pos)
                        if target_id != 0:
                            static_refs.append((fname_id, target_id))
                    else:
                        pos += vsz
                if pos + 2 > end:
                    self._err("truncated CLASS_DUMP instance field count")
                    return
                if_cnt = struct.unpack_from(">H", body, pos)[0]
                pos += 2
                own_fields = []
                for _ in range(if_cnt):
                    if pos + id_sz + 1 > end:
                        self._err("truncated CLASS_DUMP instance field")
                        return
                    fname_id, pos = self._read_id(body, pos)
                    btype = body[pos]
                    pos += 1
                    own_fields.append((fname_id, btype))
                if self.strict and cid in self.class_dumps:
                    self._err(f"duplicate CLASS_DUMP for classId 0x{cid:x}")
                self.class_dumps[cid] = {
                    "super_id": sup_id,
                    "inst_size": inst_size,
                    "own_fields": own_fields,
                    "static_refs": static_refs,
                }
            elif sub == SUB_INSTANCE_DUMP:
                hdr_sz = 2 * id_sz + 8
                if pos + hdr_sz > end:
                    self._err("truncated INSTANCE_DUMP header")
                    return
                oid, pos = self._read_id(body, pos)
                st_serial = struct.unpack_from(">I", body, pos)[0]
                pos += 4
                self._check_stack_serial(st_serial, f"INSTANCE_DUMP 0x{oid:x}")
                cid, pos = self._read_id(body, pos)
                nbytes = struct.unpack_from(">I", body, pos)[0]
                pos += 4
                if pos + nbytes > end:
                    self._err(
                        f"truncated INSTANCE_DUMP payload (oid=0x{oid:x}, nbytes={nbytes})"
                    )
                    return
                payload = bytes(body[pos : pos + nbytes])
                pos += nbytes
                self._raw_instances.append((oid, cid, payload))
            elif sub == SUB_OBJECT_ARRAY_DUMP:
                hdr_sz = 2 * id_sz + 8
                if pos + hdr_sz > end:
                    self._err("truncated OBJECT_ARRAY_DUMP header")
                    return
                oid, pos = self._read_id(body, pos)
                st_serial, length = struct.unpack_from(">II", body, pos)
                pos += 8
                self._check_stack_serial(
                    st_serial, f"OBJECT_ARRAY_DUMP 0x{oid:x}"
                )
                cid, pos = self._read_id(body, pos)
                pbytes = length * id_sz
                if pos + pbytes > end:
                    self._err(
                        f"truncated OBJECT_ARRAY_DUMP payload (oid=0x{oid:x}, len={length})"
                    )
                    return
                elem_fmt = ">Q" if id_sz == 8 else ">I"
                edges = [
                    (f"[{idx}]", t)
                    for idx, (t,) in enumerate(
                        struct.iter_unpack(elem_fmt, body[pos : pos + pbytes])
                    )
                    if t != 0
                ]
                pos += pbytes
                self._raw_obj_arrays.append((oid, cid, length, edges))
            elif sub == SUB_PRIMITIVE_ARRAY_DUMP:
                hdr_sz = id_sz + 9
                if pos + hdr_sz > end:
                    self._err("truncated PRIMITIVE_ARRAY_DUMP header")
                    return
                oid, pos = self._read_id(body, pos)
                st_serial, length, etype = struct.unpack_from(">IIB", body, pos)
                pos += 9
                self._check_stack_serial(
                    st_serial, f"PRIMITIVE_ARRAY_DUMP 0x{oid:x}"
                )
                if etype not in PRIM_TYPES:
                    self._err(
                        f"invalid primitive array element type {etype} (oid=0x{oid:x})"
                    )
                    return
                ename, esz = PRIM_TYPES[etype]
                pbytes = length * esz
                if pos + pbytes > end:
                    self._err(
                        f"truncated PRIMITIVE_ARRAY_DUMP payload (oid=0x{oid:x}, len={length}, esz={esz})"
                    )
                    return
                all_zero = True
                if pbytes > 0:
                    # C-speed zero check via bytes.count(0) in 1 MiB chunks.
                    chunk_sz = 1 << 20
                    for cpos in range(0, pbytes, chunk_sz):
                        cslice = bytes(
                            body[pos + cpos : pos + min(cpos + chunk_sz, pbytes)]
                        )
                        if cslice.count(0) != len(cslice):
                            all_zero = False
                            break
                pos += pbytes
                self._raw_prim_arrays.append((oid, ename, length, pbytes, all_zero))
            else:
                self._err(
                    f"unknown heap sub-record tag 0x{sub:02x} at seg offset {pos - 1}"
                )
                return

    def _full_field_layout(self, cid: int):
        fields = []
        seen = set()
        cur = cid
        while cur != 0:
            if cur in seen:
                self._err(f"class hierarchy cycle at 0x{cur:x}")
                break
            seen.add(cur)
            cd = self.class_dumps.get(cur)
            if cd is None:
                self._err(f"missing CLASS_DUMP for class/super 0x{cur:x}")
                break
            for fname_id, btype in cd["own_fields"]:
                fname = self.utf8.get(fname_id)
                if fname is None:
                    self._err(
                        f"dangling field UTF8 id 0x{fname_id:x} on class 0x{cur:x}"
                    )
                    fname = f"utf8_0x{fname_id:x}"
                fields.append((fname, btype))
            cur = cd["super_id"]
        return fields

    def _register_object(self, oid: int, obj_info: dict):
        if self.strict and oid in self.objects:
            prev_kind = self.objects[oid]["kind"]
            self._err(
                f"duplicate object id 0x{oid:x} (existing={prev_kind}, new={obj_info['kind']})"
            )
        self.objects[oid] = obj_info

    def _finalize_graph(self):
        for cid, (_serial, name_id) in self.load_classes.items():
            if name_id not in self.utf8:
                self._err(
                    f"LOAD_CLASS 0x{cid:x} references missing UTF8 id 0x{name_id:x}"
                )
                self.class_names[cid] = f"class@0x{cid:x}"
            else:
                self.class_names[cid] = self.utf8[name_id].replace("/", ".")

        for cid, cd in self.class_dumps.items():
            if self.strict and cid not in self.load_classes:
                self._err(f"CLASS_DUMP 0x{cid:x} has no matching LOAD_CLASS record")
            if cid not in self.class_names:
                self.class_names[cid] = f"class@0x{cid:x}"
            if cd["super_id"] != 0 and cd["super_id"] not in self.class_dumps:
                self._err(
                    f"CLASS_DUMP 0x{cid:x} references missing superClass 0x{cd['super_id']:x}"
                )
            static_edges = []
            for fname_id, target_id in cd["static_refs"]:
                fname = self.utf8.get(fname_id)
                if fname is None:
                    if self.strict:
                        self._err(
                            f"dangling static-field UTF8 id 0x{fname_id:x} on class 0x{cid:x}"
                        )
                    fname = f"utf8_0x{fname_id:x}"
                static_edges.append((f"static:{fname}", target_id))
            self._register_object(
                cid,
                {
                    "kind": "CLASS",
                    "class_id": cid,
                    "class_name": "java.lang.Class",
                    "shallow": 0,
                    "edges": static_edges,
                },
            )

        layout_cache = {}
        id_sz = self.id_size
        # Matches Scala Native ArrayHeader + 8B alignment (16B on 64-bit, 12B on 32-bit).
        array_hdr_sz = 16 if id_sz == 8 else 12

        for oid, cid, payload in self._raw_instances:
            if cid not in self.class_dumps:
                self._err(
                    f"INSTANCE_DUMP 0x{oid:x} references missing CLASS_DUMP 0x{cid:x}"
                )
                continue
            if cid not in layout_cache:
                layout_cache[cid] = self._full_field_layout(cid)
            layout = layout_cache[cid]
            try:
                expected_bytes = sum(type_byte_size(bt, id_sz) for _, bt in layout)
            except ValueError as ex:
                self._err(str(ex))
                continue
            if len(payload) != expected_bytes:
                self._err(
                    f"INSTANCE_DUMP 0x{oid:x} (class {self.class_names.get(cid, hex(cid))}) "
                    f"numBytes={len(payload)} != declared hierarchy bytes={expected_bytes}"
                )
                continue
            edges = []
            pos = 0
            mv = memoryview(payload)
            for fname, btype in layout:
                if btype == TYPE_OBJECT:
                    target, pos = self._read_id(mv, pos)
                    if target != 0:
                        edges.append((fname, target))
                else:
                    pos += type_byte_size(btype, id_sz)
            self._register_object(
                oid,
                {
                    "kind": "INSTANCE",
                    "class_id": cid,
                    "class_name": self.class_names.get(cid, f"class@0x{cid:x}"),
                    "shallow": self.class_dumps[cid]["inst_size"],
                    "edges": edges,
                },
            )

        for oid, cid, length, edges in self._raw_obj_arrays:
            if cid not in self.class_dumps:
                self._err(
                    f"OBJECT_ARRAY_DUMP 0x{oid:x} references missing CLASS_DUMP 0x{cid:x}"
                )
                continue
            shallow = ((array_hdr_sz + length * id_sz) + 7) & ~7
            self._register_object(
                oid,
                {
                    "kind": "OBJ_ARRAY",
                    "class_id": cid,
                    "class_name": self.class_names.get(cid, f"Object[]@0x{cid:x}"),
                    "length": length,
                    "shallow": shallow,
                    "edges": edges,
                },
            )

        for oid, ename, length, pbytes, all_zero in self._raw_prim_arrays:
            shallow = ((array_hdr_sz + pbytes) + 7) & ~7
            self._register_object(
                oid,
                {
                    "kind": "PRIM_ARRAY",
                    "class_id": 0,
                    "class_name": f"{ename}[]",
                    "length": length,
                    "elem_type": ename,
                    "payload_bytes": pbytes,
                    "all_zero": all_zero,
                    "shallow": shallow,
                    "edges": [],
                },
            )

        if self.strict:
            for oid, info in self.objects.items():
                for label, target in info["edges"]:
                    if target not in self.objects:
                        self._err(
                            f"dangling edge 0x{oid:x} ({info['class_name']}).{label} -> 0x{target:x}"
                        )
            for r in self.roots:
                if r["obj_id"] not in self.objects:
                    self._err(f"dangling GC root {r['kind']} -> 0x{r['obj_id']:x}")

        self._raw_instances.clear()
        self._raw_obj_arrays.clear()
        self._raw_prim_arrays.clear()

    def _root_targets(self, include_pin_roots: bool = True):
        root_targets = []
        seen_r = set()
        for r in self.roots:
            if not include_pin_roots and r["kind"] in (
                "HELIX_PERMANENT_PIN",
                "HELIX_CYCLE_PIN",
            ):
                continue
            oid = r["obj_id"]
            if oid in self.objects and oid not in seen_r:
                seen_r.add(oid)
                root_targets.append(oid)
        return root_targets

    def compute_dominators(self, include_pin_roots: bool = True):
        """Cooper-Harvey-Kennedy iterative dominator tree & retained sizes."""
        SUPER_ROOT = 0
        root_targets = self._root_targets(include_pin_roots=include_pin_roots)

        order = []
        visited = {SUPER_ROOT}
        preds = defaultdict(list)

        def child_ids(node):
            if node == SUPER_ROOT:
                return root_targets
            return [t for _, t in self.objects[node]["edges"] if t in self.objects]

        stack = [(SUPER_ROOT, iter(child_ids(SUPER_ROOT)))]
        while stack:
            u, it = stack[-1]
            try:
                v = next(it)
                preds[v].append(u)
                if v not in visited:
                    visited.add(v)
                    stack.append((v, iter(child_ids(v))))
            except StopIteration:
                stack.pop()
                order.append(u)

        rpo = list(reversed(order))
        rpo_num = {node: idx for idx, node in enumerate(rpo)}
        n_nodes = len(rpo)
        idom = [-1] * n_nodes
        idom[0] = 0

        pred_idx = [[] for _ in range(n_nodes)]
        for node, idx in rpo_num.items():
            if idx == 0:
                continue
            pred_idx[idx] = [rpo_num[p] for p in preds[node] if p in rpo_num]

        def intersect(b1: int, b2: int) -> int:
            f1, f2 = b1, b2
            while f1 != f2:
                while f1 > f2:
                    f1 = idom[f1]
                while f2 > f1:
                    f2 = idom[f2]
            return f1

        changed = True
        while changed:
            changed = False
            for b in range(1, n_nodes):
                new_idom = -1
                for p in pred_idx[b]:
                    if idom[p] != -1:
                        if new_idom == -1:
                            new_idom = p
                        else:
                            new_idom = intersect(p, new_idom)
                if new_idom != -1 and idom[b] != new_idom:
                    idom[b] = new_idom
                    changed = True

        retained_bytes = [0] * n_nodes
        retained_objs = [0] * n_nodes
        for idx in range(n_nodes - 1, 0, -1):
            node = rpo[idx]
            retained_bytes[idx] += self.objects[node]["shallow"]
            retained_objs[idx] += 1
            parent = idom[idx]
            if parent > 0:
                retained_bytes[parent] += retained_bytes[idx]
                retained_objs[parent] += retained_objs[idx]

        ret_map = {}
        for idx in range(1, n_nodes):
            node = rpo[idx]
            ret_map[node] = (retained_bytes[idx], retained_objs[idx], rpo[idom[idx]])
        return ret_map

    def compute_group_retained_bytes(
        self, group_ids: set, reachable_nodes: set, include_pin_roots: bool = True
    ) -> int:
        """Exact retained size of an object set S: sum of shallow bytes of all
        reachable objects whose every path from GC roots passes through S
        (never double-counts dominated members of S)."""
        blocked = {o for o in group_ids if o in reachable_nodes}
        if not blocked:
            return 0
        root_targets = self._root_targets(include_pin_roots=include_pin_roots)
        surviving = set()
        q = deque()
        for r in root_targets:
            if r not in blocked and r not in surviving:
                surviving.add(r)
                q.append(r)
        while q:
            u = q.popleft()
            for _, v in self.objects[u]["edges"]:
                if v in reachable_nodes and v not in blocked and v not in surviving:
                    surviving.add(v)
                    q.append(v)
        retained = reachable_nodes - surviving
        return sum(self.objects[o]["shallow"] for o in retained)

    def shortest_path_to_root(self, target_id: int, include_pin_roots: bool = True):
        if target_id not in self.objects:
            return None
        q = deque()
        parent = {}  # node -> (prev_node_or_None, edge_label)
        for r in self.roots:
            if not include_pin_roots and r["kind"] in (
                "HELIX_PERMANENT_PIN",
                "HELIX_CYCLE_PIN",
            ):
                continue
            oid = r["obj_id"]
            if oid in self.objects and oid not in parent:
                if r["kind"] in ("HELIX_PERMANENT_PIN", "HELIX_CYCLE_PIN"):
                    lbl = f"ROOT:{r['kind']}(region={r['frame']})"
                elif r["kind"] == "JAVA_FRAME":
                    lbl = f"ROOT:JAVA_FRAME(thread={r['thread_serial']})"
                else:
                    lbl = f"ROOT:{r['kind']}"
                parent[oid] = (None, lbl)
                q.append(oid)
                if oid == target_id:
                    return [(oid, lbl)]

        while q:
            u = q.popleft()
            for edge_lbl, v in self.objects[u]["edges"]:
                if v in self.objects and v not in parent:
                    parent[v] = (u, edge_lbl)
                    if v == target_id:
                        path = []
                        cur = v
                        while cur is not None:
                            prev, lbl = parent[cur]
                            path.append((cur, lbl))
                            cur = prev
                        path.reverse()
                        return path
                    q.append(v)
        return None


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Validate and inspect Scala Native Helix GC HPROF 1.0.2 heap snapshots."
    )
    ap.add_argument("hprof", help="Path to .hprof snapshot file")
    ap.add_argument(
        "--validate",
        action="store_true",
        help="Run strict HPROF 1.0.2 wire & referential-integrity validation",
    )
    ap.add_argument(
        "--top",
        type=non_negative_int,
        default=15,
        help="Show top N classes by shallow bytes (default: 15, must be >= 0)",
    )
    ap.add_argument(
        "--dominators",
        action="store_true",
        help="Compute exact Cooper-Harvey-Kennedy dominator tree retained sizes",
    )
    ap.add_argument(
        "--pins",
        action="store_true",
        help="Report Helix pin forensics (PERMANENT_PIN / CYCLE_PIN regions)",
    )
    ap.add_argument(
        "--no-pin-roots",
        action="store_true",
        help="Exclude synthetic Helix PIN_ROOTS when computing dominators & paths",
    )
    ap.add_argument(
        "--path-to-root",
        dest="path_to_root",
        default=None,
        help="Find shortest path from a GC root to object ID (hex, e.g. 0x104000100)",
    )
    ap.add_argument(
        "--json",
        action="store_true",
        help="Emit machine-readable JSON summary",
    )
    args = ap.parse_args()

    if not os.path.isfile(args.hprof):
        print(f"ERROR: HPROF file not found: {args.hprof}", file=sys.stderr)
        return 2

    target_id = None
    if args.path_to_root is not None:
        try:
            target_id = parse_hex_object_id(args.path_to_root)
        except ValueError as ex:
            print(f"ERROR: {ex}", file=sys.stderr)
            return 2

    include_pins = not args.no_pin_roots
    snap = HprofSnapshot(args.hprof, strict=args.validate)

    real_objs = [
        (oid, info) for oid, info in snap.objects.items() if info["kind"] != "CLASS"
    ]
    total_shallow = sum(info["shallow"] for _, info in real_objs)

    dom_map = None
    reachable_nodes = set()
    if args.dominators:
        dom_map = snap.compute_dominators(include_pin_roots=include_pins)
        reachable_nodes = set(dom_map.keys())

    cls_stats = defaultdict(lambda: [0, 0, 0])  # [count, shallow, max_retained]
    for oid, info in real_objs:
        cname = info["class_name"]
        st = cls_stats[cname]
        st[0] += 1
        st[1] += info["shallow"]
        if dom_map is not None and oid in dom_map:
            ret_b = dom_map[oid][0]
            if ret_b > st[2]:
                st[2] = ret_b

    sorted_cls = sorted(
        cls_stats.items(),
        key=lambda kv: (kv[1][1], kv[1][0], kv[0]),
        reverse=True,
    )

    pin_groups = defaultdict(list)
    for r in snap.roots:
        if r["kind"] in ("HELIX_PERMANENT_PIN", "HELIX_CYCLE_PIN"):
            pin_groups[(r["kind"], r["frame"])].append(r["obj_id"])

    pin_entries = []
    for (kind, rid), oids in sorted(pin_groups.items()):
        uniq = sorted(set(oids))
        sh = sum(snap.objects[o]["shallow"] for o in uniq if o in snap.objects)
        ret_b = (
            snap.compute_group_retained_bytes(
                set(uniq), reachable_nodes, include_pin_roots=include_pins
            )
            if dom_map is not None
            else None
        )
        sample_cls = (
            snap.objects[uniq[0]]["class_name"]
            if uniq and uniq[0] in snap.objects
            else "?"
        )
        pin_entries.append(
            {
                "kind": kind,
                "regionId": rid,
                "pinnedObjects": len(uniq),
                "shallowBytes": sh,
                "retainedBytes": ret_b,
                "sampleClass": sample_cls,
            }
        )

    root_path_out = None
    if target_id is not None:
        p = snap.shortest_path_to_root(target_id, include_pin_roots=include_pins)
        if p is not None:
            root_path_out = [
                {
                    "id": hex(oid),
                    "edge": lbl,
                    "class": snap.objects[oid]["class_name"],
                    "shallow": snap.objects[oid]["shallow"],
                }
                for oid, lbl in p
            ]

    if args.json:
        out = {
            "file": args.hprof,
            "fileBytes": os.path.getsize(args.hprof),
            "idSize": snap.id_size,
            "epochMs": snap.epoch_ms,
            "segmented": snap.has_segments,
            "heapDumpEnd": snap.has_heap_dump_end,
            "valid": len(snap.errors) == 0,
            "errors": snap.errors,
            "classes": len(snap.class_dumps),
            "objects": len(real_objs),
            "roots": len(snap.roots),
            "totalShallowBytes": total_shallow,
            "classShallowExcluded": True,
            "topClasses": [
                {
                    "class": name,
                    "count": st[0],
                    "shallowBytes": st[1],
                    "maxRetainedBytes": st[2] if dom_map is not None else None,
                }
                for name, st in sorted_cls[: args.top]
            ],
            "pinRegions": [
                {
                    "kind": e["kind"],
                    "regionId": e["regionId"],
                    "pinnedObjects": e["pinnedObjects"],
                    "shallowBytes": e["shallowBytes"],
                    "retainedBytes": e["retainedBytes"],
                }
                for e in pin_entries
            ],
            "pathToRoot": root_path_out,
        }
        print(json.dumps(out, indent=2))
        return 1 if (args.validate and snap.errors) else 0

    print(
        f"=== Helix HPROF Inspector: {args.hprof} "
        f"({os.path.getsize(args.hprof):,} bytes, idSize={snap.id_size}B, "
        f"segmented={snap.has_segments}, endMarker={snap.has_heap_dump_end}) ==="
    )
    print(
        f"Summary: classes={len(snap.class_dumps)} objects={len(real_objs)} "
        f"roots={len(snap.roots)} totalShallow={total_shallow:,} B"
    )
    if args.validate:
        if snap.errors:
            print(f"VALIDATION FAILED ({len(snap.errors)} errors):", file=sys.stderr)
            for e in snap.errors[:25]:
                print(f"  - {e}", file=sys.stderr)
            return 1
        print("Validation: PASS (0 wire / referential / delta-field errors)")

    if args.top > 0:
        print(f"\nTop {min(args.top, len(sorted_cls))} Classes by Shallow Bytes:")
        for idx, (name, st) in enumerate(sorted_cls[: args.top], 1):
            extra = (
                f"  maxRetained={st[2]:>10,} B" if dom_map is not None else ""
            )
            print(f"  #{idx:2d}  {st[0]:>8,} objs  {st[1]:>12,} B{extra}  {name}")

    if dom_map is not None:
        top_dom = sorted(
            (
                (ret_b, ret_n, oid)
                for oid, (ret_b, ret_n, _idom) in dom_map.items()
                if snap.objects[oid]["kind"] != "CLASS"
            ),
            reverse=True,
        )[: min(args.top, 10)]
        print(f"\nTop {len(top_dom)} Dominators by Retained Bytes:")
        for idx, (ret_b, ret_n, oid) in enumerate(top_dom, 1):
            info = snap.objects[oid]
            print(
                f"  #{idx:2d}  0x{oid:x}  retained={ret_b:>12,} B ({ret_n:,} objs) "
                f"shallow={info['shallow']:>10,} B  {info['class_name']}"
            )

    if args.pins:
        print(f"\nHelix Pin Forensics ({len(pin_entries)} pinned region entries):")
        if not pin_entries:
            print("  (none)")
        for e in pin_entries:
            ret_str = (
                f"  retained={e['retainedBytes']:,} B"
                if e["retainedBytes"] is not None
                else ""
            )
            print(
                f"  {e['kind']:<20s} region={e['regionId']:<5d} objs={e['pinnedObjects']:<4d} "
                f"shallow={e['shallowBytes']:>10,} B{ret_str}  sample={e['sampleClass']}"
            )

    if target_id is not None:
        print(f"\nShortest Path to GC Root for {hex(target_id)}:")
        if root_path_out is None:
            print("  (unreachable or object ID not present in snapshot)")
        else:
            for step in root_path_out:
                print(
                    f"  -> {step['edge']:<34s} {step['id']} ({step['class']}, {step['shallow']} B)"
                )

    return 1 if (args.validate and snap.errors) else 0


if __name__ == "__main__":
    sys.exit(main())
