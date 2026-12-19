# Performance Patch Backups

## `utf8-getbytes-fast-path.patch` (Issue `scala-native/scala-native#5806`)

- **Base commit**: `840763a09f450bf19b3538a086621c473e188b41` (`scala-native/scala-native:main`)
- **Files modified** (`4 files changed, 221 insertions(+)`):
  - `javalib/src/main/scala/niocharset/UTF_8.scala` (`+87`): two-pass exact-allocation `encodeToBytes`, explicit `var isAscii = true`, lone high/low surrogates emit `'?'` (`0x3f`, 1 byte) matching `CharsetEncoder.scala:21` and JVM defaults.
  - `javalib/src/main/scala/niocharset/StandardCharsets.scala` (`+7`): exposes `encodeUTF8`.
  - `javalib/src/main/scala/java/lang/String.scala` (`+3`): fast-path dispatch in `getBytes(encoding: Charset)` when `encoding eq StandardCharsets.UTF_8`.
  - `unit-tests/shared/src/test/scala/org/scalanative/testsuite/javalib/lang/StringTest.scala` (`+124`): `getBytesUTF8EdgeCases` covering empty, ASCII, 2/3/4-byte UTF-8, valid surrogate pairs, lone/reversed/consecutive malformed surrogates, slices, and mixed long strings.
- **Verification**:
  - `scalac 2.12.21` compile: exit `0`.
  - JVM `StandardCharsets.UTF_8` byte-for-byte parity: **19 / 19 passed**.
  - Line length check: `0 added lines > 80 chars`.
  - `git apply --check`: passed (`GIT_APPLY_CHECK_OK`).
  - Run `scripts/scalafmt --test` locally before pushing (sandbox lacked `nailgun` dependency for `scalafmt-cli 3.11.5`).

### Apply & Open PR

```bash
git fetch origin
git checkout -B perf/utf8-getbytes-fast-path 840763a09f450bf19b3538a086621c473e188b41
git apply perf-patches/utf8-getbytes-fast-path.patch
git add -A
git commit -m "perf(javalib): avoid CharsetEncoder overhead for String.getBytes(StandardCharsets.UTF_8)"
git push origin perf/utf8-getbytes-fast-path

gh pr create \
  --repo scala-native/scala-native \
  --base main \
  --head He-Pin:perf/utf8-getbytes-fast-path \
  --title "perf(javalib): avoid CharsetEncoder overhead for String.getBytes(StandardCharsets.UTF_8)" \
  --body "$(cat << 'EOF'
### Motivation

`String.getBytes(StandardCharsets.UTF_8)` currently routes through `Charset.encode(CharBuffer.wrap(value, offset, count).asReadOnlyBuffer())` and copies the resulting `ByteBuffer` into a fresh `Array[Byte]`. On non-ASCII inputs this incurs significant `CharsetEncoder` and buffer allocation overhead.

In `sjsonnet` benchmarks (`10x sha256`):
- 90 KB pure ASCII: `6.467 ms`
- ~94 KB non-ASCII: `13.911 ms`

### Modification

- Add a two-pass exact-allocation UTF-8 encoder `niocharset.UTF_8.encodeToBytes`, exposed via `niocharset.StandardCharsets.encodeUTF8`.
  - Pass 1 computes the exact UTF-8 byte length and tracks pure ASCII with an explicit `isAscii` flag.
  - Pass 2 encodes directly into `new Array[Byte](byteLen)` without allocating `CharBuffer`, `ByteBuffer`, or `CharsetEncoder`.
  - Lone high/low surrogates emit `'?'` (`0x3f`, 1 byte), matching `CharsetEncoder`'s default replacement in both Scala Native (`CharsetEncoder.scala:21`) and the JVM.
- Add a 3-line fast path in `String.getBytes(encoding: Charset)` when `encoding eq StandardCharsets.UTF_8` to minimize overlap with `#5772`.
- Add `getBytesUTF8EdgeCases` unit tests in `StringTest` covering empty strings, pure ASCII, 2/3/4-byte UTF-8, valid surrogate pairs, lone/reversed/consecutive malformed surrogates, non-zero offset slices, and mixed long strings.

### Result

In `sjsonnet` `hash.jsonnet` benchmarks with two-pass direct UTF-8 encoding:
- `14.541 ms -> 11.428 ms` (`-21.4%`)
- Latest full run: `14.086 ms -> 9.914 ms` (`-29.6%`)

### Tests

- Verified byte-for-byte parity against JVM `StandardCharsets.UTF_8` across 19 test cases compiled with `scalac 2.12.21`.
- Verified patch application with `git apply --check`.

### References

Fixes #5806
EOF
)"
```
