# Application size pass: preserve partial-link data granularity

Follow-up: the [link-speed check](application-link-speed.md) found a 0.9–2.5%
combined-link slowdown. These size savings are **not** a speed-neutral optimization.
The subsequent [parser speed pass](application-parser-speed.md) preserves these
bytes and offsets the combined instruction cost, with mostly flat or faster
combined timings. Individual final-stage costs remain; see that report's limits.

Measured 2026-09-12, starting from `84aec186`. This pass changes the default for
`-r` only: do not merge data-segment names unless explicitly requested. This
matches pinned LLVM 22's `Driver.cpp` default (`!relocatable`). Final links still
merge by default. Explicit merge/no-merge flags retain last-option-wins behavior.

Prematurely merging `.data.*` or `.rodata.*` during a partial link ties dead data
to live data, so a later final link cannot collect it separately. A differential
regression checks default and explicit settings, both producers and consumers,
and execution. The deliberately merged control retains over 4 KB of dead data.

## Real application measurements

The unchanged application harness rebuilt/relinked zlib 1.3.2, Lua 5.5.1, and
nlohmann/json 3.12.0 with Emscripten 4.0.14 in wasm32/wasm64, plus zlib/Lua with
WASI SDK 33 in wasm32. Native `-O2` compilation was held fixed. Each build has
40 variants: reference, both bald entry points, and direct/partial routes.
All 50 runtime checks per build pass (Node, plus Wasmtime for WASI).

The [baseline](application-size-baseline.json) and [after](application-size-after.json)
records include module hashes, toolchain identities, raw bytes, deterministic
gzip-9 bytes, and Brotli-11 bytes. These measure the Wasm file alone, not an
entire JS bundle. Brotli used version 1.1.0, generic mode, lgwin 22.

Standalone bald partial-link savings, in bytes (positive means smaller):

| Application | Raw | Gzip | Brotli |
|---|---:|---:|---:|
| Emscripten zlib32 | 583 | 259 | 315 |
| Emscripten zlib64 | 598 | 282 | 205 |
| WASI zlib32 | 588 | 249 | 39 |
| Emscripten Lua32 | 1,847 | 221 | 406 |
| Emscripten Lua64 | 1,880 | 532 | 129 |
| WASI Lua32 | 1,787 | 307 | 65 |
| Emscripten JSON32 | 23,272 | 7,492 | 6,123 |
| Emscripten JSON64 | 27,500 | 8,342 | 6,574 |

JSON64 drops from 373,218 to 345,718 raw bytes (7.4%), and from 103,549 to
96,975 Brotli bytes (6.3%). Both bald entry points improve. All direct outputs,
including reference controls, are byte-identical before and after the change.
Output filenames can affect name metadata and compressed size, so before/after
comparisons use the same labels and paths; entry-point/reference comparisons
do not imply identical metadata names.

The remaining JSON partial/direct gap is not declared solved. Nor are small
compressed-size differences versus LLD eliminated. No debug stripping, relaxed
retention policy, or new opt-in linker option was introduced.

## Reproduction and checks

`scripts/report-wasm-sizes.py` takes a completed application acceptance manifest,
verifies every file's recorded size and SHA-256, and refuses incomplete runs,
duplicate rows, or missing references. It reads the modules without modifying
them. Its four unit tests cover deterministic results and the rejection paths.
The measurement-only tool requires the Python Brotli package.

The baseline artifacts are preserved under
`/tmp/bald-wasm-size.IxeoAI/baseline-applications`; corrected outputs are under
`/tmp/bald-wasm-size.IxeoAI/applications`. Their inputs were identical; compiled
object caches were reused for the corrected run.

```sh
python3 scripts/test-wasm-applications.py --sdk /tmp/bald-wasm-emsdk \
  --linker target/ci-test/bald-wasm --linker target/ci-test/bald \
  --directory /tmp/bald-wasm-size.IxeoAI/applications --mode native \
  --wasi-sdk /tmp/bald-lua-wasi-sdk33/root/opt/wasi-sdk \
  --wasmtime /tmp/wasmtime-v48.0.2-x86_64-linux/wasmtime
python3 scripts/report-wasm-sizes.py /tmp/bald-wasm-size.IxeoAI/applications/acceptance.json \
  --output size-report.json
python3 scripts/test-wasm-size-report.py
```

Verification: 164 integration tests per entry point, 45 segment/GC tests per
width and entry point, 23 Wasm library unit tests, four reporter tests, Clippy,
formatting, Python syntax, and diff checks. No LTO size claim is made here.
