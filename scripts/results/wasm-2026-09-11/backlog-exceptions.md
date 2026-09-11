# Exception output-size investigation

The paired Emscripten 4.0.14 inputs were captured with
`BALD_WASM_CAPTURE=/tmp/bald-backlog-capture BALD_WASM_PHASE_TRACE=1` while
running `test-wasm-emscripten.py --instructions ... --case exceptions`.
`wasm-emscripten-measure.py` preserves the expanded invocation, direct objects,
and both raw linker outputs; SDK archive search paths remain references to the
installed SDK. Relink with `--no-demangle` before comparing function-name sets.
Use `scripts/wasm-section-diff.py LLD.wasm BALD.wasm` for the breakdown.

With normal demangled names, section payload differences (bald minus LLD) are:

| Section | Extra bytes |
| --- | ---: |
| function names | 133,485 |
| code | 36,143 |
| data | 1,964 |
| function declarations | 498 |
| types | 77 |

Total raw outputs are 902,763 and 730,597 bytes. Function-name counts are
3,197 and 2,699. Comparing demangled names alone exaggerates differences:
the demanglers spell some names differently. The raw-name comparison is in
[backlog-exception-sections.json](backlog-exception-sections.json).

Most additional functions belong to the Itanium demangler's `Node::dump`,
`DumpVisitor`, and their dependencies. In the SDK's
`system/lib/libcxxabi/src/demangle/DemangleConfig.h`, `DEMANGLE_DUMP_METHOD`
marks debug dump methods `__attribute__((used))` when `NDEBUG` is absent.
Extract `cxa_demangle.o` from
`cache/sysroot/lib/wasm32-emscripten/libc++abi-debug-legacyexcept.a` with
`llvm-ar p`, then inspect it with `llvm-readobj --symbols`:
`_ZNK12_GLOBAL__N_116itanium_demangle4Node4dumpEv` has flags 0xA2:
LOCAL, EXPORTED, and NO_STRIP.

The matched LLVM source revision is
`1cc84bcc08f723a6ba9d845c3fed1777547f45f9`. Its
`lld/wasm/MarkLive.cpp` roots NO_STRIP/EXPORTED entries by iterating
`symtab->symbols()`, the global symbol table. Bald also honors local NO_STRIP
symbols. This explains the extra retention; it is a policy difference, not an
indexing defect. Preserve the explicit retain marker in this performance batch.
Any compatibility change should start with a minimized local `used` symbol test
and explicitly decide whether to emulate LLD's global-only rooting.

Phase traces corroborate where the extra instruction work can arise. In one
unmeasured diagnostic run, C++/exceptions spent 11.03/14.10 ms in archive
resolution, 5.58/11.30 ms in names, and 0.84/1.44 ms in emission. These are phase
observations, not paired timing medians or a claim that all excess instructions
have been assigned to one function. The output attribution identifies a focused
follow-up without deleting deliberately retained code to improve a benchmark.

Follow-up resolved: retain local NO_STRIP as an explicit bald policy.
`test_local_no_strip_retention_policy` now covers the minimal LLD 18/22
difference, stripped output and partial-to-final linking. See
[followup.md](followup.md).
