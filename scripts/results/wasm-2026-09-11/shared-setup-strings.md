# Shared LLVM discovery and merge-string reading

Baseline: `f77725a1`, package `target/dist/bald-wasm-interned-symbols`.
Updated package: `target/dist/bald-wasm-shared-setup-strings`.

## Reuse

Wasm and PE now use `bald_llvm_lto::discovery::find` for PATH traversal and
following clang launchers to their actual LLVM installation. Callers retain
their existing filename precedence and filesystem-probe policy. The result
identifies the clang launcher when it supplied the library; PE retains its
negative-path probes and launcher/library cache dependencies. Wasm's explicit
library/worker overrides and paired-backend precedence are unchanged. Mach-O's
xcrun discovery remains platform-specific. Session opening already uses the
shared LLVM interface; this change consolidates discovery, not code generation.

ELF's validated NUL-string range abstraction now lives in `bald-binary-read`
and is used by both ELF's fused scan/hash routine and Wasm's mergeable data/debug
string traversal. The shared implementation stays allocation-free and contains
no unsafe code. Public suffix access rejects invalid offsets; bytes need not be
UTF-8. ELF's hash algorithm and Wasm's reverse-lexical suffix pooling remain
unchanged. This shares boundary validation/traversal, not the entire merge engine.

## Validation

- 30 unit tests across binary reading, ELF merge scanning, LLVM, PE, and Wasm.
  ELF's existing hash/length comparison tests continue to pass.
- Four ELF merge integration tests, including cross-object strings and PIE pointers.
- Five PE LTO integration tests, including default-library discovery and warm
  relink-cache reuse.
- All 146 Wasm regression tests.
- All 33 native/full/ThinLTO SDK cases, plus both native signature-recovery checks.
- Clippy, formatting, Python syntax, and whitespace checks.

## Measurements

Builds and correctness checks completed before measurements. Seven alternating
instruction samples and seven separately timed samples use fresh outputs and
warm inputs. Both linkers receive a two-thread limit. Wasm reports include LLD
and Node verification; the ELF fixture uses four objects with 20000 repeated
strings each, lengths spanning vector scan boundaries, no persistent link cache,
and successful execution with exit status 42.

| Fixture | Before ms | After ms | Before instructions | After instructions |
| --- | ---: | ---: | ---: | ---: |
| Wasm cpp | 50.17 | 44.10 | 264,950,592 | 264,910,340 |
| Wasm exceptions | 49.42 | 49.45 | 402,870,234 | 402,855,147 |
| ELF strings | 10.42 | 10.66 | 23,317,083 | 23,328,631 |

Instruction counts differ by less than 0.1%; this is a reuse change, with no
demonstrated algorithmic speedup. The ELF outputs are byte-identical. All
instruction counters report 100% running time.

Raw Wasm samples: [before](shared-setup-strings-before.json),
[after](shared-setup-strings-after.json).
ELF: [samples](shared-setup-strings-elf.json),
[reproduction script](shared-setup-strings-elf.py).
