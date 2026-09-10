# Shared-infrastructure follow-up

This change replaces duplicated Wasm infrastructure with existing bald codecs,
checked arithmetic, byte interning, input storage/loading, archive parsing, and
archive worker-pool policy. Function/data payloads and input type signatures now
borrow from link-lifetime storage. The shared archive reader adds thin-archive
support. Wasm resolution/layout and atomic output publication retain their own
format and publication contracts.

The same direct-object synthetic workloads were rerun with five alternating
samples per linker, warm input caches, fresh outputs, and user-mode hardware
instruction counters. The original measurements are retained for comparison.
All new samples report 100% counter scheduling coverage; output sizes and runtime
results are unchanged. These workloads do not measure archive expansion.

| Objects | Initial bald | Reuse bald | Change | LLD in new run |
|---:|---:|---:|---:|---:|
| 16 | 829,565 | 846,019 | +1.98% | 22,284,450 |
| 128 | 4,387,062 | 4,396,642 | +0.22% | 27,960,384 |
| 512 | 16,468,074 | 16,469,346 | +0.01% | 47,389,574 |

At 512 objects, instruction count is effectively unchanged and remains about
65% below LLD on this particular synthetic workload. The 16-object case grows
about 2%, consistent with a small fixed overhead from the shared infrastructure.
An intermediate version that retained both shared input storage and parser-owned
copies used about 4% more instructions at 512 objects; removing those redundant
copies eliminated that increase. No wall-clock performance conclusion is drawn.

Raw measurements and binary SHA-256: [reuse-instructions.json](reuse-instructions.json).

Validation:

- 25 Wasm integration tests passed through both `bald-wasm` and `bald --wasm`,
  including GNU/BSD/thin archives and shared archive expansion with one/two workers.
- 22 unit tests across the affected shared utilities, Mach-O dyld writer, and
  Wasm adapter passed. The Wasm-specific five-byte integer limit is tested
  separately from the shared 64-bit decoder, including every fifth-byte value.
- All 27 existing ELF core tests passed. Three Mach-O fixup tests ran and passed;
  four reported unavailable macOS/SDK/lipo prerequisites and did not execute.
- Targeted Clippy, workspace formatting, and the repository file-size guard passed.
- The full repository suite was not run.
