# WebAssembly common-symbol scaling

Final and relocatable linking each scanned every active input symbol once per
retained common definition. Thousands of commons therefore caused quadratic
work. Fixes `407a234a` (final layout) and `8c92f9da` (relocatable emission)
index retained common names and gather maximum size/alignment in one scan
when more than eight commons survive. Small sets keep bounded direct scans.
Temporary name storage scales with retained commons. Ordinary partial links
never initialize the index; final allocation order remains input-coordinate order.

These are performance bugs. Allocation semantics were already correct; the
tests preserve them rather than claiming an earlier mislink. No linker-script
support changed.

Both fixes are measured at `8c92f9daa9c138a1b6b72895a3fb7b0c6d5c9c3d`.
Final links compare against `0610aaad9ba4cbc4276a1661a5692efba3efeaeb`;
its saved binary was built at `5d1bd73c`, with only verification artifacts
added afterward. Partial links compare against `407a234a5fd4a706f784ba895510bdec58a7278c`,
isolating the second fix. All binaries use `scripts/build-release.sh -p bald`.
Binary/input hashes, versions, commands, pair orders, and samples are retained.

At 16,384 commons, final linking is about 73 times faster and partial linking
about 86 times faster. All ten final-link workloads clear a 1% latency margin
with Holm correction at suite alpha 0.025. Nine partial workloads clear the
same initial check. Ordinary partial code is initially inconclusive (ratio
1.00609, 95% CI 1.00213–1.01006); its planned fresh 4,000-pair follow-up clears
the margin (ratio 1.00244, 95% CI 0.99897–1.00592, alpha 0.025). Samples are
never pooled. Initial and follow-up stages allocate total alpha 0.05 for the
partial suite. These are separate final and partial suites, not a joint
familywise claim across both suites.

Eight selected WebAssembly integration tests pass. The new allocation test
checks 8, 9, and 64 commons, both input orders, reordered declarations,
independently varying size/alignment, final and partial-to-final links,
exported addresses, data end, and zero contents against an independent model.
Existing tests cover common/absolute symbols, data alignment, cross-object
data, initial memory, weak resolution, partial memory options, and invalid
memory limits. Clippy for both affected crates, formatting, crate-size,
wildcard-import, and Git file-size checks pass.

`reproduce.py` generates ten workloads per mode. Code, 256 ordinary data
symbols, and 1/8/9 commons use 3,000 balanced AB/BA pairs each; 512 commons use
500 pairs, 4,096 use 100, and 16,384 use 40. Final linking also checks 8,192
commons with only 2/9 retained definitions, at 1,000 pairs each. Partial linking
instead checks 8,192 ordinary data symbols plus 1/9 commons, also at 1,000 pairs
each, covering the lazy lookup's discovery cost.

All fixtures are compiled and checked with Node.js before timing. Partial
outputs are re-linked and executed beforehand; only the partial link is timed.
Both arms must produce identical output bytes. Three Callgrind profiles per
arm cover each workload except the two largest scaling cases, which use
native timing only. All profiling precedes timing. Each invocation removes
its output, drains children, and verifies its output hash. Inputs are warm,
outputs fresh, and both arms use one worker and disable the cache. Benchmark
runs are sequential.

`full.measurements.raw.json.gz`, `partial.measurements.raw.json.gz`, and
`partial-follow-up.measurements.raw.json.gz` retain final samples.
`initial-full.measurements.raw.json.gz` separately retains the earlier check
of `407a234a`; it does not contribute to the final verdict. `measurements.json`
is a compact report. `validation.tar.gz` retains inputs, outputs, and logs.
Two bounded ELF audits were also clean: 763 positional as-needed cases and
674 constructor/destructor-order cases. Their logs are archived.

Reproduce using matched releases from the named revisions:

```sh
python3 scripts/results/wasm-common-scaling-2026-10-11/reproduce.py /path/to/0610aaad/bald /path/to/8c92f9da/bald --baseline-revision 0610aaad9ba4cbc4276a1661a5692efba3efeaeb --candidate-revision 8c92f9daa9c138a1b6b72895a3fb7b0c6d5c9c3d --output /tmp/full.raw.json
python3 scripts/results/wasm-common-scaling-2026-10-11/reproduce.py /path/to/407a234a/bald /path/to/8c92f9da/bald --baseline-revision 407a234a5fd4a706f784ba895510bdec58a7278c --candidate-revision 8c92f9daa9c138a1b6b72895a3fb7b0c6d5c9c3d --mode partial --output /tmp/partial.raw.json
python3 scripts/results/wasm-common-scaling-2026-10-11/reproduce.py /path/to/407a234a/bald /path/to/8c92f9da/bald --baseline-revision 407a234a5fd4a706f784ba895510bdec58a7278c --candidate-revision 8c92f9daa9c138a1b6b72895a3fb7b0c6d5c9c3d --mode partial --case ordinary-code --ordinary-rounds 4000 --output /tmp/follow-up.raw.json
BALD_WASM_ARGS='--wasm' python3 scripts/test-wasm.py /path/to/8c92f9da/bald WasmTests.test_many_common_symbols_keep_maxima_and_allocation_order WasmTests.test_common_and_absolute_symbols
```

These are local Linux wasm32 measurements. LLVM 18.1.3 aborts when reading
this repository's supported common-symbol metadata; its version and crash
log are archived. Common workloads therefore use independent allocation and
runtime models plus baseline byte equality, rather than an LLVM common-symbol
oracle. This does not establish performance on every workload or host.
