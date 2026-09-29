# Native input overlap and direct validation dispatch

Four ordinary release trials compare against source `73cfb023`. Their selected changes are combined in source `603e02be` for fresh PGO evaluation. These screens establish no additional Wild wins: the preceding optimized checkpoint has five unresolved comparisons.

All four final trial binaries pass 185 integration tests (9 skipped), 46 wasm32 GC tests, 46 memory64 GC tests, and 2,694 malformed-input cases. Each paired screen contains 50 rows, with eight elapsed/instruction samples and two RSS samples per arm. Bald output hashes agree, runtime preflight passes, and all rows pass sample/counter integrity and the 3% instruction-growth guard.

| Trial | Wasm unit tests | Maximum instruction ratio | Decision |
| --- | --- | --- | --- |
| Unrestricted eager/metadata overlap | 89 | 1.0046303633 | Replace with gated version |
| Substantial eager/metadata overlap | 89 | 1.0004947249 | Select for PGO |
| Direct common load/store validation | 90 | 1.0050647985 | Select for PGO |
| Direct empty block/loop/if validation | 89 | 1.0010880616 | Select narrowed version for PGO |

Native overlap lets an eager parse batch and following archive metadata share the existing bounded pool. Results and errors retain their input order; stubs, LTO, shared libraries, whole archives, and input failures drain prior work. Integration tests exercise both eager/archive transitions, trace-symbol output, malformed eager inputs competing with later malformed metadata, missing inputs, and preservation of existing outputs.

Unrestricted overlap measures ripgrep eight workers at 29.529 → 29.285 ms, but archive-tail eight workers at 33.448 → 34.148 ms and automatic width at 33.259 → 33.710 ms. A separate diagnostic run alternates arms for eight traces per arm/case: ripgrep's input-phase median falls 6.1385 → 5.588 ms; archive-tail changes 4.621 → 4.555 ms. These are phase diagnostics, excluding startup/publishing, not acceptance timing or instruction counters.

The selected overlap version requires at least two eager objects totaling 256 KiB. Small eager batches still finish before constructing the archive pool. Its ripgrep eight-worker screen measures 29.900 → 29.311 ms with instruction ratio 1.0001342. Other elapsed results remain mixed: archive-tail eight workers 32.890 → 33.559 ms, automatic 33.436 → 33.146 ms, and pulldown-cmark eight workers 11.685 → 11.941 ms. Selection rests on ripgrep timing and the diagnostic input-phase evidence; it does not override these slower measurements.

Direct load/store validation recognizes one-byte memory flags below 32 and invokes the existing typed validator with offsets read by wasmparser's feature-dependent public decoder. Padded flags and explicit memory indices retain the full opcode decoder. Differential tests check memory widths, feature flags, alignment, offsets, truncations, and exact errors. Ripgrep instructions fall 2.35% at both one and eight workers, with elapsed 48.445 → 47.959 ms and 29.082 → 28.682 ms. Pulldown-cmark instructions fall about 1.3%. Archive-tail instructions are unchanged.

The initial control-flow draft also dispatched `else` directly. Three unit tests rejected it: BinaryReader performs a frame-kind check that the visitor assumes, causing a debug assertion and altered diagnostic precedence. `unit-red-else.log` and `rejected-else-dispatch.txt` preserve that failure. Direct `else` dispatch was removed before a release binary was built. The tested final version only dispatches the complete one-byte empty block type for `block`, `loop`, and `if`; other signatures and `else` retain the full decoder. Ripgrep instructions fall 0.60–0.64%, pulldown-cmark 0.45–0.52%; parallel elapsed effects are mixed. Nested controls, typed fallbacks, malformed controls and truncations are compared against the complete validator.

The combined source passes 90 Wasm and 18 archive units. Its memory-dispatch test additionally covers 32-bit memories with memory64 decoding enabled, checking offset-range errors in that configuration. Fresh PGO and full optimized acceptance are separate work.

Records retain all raw measurements, slower results, the rejected control draft's failures, source patches, binary identities, expanded integration script snapshots, and 32 diagnostic traces. Archive readback verified 12 completed benchmark records / 200 rows, with no instruction guard failures.

- Archive: `wild-input-validation-records.tar.gz`
- Bytes: 1,374,295
- SHA-256: `35c6c0659cc2d831575dec48211fe7cb60d337da755049640ae4a31c5fa7f369`
- Audit: `wild-input-validation-audit.json`
