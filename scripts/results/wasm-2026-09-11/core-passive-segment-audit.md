# Core passive-segment compatibility

The runtime segment path was incorrectly gated on GC/typed-reference types or
feature declarations. An ordinary bulk-memory object could therefore lose its
passive data or element segments during linking. Final validation rejected the
result, but the valid input should have linked.

Runtime data is now identified independently of GC features: ordinary passive
segments without address symbols use runtime segment layout. Addressable LLVM
PIC data keeps its existing memory-layout semantics. Existing literal-data,
TLS, relocation, COMDAT, and address-symbol restrictions still apply to runtime
segments; this change does not broaden that object contract.

For ordinary element sections, actual segment-index instructions distinguish
application-owned passive elements from LLVM function-pointer metadata. GC
objects retain their existing runtime-element handling. This distinction is
important: treating every passive-shaped element section as application-owned
broke the existing element-form partial-link test when LLVM consumed the output.
That regression was caught and corrected before committing.

Two new execution regressions exercise core `memory.init`/`data.drop` and
`table.init`/`elem.drop` with no GC types or GC features, and again with the
entire target-features section omitted. Both use preceding segments to force
index growth, direct and partial links, and compressed and uncompressed output.
The data value/function reference must remain correct, and a second call must
trap after the segment was dropped. Out-of-range indices and a missing data
count section are also checked for explicit rejection in both link modes.

Verification: 43 segment/GC tests for both memory widths and both entry points;
163 integration tests per entry point, including LLVM element-form consumers;
21 Wasm library unit tests; Clippy, formatting, Python syntax, and diff checks.
The bounded malformed-input corpus completed 4,041 invocations (including
the LLVM reference) with zero bald failures. Results were recorded in
`/tmp/bald-core-passive-malformed.Sm7o30/results.json`.

At this audit point, retained relocation output for runtime passive segments and
unavoidable instruction growth in DWARF-protected inputs were still unsupported.
Full DWARF rewriting was not added or bypassed in this change.

Subsequent work enabled retained output for runtime passive data and elements;
see `retained-relocation-audit.md`. Unavoidable growth in DWARF-protected inputs
remains open.
