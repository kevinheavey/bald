# Address-only declarations of unresolved imports

Unresolved function declarations now share the signature of a direct caller.
Address-only declarations with other nominal types use that import while keeping
the original call_indirect types at their call sites. When no declaration calls
directly, the first declaration supplies the signature. This follows
[LLD's undefined-function selection](https://github.com/llvm/llvm-project/blob/release/18.x/lld/wasm/SymbolTable.cpp#L466-L525).

One normalization pass runs after archive/LTO resolution and before the final or
partial linker. It reuses input type storage and the existing direct-call
classification, import, relocation and output paths. Groups with matching types
do not scan relocations. Conflicting direct-call signatures remain errors.

Validation:

- All 104 integration methods pass through standalone and unified entrypoints.
- New differential tests cover direct/address-only imports in multiple input
  orders, address-only groups without direct callers, partial objects exchanged
  with LLD, shared wasm32/memory64 imports and two instances per shared module.
- Conflicting direct-call signatures fail in final and partial links, preserving
  previous output. This includes an address-only declaration preceding a direct
  declaration with the same type, followed by an incompatible direct caller.
- Seven unit tests, clippy with warnings denied, formatting and diff checks pass.

Five alternating whole-process user-instruction samples of the unchanged
512-object static fixture measured a Bald median of 19,495,568 instructions,
versus LLD 18's 47,408,558. Bald increased by 0.68% from 19,363,809 before this
change. Output sizes remain 7,771 and 7,732 bytes. Inputs were warm, outputs fresh,
and all counters ran at 100%. This measures the ordinary link path, not a
mismatch-heavy workload; no elapsed-time claim is made. The release hash matches
[the raw results](import-signatures-instructions.json).

Competing definition variants, directly called mixed-signature partial links,
dynamic TLS and other entries in the parity tracker remain open.
