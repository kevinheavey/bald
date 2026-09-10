# Address-only function signature compatibility

Declarations used only to take a function's address now resolve to the selected
definition even when their nominal signatures differ. This permits casting a
function pointer back to the actual definition's type before calling it. Previously
the final link replaced these declarations with traps and partial links rejected
them. Directly called mismatches retain the existing warning/trap behavior.

Final and partial linking share one relocation classification helper, following
[LLD 18's input classification](https://github.com/llvm/llvm-project/blob/release/18.x/lld/wasm/InputFiles.cpp#L460-L491).
It scans for function-index LEB relocations only when signatures differ, keeping
the normal matching-signature path free of this scan. Existing resolution, table,
GOT, relocation and output paths handle the selected definition.

Validation:

- All 100 integration methods pass through both standalone and unified entrypoints.
- New differential tests cover both input orders, pointers in code and data,
  debug inputs, compressed output, fatal warnings, and partial objects exchanged
  in both directions with LLD 18. Shared wasm32 and memory64 modules return 42
  through the cast pointer from each of two module instances.
- Existing directly called mismatch, unresolved import and duplicate definition
  regressions still pass. Seven unit tests, clippy with warnings denied, formatting
  and diff checks pass.

The unchanged 512-object static fixture used five alternating whole-process
user-instruction samples, warm inputs and fresh outputs. Bald's median was
19,363,809 instructions versus LLD 18's 47,338,627, within 0.02% of the preceding
Bald result. Output sizes remain 7,771 and 7,732 bytes respectively. Counters ran
at 100%; this measures the ordinary link path, not mismatch-heavy workloads.
No elapsed-time claim is made. The release binary hash was verified against
[the raw results](address-only-instructions.json).

Competing definition variants, incompatible import-only declarations, directly
called mixed-signature partial links, and dynamic TLS remain parity gaps.
