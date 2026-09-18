# Native LTO COMDAT selection

The per-input final-codegen approach described here was superseded by
[selection before combined LTO](../native-lto-selection/README.md).

The shared helper now preserves non-`any` COMDAT contributions until Bald's
existing COFF selector can compare generated sections. This covers `samesize`,
`exactmatch`, `largest`, and `nodeduplicate` (LLVM lowers the latter to COFF
`NODUPLICATES`). Associated sections follow the selected leader.

Selection is a linker responsibility; see LLVM's
[COMDAT specification](https://www.llvm.org/docs/LangRef.html#comdats).
LLVM's LTO symbol table supplies group names and kinds, not generated sizes or
contents. Reusing `bald-pe-comdat` avoids a second approximation of those rules.

Ordinary all-`any` IR groups retain combined LTO. Non-`any` groups or a collision
between an IR group key and native definitions cause the request's inputs to be
compiled separately, in order, reusing their parsed LLVM symbol tables. They
retain per-module optimization but lose cross-module LTO optimization. Native
collisions matter because an additional native `largest` contribution changes
how even IR `any` groups must be selected.

Multi-input native COMDAT links now require the matching helper, including pure
full and pure ThinLTO links. The unsupported-selection/status-78 fallback has
been removed. Native codegen also now uses the target's default
relocation model unless PIC is requested; forcing static addressing broke x64
COFF references above 4 GiB.

Validation:

- LLVM 18 helper build; 58 COMDAT cases covering all full/Thin pairings, winner
  sizes/content, kind conflicts, duplicate rejection, associative data, mixed
  native/IR contributions, and function leaders. Tests call the helper directly
  and link original bitcode; failed links preserve the prior output. Pure full
  and pure Thin COMDAT links also exercise automatic helper discovery.
- Native COFF LLD comparison for the pair matrix. LLD 18 rejects duplicate
  associative globals when a later `largest` leader replaces the first; those
  cases instead assert the expected winning leader and associated data directly.
- Existing native LTO regression passes (Mach-O arm64 and COFF arm64/x64,
  resolution, optimization levels, caches and repeated links).
- All 25 WebAssembly LTO tests pass with LLVM 18.
- LLVM 22 helper builds and its metadata/full/Thin repeated-call integration
  passes. Native testing with that SDK was unavailable: it contains only the
  WebAssembly target, and rejects the x64 COFF triple before code generation.
- Focused Rust tests, clippy with warnings denied, release builds of both
  linkers, and the 1,000-line crate limit check pass (350 crates).
