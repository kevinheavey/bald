# PE: discarded and collected sections

Several PE/COFF bugs found in late 2026 audits had one of two causes. Both
are about `bald_pe_write_plan::Disposition`. Check for them when you change
symbol resolution, duplicate checks, debug-info filtering or base
relocations.

## Discarded is not collected

A placement is `Discarded` when COMDAT selection kept another copy, or the
section is never output (`.drectve`, `.debug$*` merged elsewhere). It is
`Collected` when `/OPT:REF` removed it as unreachable. `dropped()` is true for
both.

- A **discarded** copy's external definitions lost to the kept copy. A
  reference to the name, including a CodeView `S_GDATA32` record or a
  relocation in debug info, means the kept copy, wherever it is.
- An external of an `IMAGE_SCN_LNK_REMOVE` section is undefined, in LLD and in
  GNU ld, unless another object defines it. MinGW links skip a relocation to
  one of its other symbols, or to any symbol of an `IMAGE_SCN_LNK_INFO`
  section (`bald_pe_resolve_target::absent_symbol`).
- A **collected** section's definitions were chosen. Nothing refers to them
  from live code, but they still count for resolution.

Code that asks only `dropped()` treats a kept copy in another object as
missing. This dropped `S_GDATA32` for COMDAT data whose kept copy came from
an object without debug info (`bald-pe-write-debug/src/gc.rs`, test
`pdb_kept_comdat_data.rs`).

## Check conflicts against what resolution chose

lld-link checks for duplicate and conflicting definitions while it resolves
names, before `/OPT:REF` runs. A check that runs later, over retained
placements only, misses a definition that resolution chose and `/OPT:REF`
then collected, and so reports errors lld-link does not:

- duplicate weak definitions beside a collected regular definition
  (`bald-pe-write-symbols/src/symbols.rs`, test `weak_default_duplicates.rs`);
- "conflicting absolute symbol" when differing absolutes sit beside a
  collected regular definition (`Prepared::collected_definition`, used by
  `bald-pe-image-layout/src/symbols.rs`).

A later check should count `Collected` placements as definitions and skip
only `Discarded` ones.

## Fuzzers

`fuzz-weak-resolution-pe` (weak externals, weak definitions, absolutes,
COMDATs, `/alternatename`, `/opt:ref`) and `fuzz-pdb-semantic-pe` (PDB
procedures, data symbols and line tables against lld-link) found or re-find
the bugs above. Run them after changes in these areas.
