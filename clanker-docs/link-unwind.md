# Checking unwind ranges after static relinking

A moved function can leave its old frame description in the file with
a range of zero. A live record that still describes the old address is
a different matter. Checking that the search table and frame records
agree would miss an edit that left both pointing to the old location.

[LinkUnwind](../verification/LinkUnwind.lean) checks the ranges against
the ET_REL files used in the [static histories](link-history.md). For
each provider, the input reader follows the PC32 relocation from the
frame description entry (FDE) to a local section symbol. The FDE must
span that entire executable section. Its identity includes the object
index, so two COMDAT copies with the same name remain distinct. A live
section contributes a range at its recovered body placement. A retained
forwarding jump gets no range of its own.

## Output checks

The checker maps both sections through read-only PT_LOADs and checks
the PT_GNU_EH_FRAME address, offset, sizes and permissions against
`.eh_frame_hdr`. It scans `.eh_frame` to the terminating zero word,
checking every common information entry (CIE), every FDE and the
backward link from each FDE to a CIE. Multiple records can share a
CIE. Retired FDEs are checked structurally and contribute no range.

Separately, the checker decodes the header's PC-relative frame pointer,
entry count and data-relative search table. Each pointer must reach an
FDE boundary, and its search key must equal the decoded start of the
FDE. The table must contain all and only the nonempty FDEs, including
their record addresses and multiplicities. Its ranges must be ordered,
disjoint and a permutation of the live input ranges.

For any program counter, `search` chooses the last key at or below it
and tests the selected record's exclusive upper bound. The theorem
`Consistent.index_exact` relates the result to the full physical scan.
`Certified.lookup` proves that the returned range is exactly a live
input range containing that counter. This covers gaps, both endpoints,
and movement between different placements.

## Scope and reproduction

The reader accepts the fixture's GNU assembler x86-64 CFI subset.
Each object supplies either no unwind section or one fixed version-1
`zR` CIE followed by one 24-byte FDE with no additional rules. The
reader checks the CFI bytes, including the initial stack and return
address rules. The proof does not interpret DWARF instructions, verify
the assembler's annotations against the machine code or model a runtime
unwinder. Personality routines, exception tables and other encodings
are outside this subset.

Run the [history replay](link-history.md#reproduction) with `--lean`
and replay its manifest. The default run checked 394 live FDEs across
214 images, counting both incremental and fresh files. The optional
triples walk checked 2,190 across 1,112 images. The
[negative controls](../verification/link_unwind.py) include restoring a
retired FDE without indexing it, reversing two otherwise correct table
rows, and moving a header key and its FDE together to the forwarding
entry while keeping the search table sorted.
