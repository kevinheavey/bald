# Static x86-64 relocation repair after layout changes

A caller can keep exactly the same object bytes and still need a new
displacement or stored pointer after another object changes. Conversely,
translating the caller and callee by the same amount can leave the
displacement unchanged. The two cases have different optimal patches.

## What the proofs establish

[LinkLayout](../verification/LinkLayout.lean) takes each live field's
new file offset, virtual place, resolved address, relocation kind and
addend. Ordinary bytes use one-byte literals. Both lists and all their
coordinates may change, including moves into the previous locations of
other fields. The new ranges must fit the file and be pairwise disjoint.
The old cache may contain arbitrary data.

* The field writer implements the little-endian static ELF formulas for
  PC8, PC16, PC32, PLT32, PC64, 8, 16, 32, 32S, 64, SIZE32 and SIZE64.
  It wraps arithmetic at 64 bits before checking the field range.
  This includes displacements crossing the wrap boundary. SIZE uses the
  selected symbol size as its operand.
* Fresh emission and repair accept exactly the same proposed layout.
  On success the readback proof recovers S + A modulo 2^64, where S is
  the selected operand and A the input addend. For absolute bytes and
  halfwords it takes the sign from the input expression. For direct CALL instructions
  with addend −4 the machine destination is precisely S. A stored
  absolute pointer with zero addend also reads back as S.
* Comparing different placements removes S from the recovered value.
  This comparison alone cannot tell which definition won. The
  [history proof](../verification/LinkHistory.lean) ties calls and
  pointers to the current definition chosen from the object inputs.

### Short fields and reuse

The fixed linker accepts values within the ranges shared by GNU ld and
LLD. All limits below are inclusive.

| Relocation | Expression | Minimum | Maximum |
| --- | --- | ---: | ---: |
| R_X86_64_8 | S + A | −128 | 255 |
| R_X86_64_16 | S + A | −32768 | 65535 |
| R_X86_64_PC8 | S + A − P | −128 | 127 |
| R_X86_64_PC16 | S + A − P | −32768 | 32767 |

Here P is the address of the field. GNU ld also accepts absolute
values down to −256 and −65536, and PC16 values from −65536 through
65535. Lean rejects those additional cases. A static PIE requires
absolute operands to stay fixed and PC-relative targets to move with
the image.

[LinkLayoutClosure](../verification/LinkLayoutClosure.lean) characterizes
which users must be revisited. At the same file offset with the same
encoding form, `reuse_bits` characterizes reuse by equality of the
encoded bits. For example, −1 and 255 both encode as `ff` in an
absolute byte. With the same signed interpretation, `reuse_exact`
lifts this to equality modulo 2^64. Under that condition a moved target
forces a rewrite when the caller's placement, relocation kind and
addend stay fixed. With a trusted cache, rewriting every field absent from
the old resolved list is sufficient. With untrusted data, the Lean
repair algorithm compares candidate bytes against the old file.

For a fixed source order, the byte-comparing algorithm issues a sublist
of the writes of every successful whole-field selection that does not
rely on bytes beyond the previous file. This minimizes both write count
and bytes issued within that class. A different granularity can change
the bound. The result says nothing about system calls or elapsed time.
Any safe selection produces the same file as writing every field into
the same initial file. The result survives every chunk size and allowed
schedule of the [store model](../verification/RelrStore.lean). Even with
different initial padding, every fully covered range agrees byte for byte.

## Calls that name the old place of a moved body

[LinkLayoutThunk](../verification/LinkLayoutThunk.lean) checks an E8
opcode and displacement, an absolute function pointer and signed
PC-relative data for each caller. Both kinds of data must hold one public
address, which is that of the body or the one that the call names. All
callers of the same body must agree on it. A patch that moves a function
writes its new address over the pointers and leaves a jump for the calls.
When a call names the jump, the checker reads the E9 opcode and signed
displacement there and proves that this single jump reaches
the moved body. The placement witness supplies file offsets, virtual
addresses and body locations. The checker does not infer instruction
boundaries, prove general instruction execution or handle chained thunks.

## Evidence and assumptions

Run `scripts/check-relr-proof.sh` for the theorems and
[executable controls](../verification/LinkLayoutExamples.lean).
The controls include missing adoption, stale bytes, layout growth and
deletion, overlap and truncation, arithmetic boundaries, damaged jumps
and two individually valid callers that disagree on pointer identity.
With `--images`, [the native histories](../verification/link_history.py)
supply pairs of candidate and fresh images for
[Lean replay](../verification/LinkLayoutReplay.lean). The replay checks
both actual files, generates the next candidate from the previous file,
and independently emits the fresh placement. Its two-probe manifest
supplies symbol addresses and PT_LOAD mappings from the Python reader.

For shared 32- and 64-bit fields the Lean semantics match the ordinary static cases of Rust
[apply](../crates/bald-elf-replace-reloc/src/lib.rs), as
[LinkRepairRefines](../verification/aeneas/LinkRepairRefines.lean) proves.
The native replacement writer declines byte and halfword fields.
The native checks are separate evidence. The minimality
theorem concerns Lean's writer. Rust may conservatively rewrite more
fields. This model assumes the caller supplies all live fields and
correct physical mappings. It does not certify unrepresented padding,
dynamic imports, PIE loader binding or the Rust scheduler.
