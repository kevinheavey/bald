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
  PC32, PLT32, PC64, 64, 32 and 32S. It wraps arithmetic at 64 bits
  before checking the narrow signed or unsigned range. The signed check
  succeeds exactly when some signed 32-bit integer represents the result
  modulo 2^64. This includes displacements crossing the wrap boundary.
* Fresh emission and repair accept exactly the same proposed layout.
  On success the loader recovers S + A modulo 2^64, where S is the
  chosen target and A the input addend. For direct CALL instructions
  with addend −4 the machine destination is precisely S. A stored
  absolute pointer with zero addend also reads back as S.
* Comparing different placements removes S from the recovered value.
  This comparison alone cannot tell which definition won. The
  [history proof](../verification/LinkHistory.lean) ties calls and
  pointers to the current definition chosen from the object inputs.

[LinkLayoutClosure](../verification/LinkLayoutClosure.lean) characterizes
which users must be revisited. For a valid previous field at the same
file location with the same encoding form, reuse is possible exactly
when the two expressions agree modulo 2^64. A moved target forces
adoption if the caller's own placement, relocation kind and addend do
not change. With a trusted cache, rewriting every field absent from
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

## Public entries that outlive a moved body

[LinkLayoutThunk](../verification/LinkLayoutThunk.lean) checks an E8
opcode and displacement, an absolute function pointer and signed
PC-relative data for each caller. All three must denote one public
address. All callers of the same body must agree on that address.
When the entry is pinned, the checker reads the E9 opcode and signed
displacement at the entry and proves that this single jump reaches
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

The Lean field semantics match the ordinary static cases of Rust
[apply](../crates/bald-elf-replace-reloc/src/lib.rs) checked by the
[existing Kani harness](../crates/bald-elf-replace-reloc/tests/ordinary_fields.rs).
Those harnesses and native checks are separate evidence. The minimality
theorem concerns Lean's writer. Rust may conservatively rewrite more
fields. This model assumes the caller supplies all live fields and
correct physical mappings. It does not certify unrepresented padding,
dynamic imports, PIE loader binding or the Rust scheduler.
