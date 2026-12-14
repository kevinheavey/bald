# Static x86-64 field repair from Rust MIR

[LinkRepair.writer](../verification/LinkRepair.lean) proves the checked
translation of the replacement writer agrees with the independent
[layout model](../verification/LinkLayout.lean) on both success and refusal.
The inputs are a section's file offset, length and virtual base, an offset
within it, a symbol address and an addend. The section may move in both
address spaces. For every input, the writer either returns the same
little-endian bytes at the same file offset or leaves the section alone.
A short slice and an unrepresentable narrow value both require refusal.

| Relocation | Value before narrowing | Guard |
| --- | --- | --- |
| 64 | S + A | Eight bytes available |
| PC64 | S + A − P | Eight bytes available |
| PC32, PLT32 | S + A − P | Signed 32-bit fit and four bytes available |
| 32 | S + A | Unsigned 32-bit fit and four bytes available |
| 32S | S + A | Signed 32-bit fit and four bytes available |

S is the resolved symbol address, A the signed addend and P the place.
Rust wraps arithmetic modulo 2⁶⁴ before interpreting the value as signed
for the conversions. The proof accounts for wraparound in both the place
and target arithmetic. It also checks the unsigned conversion from a
signed 64-bit value.

`encode_eq` adds the caller's native operand bounds and uses the remaining
file extent as the available slice. Literal bytes use the original copy
rule. `repairs_eq` proves that the resulting queue, with the layout model's
separation and byte-reuse checks, gives exactly the same optional image
for any old file and any list of fields. `patch_eq` lifts the result to
the cached branch of `LinkPlan`, including arbitrary supplemental rows.

## What is checked

[The generator](../verification/link_repair_mir.py) asks the pinned Rust
compiler for new dev MIR for the [replacement writer](../crates/bald-elf-replace-reloc/src/lib.rs),
the [signed conversion](../crates/bald-arithmetic/src/lib.rs) and ELF
constants. It specializes `apply` and `absolute64` to a defined, non-imported
symbol in a non-PIE image. It checks the reachable normal blocks, including
the error exits in `pc32`, `signed_word32`, `write32` and `write64`. The
patterns retain argument positions, field projections, conversions, slice
bounds, propagation of failures, the store and successful return without
a dynamic relocation. The generator reads the kind switch, arithmetic,
narrowing predicates and byte order into the
[executable Lean translation](../verification/LinkRepairMir.lean).
It checks field order against the Rust declarations. Unsupported changes
to these paths or a stale translation fail the check.

The generator, interpretation of rustc text MIR, 64-bit host, Rust type
and library semantics and compiler are trusted. The result concerns
normal execution, excluding panic and allocation failure. The writer
receives an already selected address. The proof keeps the Lean policy
for planning, coverage, reuse and publication. It does not verify the
Rust driver, choice of closure, actual section buffers, OS writes,
relaxation, TLS, imports or dynamic relocations.

## Reproduction

Run `scripts/check-relr-proof.sh --images` with the prerequisites in the
[certificate](link-certificate.md). For the generator alone, with
`LinkLayout.olean` and its imports on `LEAN_PATH`, run

```sh
python3 verification/link_repair_mir.py --check --mutations
```

The controls check all twelve bytes of each test buffer and the verdict,
including unchanged bytes beyond short slices. They compare 330 cases for
the original implementation and each of nine changed Rust executables
with their own translations. They cover signed and unsigned boundaries,
extreme offsets, wrapping and invalid ranges. Every changed executable
must differ from the baseline. Nine additional unsupported edits to MIR
must stop extraction. After an intentional supported Rust change,
`--write` regenerates the Lean module for review and proof.
