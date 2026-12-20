# Static x86-64 field repair with Aeneas

[LinkRepair.writer](../verification/LinkRepair.lean) proves the shared
contract of the replacement writer agrees with the independent
[layout model](../verification/LinkLayout.lean) on both success and refusal.
The inputs are a section's file offset, length and virtual base, an offset
within it, a symbol address or size and an addend. The section may move in both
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
| SIZE32 | Z + A | Unsigned 32-bit fit for GNU or signed 32-bit fit for lld, and four bytes available |
| SIZE64 | Z + A | Eight bytes available |

S is the resolved symbol address, Z its declared size, A the signed
addend and P the place.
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

[The Aeneas theorem](../verification/aeneas/LinkRepairRefines.lean)
starts at [apply](../crates/bald-elf-replace-reloc/src/lib.rs) with
a resolved, defined target, no import and PIE disabled. It requires the
offset to fit usize, automatic on the 64-bit host. It follows the
generated dispatch, calls and early returns and proves agreement with
[the contract](../verification/LinkRepairMir.lean). For every successful
write, the result requests no dynamic relocation and preserves the prefix
and suffix of the buffer. Every refusal preserves the entire buffer.
The proof includes the [mutable slice updates](../verification/aeneas/LinkRepairStore.lean)
and the [machine arithmetic and conversions](../verification/aeneas/LinkRepairMath.lean).

[The SIZE refinement](../verification/aeneas/LinkRepairSize.lean)
starts at the same production dispatch for a non-import target. It
uses the symbol size, independently of the address or any forwarding
entry. The fork models `u64::wrapping_add_signed` by adding the signed
displacement in the integers and reducing it modulo the destination
width. The SIZE proof uses its value theorem. [Selective repair](link-demand.md) connects these
expressions to the declared size of the winning input symbol.

The generated dispatch also mentions GOT relaxation, TLS and
diagnostic formatting. [Unmodeled calls](../verification/aeneas/ElfReplaceReloc/FunsExternal.lean)
return an Aeneas failure. The theorem requires a normal Aeneas return,
so those calls must be unreachable under its hypotheses. The proof
trusts Charon, Aeneas, the standard library models and the compiler.
The writer proof starts after symbol selection. The [reference
linker proof](link-reference.md#from-translated-rust-to-loaded-bytes)
composes the selector and the writer for ordinary definitions. OS
writes and other relocation kinds remain outside that result.

## Reproduction

Run `scripts/check-aeneas.sh /path/to/aeneas` with the pinned fork.
The script extracts the Rust functions, compiles the proofs and
checks the axioms of `LinkRepair.Extracted.writer`, `size_writer` and
`writer_all`. The combined theorem selects the address or size of the
same target. Its only LLD restriction is on SIZE32.
Run `scripts/check-relr-proof.sh --images` for the standalone proof,
native comparison and the [certificate](link-certificate.md).

[The comparison](../verification/link_repair.py) checks all twelve
bytes of each buffer and the verdict in 330 cases. They cover signed
and unsigned boundaries, extreme offsets, wrapping and short slices.
Each of nine changed Rust implementations must disagree with the same
Lean contract.
