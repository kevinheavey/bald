# From rustc MIR to the RELR bytes a loader reads

The [publication theorem](../verification/RelrRustEmit.lean) joins three
executions extracted from the workspace compiler. It starts with the
sites and available space at successive layout passes, then follows the
encoder, the decision to retry or settle, and the writer. The theorem
predicts the complete file as a function of the initial file and those
inputs. The attempts may have different addresses, different numbers of
sites and different initial memory.

* If all attempts are refused, the sequence of retry hints is exact and
  the file is unchanged.
* If a pass settles but its reserved interval extends past the output,
  the writer rejects it before the first copy.
* Otherwise the current table, including padding, replaces exactly its
  reserved interval. Every other byte retains its old value.

The stronger `RustEmit.settled_loader` theorem gives a sufficient pass
budget and output size. Let C bound the number of **distinct** sites at
each placement. Let S be the initial reservation in slots and B the
number of proposals blocked by unrelated layout constraints. More than
`max(C − S, 0) + B` proposals and output space for `max(C, S)` slots
suffice. The theorem picks the first fitting placement, recovers its
bytes by reading the actual sequence of modeled slice writes, and shows
that loading it at any bias agrees with a fresh relocation of those
sites. A site is visited once if present, zero times otherwise. This
uses the same hypotheses on reservation growth as the
[convergence proof](../verification/RelrConvergence.lean). It leaves the
construction of the placements and the rest of layout outside the claim.

## What the extraction covers

| Rust input | Generated Lean | Kernel proof |
| --- | --- | --- |
| [Public encoder and driver](../crates/bald-elf-relr/src/lib.rs), [bitmap and scans](../crates/bald-elf-relr/src/window.rs), [sorted view](../crates/bald-elf-relr/src/sites.rs) | [RelrRustEncodeMir](../verification/RelrRustEncodeMir.lean) | [RelrRustEncode](../verification/RelrRustEncode.lean) |
| [Layout decision and settled payload](../crates/bald-layout-records/src/relr.rs) | [RelrRustSettleMir](../verification/RelrRustSettleMir.lean) | [RelrRustSettle](../verification/RelrRustSettle.lean) |
| [Section writer and its slice closures](../crates/bald-output-dyn-relocs/src/lib.rs) | [RelrRustEmitMir](../verification/RelrRustEmitMir.lean) | [RelrRustEmit](../verification/RelrRustEmit.lean) |

**Encoding.** `RustEncode.public` starts before the in-place sort. For
any implementation of the sort that returns a nondecreasing permutation,
and any finite input fitting the machine bounds, the resulting slice
is the sorted slice. The encoder returns exactly the canonical words
if all sites are even and fails the parity check otherwise. The latter
direction needs a separate proof because only literals are checked for
parity. No accepted bitmap can swallow the first odd site, even if the
cursor has wrapped. At the public encoder interface every site is a
u64. A valid ELF32 placement additionally fits in 32 bits.

The execution uses absolute slice indices. The proof relates the
unconsumed suffix at each index to the [scan model](../verification/RelrScan.lean).
It treats both stops in a pair, the last unpaired input, the duplicate
scan and the reset after a nonempty flush. The recursive fuel in Lean
bounds visits to a loop head, including EOF. Each advancing transition
consumes input. The proofs show the fuel suffices for every admissible
length and a successful increment never wraps. There is no fixed
unrolling limit.

**Settlement.** `RustSettle.active` quantifies over an opaque payload
and any length projection within the allocation bound. It gives the
updated byte hint and the entire forwarded value, even for an unaligned
reservation or an incoming hint different from the reservation. A
missing table has its own theorem. `RustSettle.history` uses the
concrete length, view and word projections, re-encodes each candidate
and carries only the byte hint across passes. It returns both the
attempt reports and the exact winning words. The history assumes a
table is reserved, possibly with zero slots.

**Writing.** `RustEmit.wrapper` includes an absent output section, a
NOBITS section, missing settled words, partial final slots, a short
reservation, overflow and a short file. The normal writer uses
little-endian u64 bytes truncated to the word width. Every padding
entry has value one. The extracted loop records each checked slice
copy, including its physical offset. `RustEmit.physical` proves the
per-byte event sequence equals a single copy of the serialized words
and recovers the table via the [byte store](../verification/RelrStore.lean).
The result also applies before the separate byte-order pass on a
big-endian target. The loader theorem uses little-endian data.

## Reproduction and trust boundary

Run `scripts/check-relr-proof.sh` with the pinned 64-bit Rust toolchain,
Lean 4.12.0 and executable temporary storage. It compiles the checked-in
definitions and proofs, compares the extractions and rejects unexpected
axioms. To regenerate the definitions after a deliberate change, run
the following from the repository root.

```sh
python3 verification/relr_encode_mir.py --write
python3 verification/relr_settle_mir.py --write
python3 verification/relr_emit_mir.py --write
scripts/check-relr-proof.sh
```

Review the generated differences when updating a translator. Each
`--check` invocation requires equality with the corresponding tracked
module and also changes real Rust operations in temporary copies. The
encoder checks 15 mutations including dispatch, parity, the two paired
attempts and wrapped arithmetic. Settlement checks five including exact
fit and unrelated blockers. The writer checks six including a misplaced
range, omitted slots, a changed boundary and wrong padding. Each mutant
must yield a different translated execution and the altered Rust binary
must agree with that execution on the witness. The writer and settlement
checks compare the unmodified isolated translations with those from the
workspace crates before running the isolated mutants. The writer checks
all output bytes, including a guard byte before the section.

The proof trusted by the Lean kernel concerns the generated definitions.
The [encoder translator](../verification/relr_encode_mir.py) symbolically
follows normal rustc MIR edges and reuses that logic for the
[settler](../verification/relr_settle_mir.py) and
[writer](../verification/relr_emit_mir.py). It translates assignments
and branches into Lean expressions, exposes the live state at selected
loop heads, and lowers calls to known functions and library operations.
The translator, the selected cut points, rustc's textual MIR and the
compiler remain trusted. The extraction uses generic MIR with overflow
checks disabled. The assembly, optimizer and unwinding paths are outside
the model.

The call contracts assume successful allocations and ordinary slice,
sort, vector, intrinsic and destructor behavior. Layout supplies a valid
section ID when present, the section facts and architecture word size,
the available reservations and each placement's initial words.
The writer assumes exclusive access to the output. The results concern
the RELR stage and the mathematical loader. They do not verify operating
system I/O, arbitrary symbol resolution, or all linker control flow.
No extraction or proof code enters a production binary.
