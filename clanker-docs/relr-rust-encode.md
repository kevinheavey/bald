# From rustc MIR to the RELR bytes a loader reads

For the independent Aeneas proof and build instructions, see
[Checking RELR with the Aeneas fork](#checking-relr-with-the-aeneas-fork).

The [publication theorem](../verification/RelrRustEmit.lean) joins three
standalone contracts. It starts with the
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

| Rust input | Standalone Lean contract | Kernel proof |
| --- | --- | --- |
| [Public encoder and driver](../crates/bald-elf-relr/src/lib.rs), [bitmap and scans](../crates/bald-elf-relr/src/window.rs), [sorted view](../crates/bald-elf-relr/src/sites.rs) | [RelrRustEncodeMir](../verification/RelrRustEncodeMir.lean) | [RelrRustEncode](../verification/RelrRustEncode.lean) |
| [Layout decision and settled payload](../crates/bald-layout-records/src/relr.rs) | [RelrRustSettleMir](../verification/RelrRustSettleMir.lean) | [RelrRustSettle](../verification/RelrRustSettle.lean) |
| [Section writer, slot method and word reader](../crates/bald-output-dyn-relocs/src/lib.rs) | [RelrRustEmitMir](../verification/RelrRustEmitMir.lean) | [RelrRustEmit](../verification/RelrRustEmit.lean) |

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
Lean 4.36.0 and executable temporary storage. It compiles the checked-in
contracts and proofs and rejects unexpected axioms. [The native checks](../verification/relr_native.py)
compare compiled Rust against [the Lean contracts](../verification/RelrNative.lean).
The encoder checks 15 mutations including dispatch, parity, the two paired
attempts and wrapped arithmetic. Settlement checks five including exact
fit and unrelated blockers. The writer checks six including a misplaced
range, omitted slots, a changed boundary and wrong padding. Each altered
binary must give a different answer on its witness. The writer compares
all output bytes, including a guard byte before the section.

The Aeneas proofs below check fresh Rust translations in both overflow
modes. The optimizer, assembly and unwinding paths are outside the model.

The call contracts assume successful allocations and ordinary slice,
sort, vector, intrinsic and destructor behavior. Layout supplies a valid
section ID when present, the section facts and architecture word size,
the available reservations and each placement's initial words.
The writer assumes exclusive access to the output. The results concern
the RELR stage and the mathematical loader. They do not verify operating
system I/O, arbitrary symbol resolution, or all linker control flow.
No extraction or proof code enters a production binary.

## Checking RELR with the Aeneas fork

The [Aeneas check](../scripts/check-relr-aeneas.sh) builds an independent
proof from Rust without calling any Python MIR translator. It shares the
[codec](../verification/RelrCodec.lean), [scan](../verification/RelrScan.lean)
and [loader](../verification/RelrHistory.lean) specifications with the
standalone proofs above.

* [RelrWindow](../verification/aeneas/RelrWindow.lean) and
  [RelrEncode](../verification/aeneas/RelrEncode.lean) prove that the
  public encoder sorts the caller's slice and returns the canonical
  words for even addresses, including duplicates. Any odd address
  causes a panic, even after a wrapping bitmap scan.
* [RelrAuthWindow](../verification/aeneas/RelrAuthWindow.lean) and
  [RelrAuth](../verification/aeneas/RelrAuth.lean) prove the same canonical
  result for `encode_auth` on arbitrary even addresses. A changed residue
  ends the current bitmap without consuming the address. If a checked
  cursor advance overflows, every remaining address is below the next
  mathematical window. Returning to the literal loop preserves the stream.
* [RelrLoader](../verification/aeneas/RelrLoader.lean) proves ELF1 and ELF2.
  For any number of even, in-width addresses, the independent loader visits
  the sorted distinct sites exactly once. Each word fits the target. The
  first word is the smallest site, the encoder emits no empty bitmap and
  the word count is bounded by the number of distinct sites.
  [RelrShape](../verification/aeneas/RelrShape.lean) also proves the exact
  two-address ELF64 result and all pairs of slots in adjacent windows.
  [Rust tests](../crates/bald-elf-relr/tests/loader.rs) exercise the former
  cover cases at the ELF32 and ELF64 boundaries.
* [RelrLayout](../verification/aeneas/RelrLayout.lean) proves the retry
  hint and payload decision for the generic settler on vectors and
  borrowed slices. [RelrSettlement](../verification/aeneas/RelrSettlement.lean)
  checks the actual `EntrySize::of` for each architecture. X68 proves the
  whole-slot readiness test, exact payload, alignment and hint growth,
  including a vector at the 64-bit host allocation limit. X04 and X05 check
  independent old and new bitmap slots and the distinction between empty
  and absent tables after a retry.
  [RelrWrite](../verification/aeneas/RelrWrite.lean) and
  [RelrFile](../verification/aeneas/RelrFile.lean) prove the section
  checks and the complete resulting file, including padding, untouched
  bytes and rejection before any write. The loop borrows each slot directly
  from the output slice and writes the word into that slot.
* [RelrPublish](../verification/aeneas/RelrPublish.lean) connects those
  calls in Lean. For a sequence of supplied placements with even sites
  and encoded sizes that fit in u64, `publication` predicts the retry
  hints, any terminal decision and every output byte. For sites
  that fit the word size, `readPublished` recovers the sorted distinct
  sites from the written section using the mathematical loader.
* [RelrStreamHistory](../verification/aeneas/RelrStreamHistory.lean) proves
  X78 and X79 for any finite list of attempts. Full placements use the
  actual hint update and section bytes. A patch can read an ELF64
  snapshot whose table and watched word match the prior publication.
  The [editor proof](../verification/aeneas/RelrPatchAttempt.lean) handles
  both accepted and malformed prior tables. The loader comparison holds
  for all biases, including sums that wrap.
* [RelrPairs](../verification/aeneas/RelrPairs.lean) checks X01 and X02.
  The test helper settles a borrowed encoding with an exact reservation
  before selecting a section with zero or one padding word. For two
  arbitrary even, in-width addresses the proof checks every output byte
  and the exact order of loader visits for each width.
* [RelrLoad](../verification/aeneas/RelrLoad.lean) proves the same
  sufficient pass budget described above, with C below 2^60. With room
  for `max(C, S)` slots at each supplied file offset, representable even
  addresses and each retry carrying the requested reservation forward,
  `settledLoader` guarantees publication. At any load bias the loader
  visits each distinct site once and agrees with fresh relocation.
  Both four- and eight-byte output are little-endian.
* [RelrEndian](../verification/aeneas/RelrEndian.lean) proves X76 and X77
  for both word sizes and byte orders. The extracted `flip` reverses one
  field and the `words` loop updates each complete field through
  `as_chunks_mut`. The proof composes the actual section bytes, including
  padding, with this pass. For every query the loader visits it once if
  present and zero times otherwise. The loaded value agrees with fresh
  relocation for every bias. The caller selects the width and byte order.
  Parallel scheduling of disjoint word-aligned blocks remains external.
* [RelrCursor](../verification/aeneas/RelrCursor.lean) checks the separate
  ELF64 little-endian incremental reader on an arbitrary word. `visitWord`
  proves that a rejected read preserves the cursor and that a successful
  read yields the exact origin, mask, next cursor and sequence of addresses.
* [RelrRanks](../verification/aeneas/RelrRanks.lean) proves X80. Swapping
  two neighbors anywhere in the input preserves the number of sites below
  and through a query. Those counts in the original slice determine the
  relation of every sorted element to the query, including duplicates.

* [reservationRebound](../verification/aeneas/RelrAuthRetry.lean) proves
  ELF8. It follows two calls to the extracted `State::next_hints` across
  `State::reserve`. A decrease in the packed count makes fallback stick,
  including when the count rebounds. Otherwise the reservation grows
  to the larger of the available and required sizes. The first state
  starts outside fallback and uses the same byte requirement on both
  passes. The proof allows any section ID returned by a successful
  allocator. Both the isolated slice and the workspace translation
  check the theorem.

* [shrinkForcesRela](../verification/aeneas/RelrAuthPlan.lean) follows
  X10 from an eligible signed addend through an out-of-range addend and
  back. Two matching data records drop out of the packed partition,
  leaving one GOT record. On rebound the planner emits no words and
  retains all three records in RELA.
* [joined](../verification/aeneas/RelrAuthJoined.lean) checks X11 for
  arbitrary signed 64-bit addends, six initial image words and either
  byte order. Moving the GOT from 4104 to 4112 changes the bitmap from
  3 to 5 when both sites qualify. The two data visits count separately
  but give just one address. The theorem checks the resulting table and
  both places, preserving the upper 32 bits at each patched place. It
  also checks the untouched words and unused suffix of the 48-byte image.
  The [table proof](../verification/aeneas/RelrAuthTable.lean) allows
  any fitting reservation made of whole words, including padding.

The [AUTH extraction](../scripts/extract-aeneas-relr-auth.sh) supplies
the three visits after symbol evaluation. It uses file offsets 8 and
24 for the two places and 32 for the table. The callback supplies the
mapped GOT offset. Section IDs, diagnostics and unused symbol fields
have stand-ins. The proofs cover the planner, packing decisions and
writes under these inputs. They do not establish symbol resolution,
GOT mapping, consistency of conflicting duplicates or RELA serialization.

After checking the clean proofs, the script replays the twenty-four
[Rust edits](../scripts/relr-aeneas-mutations.tsv) in isolated temporary
directories. [Encoder and reader cases](../verification/aeneas/RelrFaults.lean),
[RELA cases](../verification/aeneas/RelrRowFaults.lean),
[mapping cases](../verification/aeneas/RelrMapFaults.lean),
[AUTH writes](../verification/aeneas/RelrAuthFaults.lean)
and [reservation cases](../verification/aeneas/RelrHintFaults.lean) check both
the baseline and each expected wrong result. Each mutant must
translate, compile and leave a goal unsolved in the targeted proof.
X10 forgets an earlier fallback. X11 clears the highest bit of the
original metadata even when the addend is zero.
X76 clears a field, X77 uses a four-byte stride in the ELF64 reader and
X78 accepts a table when another section needs a retry. X79 negates a
queued addend. X80 overwrites the first sorted site. ELF1 gives a bitmap an extra slot and produces
a word that exceeds 32 bits. ELF2 removes the divisibility test and loses
address 10 from `[0, 8, 10]`. ELF8 incorrectly forces fallback when
the packed count stays equal. X129–X132 negate the projected addend,
clear the low byte of a queued write, pack a symbolic relocation and
reject an exact fit. These break the corresponding
[row proofs](../verification/aeneas/RelrRowPrimitives.lean).
X178–X182 reverse header or tag precedence, use memory size for
file size, alias file offsets or truncate a span. They break the
[field reader](../verification/aeneas/RelrFields.lean) or the
[lookup proofs](../verification/aeneas/RelrLookup.lean).
Both overflow modes run the entire check.

The script adds the ELF64 reader and editor to a temporary copy of the
encoder crate. Extracting them together links the editor's call to
the verified encoder. It also isolates the production settlement and
section writer. Settlement uses the actual ELF architecture and word
size functions. The writer receives layout facts, the resulting width and
the settled slice through small Rust stand-ins. The reader reconstructs program headers and dynamic rows from
file bytes using reduced image structs. Writer errors keep their control
flow and discard their messages. Layout generation, section ID validity
and the surrounding linker are outside
the proof. We trust rustc, Charon, Aeneas and the Rust library contracts,
including successful allocations and a sorted permutation for
`sort_unstable`. Panic formatting assumes success and ignores the text.

[RelrDecode](../verification/aeneas/RelrDecode.lean) proves the ELF64
replacement decoder agrees with the checked codec under the vector
length bound. [RelrReopen](../verification/aeneas/RelrReopen.lean)
connects that decoder to the bytes produced by a successful placement.
Unlike the mathematical loader, the incremental reader rejects overflow
of the exclusive cursor even for empty padding. See the
[decoder contract](relr-rust-decode.md#independent-aeneas-proof) for the
size bound and the [shared restart proof](relr-rust-decode.md#connecting-the-two-lean-versions)
for the connection to the standalone history.

On x86-64 Linux, use an active OCaml 5 opam switch, rustup and elan.
Build the pinned fork once, then run the last command from Bald.

```sh
git clone --branch lean-fixes https://github.com/kevinheavey/aeneas.git ../aeneas
git -C ../aeneas checkout --detach e52ed4885e759079d4f0911998c1859ec3dd2b50
(
  set -e
  cd ../aeneas
  opam install src --deps-only --with-test
  make setup-charon
  make build-dev
  cd backends/lean
  lake exe cache get
  lake build Aeneas Aeneas.Control.Boolean Aeneas.Control.Branches
)
scripts/check-aeneas.sh ../aeneas
scripts/check-relr-aeneas.sh ../aeneas
```

The script runs the fork's Lean 4.36 with Rust overflow checks off and
on, generating fresh files in temporary storage. It checks the named
proofs and the translated reader and edit functions for dependencies beyond Lean's standard axioms. This catches any use of the
generated crate's external declarations for formatting and hashing.
