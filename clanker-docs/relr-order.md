# Relative prefix and stable order in the replacement linker

[The Rust checks](relr-mixed-replay.md) exercise the count predicate on
a single row and replay a multi-row sort. The [general theorem](../verification/RelrOrderMirProof.lean)
covers the entire ordered table, including duplicate records and empty
inputs. It uses the documented stable-sort contract and proves the split
point by following the standard library search loop.

## What the writer publishes

Write R for the subsequence of input rows whose kind matches the machine
relative kind and T for all other rows. Both retain their input order.
For every list of representable ELF64 RELA records and every stable sort
implementation as specified by `RustOrder.Stable`, the following hold.

* `RustOrder.ordered` gives a permutation of the input. The actual prefix
  slice equals R and the suffix equals T. The split is exactly the length
  of R. Symbol index does not affect this count. Packing an implicit
  addend into RELR is a separate decision with a stricter predicate.
  The rows reach `Ordered::new` with those that run a resolver last
  (`resolvers_last`, [runtime relocation order](dyn-order.md)), which the
  partition keeps. The theorem takes that input order as given.
* [`RustOrder.wire`](../verification/RelrOrderMirWire.lean) decodes the
  resulting bytes and recovers R followed by T. Splitting the byte stream
  at 24 times the prefix count and decoding the halves separately recovers
  those same two subsequences. This includes both 32-bit halves of r_info,
  full-width addresses and signed 64-bit addends.
* `RustOrder.writes` predicts the queue for a successful reservation,
  including the payload, address and size updates and an optional
  DT_RELACOUNT value. If the reservation is one byte short or smaller,
  the result is a refusal. A missing count slot remains absent.
* [`RustOrder.publication`](../verification/RelrOrderMirHistory.lean)
  uses the writer at every full rebuild in a finite history. The actual
  candidate records come from the translated RELR transaction's residual
  list, retained RELA rows and explicit additions. The proof gives the
  exact reports, final loader result, per-byte trace and count invariant.
  It uses the [mixed history](relr-dual.md) conditions, including the
  narrower symbol-free x86-64 relative subset and a consistent optional
  count. A late refusal discards tentative RELR writes too.

## What was extracted

Aeneas extracts [Ordered::new and prefix](../crates/bald-elf-replace-tables/src/lib.rs),
their predicates and [Rela::encode](../crates/bald-elf-replace-elf/src/lib.rs).
[RelrOrder](../verification/aeneas/RelrOrder.lean) proves the stable
partition against the generated functions. The fork implements
`slice::partition_point` with its own proved search model. We trust
Rust's library implementation to satisfy its documented contract.
[Tables.lean](../verification/aeneas/control/Tables.lean) checks calls
to the sort, split and prefix methods in the production graphs.

[The standalone contract](../verification/RelrOrderMir.lean) keeps the
search loop used in the standalone Lean history.

For a partitioned input, `RustOrder.search_exact` proves the search can
neither fail an indexed read nor exhaust its fuel. The invariant keeps
the true count between base and base plus size, inclusive. The next
window stays inside the slice and shrinks even for odd sizes.
`RustOrder.probe_bounds` checks the midpoint and address arithmetic
under the Rust slice size limit on a 64-bit target.

The proofs assume valid Rust data and allocations, library ordering and
stability, iterator and byte-store semantics, the area and tag setter
contracts and a supplied machine relative kind. This ordering proof starts
after removal and renumbering of symbols. Rust's internal sorting algorithms
and the loader semantics of symbolic records are outside it.

## Reproduction

Run the [Aeneas checks](relr-rust-encode.md#checking-relr-with-the-aeneas-fork)
and `scripts/check-relr-proof.sh`. Five Rust changes to the sort, key,
membership, count and prefix must change the observed results. The
[differential test](../verification/RelrOrderMirExamples.lean) compiles
the production Ordered methods and `Rela::encode`. It compares their results
against the standalone contract using a proved stable reference sort. The 535 cases
cover every mask through eight rows and selected longer inputs through
257 rows, including the boundary between small and large sorts. Together
they check 5,017 rows with zero and maximal symbol indexes, signed extrema
and distinct addresses to expose changes to equal-key order.
