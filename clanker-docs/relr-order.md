# Relative prefix and stable order in the replacement linker

[The Rust checks](relr-mixed-kani.md) exercise the count predicate on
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

[The translator](../verification/relr_order_mir.py) reads textual MIR
from the pinned Rust 1.100.0 compiler. It checks the bodies of
[Ordered::new and prefix](../crates/bald-elf-replace-tables/src/lib.rs),
their predicates, [Rela::encode](../crates/bald-elf-replace-elf/src/lib.rs),
the flat-map closure and the full-rebuild path from the candidate vector
through the count setter. It accepts a small grammar of instructions
and edges. It regenerates [the Lean program](../verification/RelrOrderMir.lean)
and requires an exact match with the committed file.

The crate MIR contains a call to slice::partition_point. A separate
optimized Rust probe instantiates that same predicate on the same row
declaration. The translator checks the resulting LLVM instructions,
including both phi inputs, the choice of the next base, width reduction,
last probe and empty input. The 32-bit kind field starts at byte 20 of a
24-byte in-memory row in this build. Its wire position is different.
The probe checks the in-memory offsets at compile time.

For a partitioned input, `RustOrder.search_exact` proves the search can
neither fail an indexed read nor exhaust its fuel. The invariant keeps
the true count between base and base plus size, inclusive. The next
window stays inside the slice and shrinks even for odd sizes.
`RustOrder.probe_bounds` checks the midpoint and address arithmetic
under the Rust slice size limit on a 64-bit target.

The compiler and the narrow translation remain trusted. The probe checks
a separate instantiation of the library search. There is no claim about
all compiler optimizations or every possible code generation context.
The proof assumes valid Rust data and allocations, the library sort's
ordering and stability, iterator and byte-store semantics, the area and
tag setter contracts, and a supplied machine relative kind. It starts
after removal and renumbering of symbols. It does not prove Rust's
internal sorting algorithms or the loader semantics of symbolic records.

## Reproduction

Run `scripts/check-relr-proof.sh`. The translator changes six inputs
that lead to different generated programs and rejects nineteen unsupported
IR changes. These controls exercise translation. A separate
[differential test](../verification/RelrOrderMirExamples.lean) compiles
the production Ordered methods and compares their results against the
translated program using a proved stable reference sort. The 535 cases
cover every mask through eight rows and selected longer inputs through
257 rows, including the boundary between small and large sorts. Together
they check 5,017 rows with zero and maximal symbol indexes, signed extrema
and distinct addresses to expose changes to equal-key order.
