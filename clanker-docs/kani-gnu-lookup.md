# GNU export lookup after ordering

This follow-up to INIT13, LAY2 and RES6 is separate from the original
milestone. The [lookup harnesses](../crates/bald-layout-dyn-gnu-order/src/lookup.rs)
use a one-byte query and vary the strength and version visibility of three
definitions of A independently. A linear scan of the original definitions
selects the first visible strong definition, otherwise the first visible
weak one. A symbol's value identifies its input row. The test checks the
inverse ID map, name offsets and versions, writes a GNU hash table into
nonzero storage and checks every emitted word against a fixed table.
The production parser consumes that equal, aligned table to keep loop
bounds independent of earlier allocations. The proof requires hashed
lookup to return the expected identity or absence. The native test feeds
the emitted bytes directly to the parser.

- ELF32 uses A B A A and computes the hashes from the string table. The
  chain terminator occupies the only bit distinguishing the A and B hashes.
- ELF64 uses B A C A D E F A with cached hashes. Eight rows force two
  buckets. The first input moves to the second bucket. Three A definitions
  must retain their relative order and visibility in the first bucket.

The model runs the production count, scatter and gather closures in input
order on one worker. The short-name hash has its own proof for a nonzero
byte, NUL and arbitrary suffix in slices of length 2–16. Every substituted
call checks those preconditions. Diagnostic formatting and error disposal
fail the proof. Input strings, symbol rows and version entries are supplied
in memory. The proof excludes ELF file construction, copy aliases, explicit
version queries, sparse maps and worker scheduling. The native test runs
both hash modes and widths on both fixtures with Rayon. It makes 3,584
comparisons across 64 assignments and seven query names.

## Reproduction

Run `python3 scripts/kani.py bald-layout-dyn-gnu-order` with Kani 0.68.0
and `cargo test -p bald-layout-dyn-gnu-order --lib` for the Rayon path.
The runner discovers loop IDs for the installed compiler. Only the null
symbol precedes the first bucket. Each query compares one byte, a chain
has at most five entries, and at most four can match the query hash
after masking the termination bit. Unwinding assertions stay enabled.
The runner executes the two lookup proofs serially. Automatic assertion
reachability generated over 5 GiB of traces for the eight-row fixture,
exhausting 16 GiB while reading the report. For these two harnesses only,
the runner instead requires all three explicit coverage goals after the
lookup assertions, along with a complete successful verification summary.
The hash lemma and original scatter proofs retain automatic reachability.

## Verification results

On the change based on `6840298a65`, Kani 0.68.0 with CBMC 6.11.0
passed both lookup proofs (3/3 covers each), the one-byte hash lemma
(2/2) and all three existing ordering proofs (5/5 combined). The lookup
runs took about 62 seconds for ELF32 and 109 seconds for ELF64 in the
verifier, excluding compilation and loop discovery. The four native
crate tests passed.

## Mutation checks

Each production edit ran separately. Both were reverted.

- Skipping the `versym` permutation in [order](../crates/bald-layout-dyn-gnu-order/src/lib.rs#L108)
  failed both the ELF64 lookup identity and the version-to-row check.
- Setting the terminator on every [emitted chain word](../crates/bald-output-dyn-meta/src/lib.rs#L154)
  failed the ELF32 emitted-word comparison.
