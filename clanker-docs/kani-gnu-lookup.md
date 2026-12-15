# GNU export lookup after ordering and serialization

This follow-up to INIT13, LAY2 and RES6 is separate from the original
milestone. The [lookup harnesses](../crates/bald-layout-dyn-gnu-order/src/lookup.rs)
use a one-byte query and vary the strength and version visibility of three
definitions of A independently. A linear scan of the original definitions
selects the first visible strong definition, otherwise the first visible
weak one. Each symbol's value identifies its original row. The lookup
must use GNU hashing and return that identity or report absence.

The harness checks the inverse ID map and name offsets after ordering.
It writes the hash table into its own aligned buffer and the three other
sections at nonzero offsets in a second buffer. Both start filled with
0xff. The three sections are read back only after all three writes.

- [Symbol emission](../crates/bald-output-dyn-symbols/src/lib.rs#L599)
  writes `.dynstr` and `.dynsym`. The harness checks every string byte
  and all six fields of every symbol, including the null row. ELF32 rows
  go through [production widening](../crates/bald-input-elf32/src/lib.rs#L103)
  before the cast to `Sym`. ELF64 values exceed 32 bits.
- [Version emission](../crates/bald-output-dyn-meta/src/lib.rs#L203)
  writes `.gnu.version`. The null version must be zero. Every other
  decoded entry must match that definition's original version and hidden bit.
- The hash writer emits `.gnu.hash` from the same ordered rows. Kani
  compares every emitted word with a fixed aligned table and passes that
  equal table to the production parser to bound its loops. The native test
  passes the actual hash bytes.

## How the proofs compose

The native test uses the decoded strings, symbols and versions for both
widths. Kani does the same for ELF32. A single verification of the larger
ELF64 fixture exhausted 16 GiB, so two proofs share an explicit contract.

1. `elf64_export_tables_round_trip` calls `round_trip` with nine arbitrary
   ELF64 records, 17 arbitrary string bytes and nine arbitrary version
   entries. The helper checks every field, byte and version after writing
   and reading the sections. Even rows the query never visits must survive.
2. `reordered_exports_resolve_to_original_definitions` uses the resulting
   equality. Its stub checks the file class and all three lengths before
   returning the ordered input slices. The caller only reads the returned
   values. Both proofs start with identical scratch buffers. The ordering,
   hash writer and lookup still run in the second proof.

## Bounds

- ELF32 uses A B A A and computes the hashes from the string table. The
  chain terminator occupies the only bit distinguishing the A and B hashes.
- ELF64 uses B A C A D E F A with cached hashes. Eight rows force two
  buckets. The first input moves to the second bucket. Three A definitions
  must retain their relative order and visibility in the first bucket.

The model runs the production count, scatter and gather closures in input
order on one worker. The short-name hash has its own proof for a nonzero
byte, NUL and arbitrary suffix in slices of length 2–16. Every substituted
call checks those preconditions. Diagnostic formatting and error disposal
fail the proof. The test supplies the initial strings, ordinary symbol
fields, version entries and section ranges. It substitutes a slice copy
for parallel copying of the two small payloads. The proof excludes
resolution of input definitions, section discovery from ELF headers,
overlap with the separate hash buffer, whole-file parsing, copy aliases,
explicit version queries, sparse maps and worker scheduling. The native
test runs ordering with Rayon for both
hash modes and widths on both fixtures. It makes 3,584 comparisons across
64 assignments and seven query names.

## Record checks

Two additional proofs check the little-endian ABI offsets independently
for arbitrary symbol fields. This keeps matching reader and writer mistakes
from cancelling out.

- ELF64 writes a single record and four arbitrary string bytes, checking
  both payloads and the untouched bytes around them.
- ELF32 checks that `Sym32::try_from` succeeds exactly for representable
  values and sizes, including negative TLS offsets of magnitude at most
  `u32::MAX`. The widened record must preserve all fields, with a negative
  TLS offset read back as the zero-extended 32-bit word.

## Reproduction

Run `python3 scripts/kani.py bald-layout-dyn-gnu-order` with Kani 0.68.0
and `cargo test -p bald-layout-dyn-gnu-order --lib` for the Rayon path.
The runner discovers loop IDs for the installed compiler. Only the null
symbol precedes the first bucket. Each query compares one byte, a chain
has at most five entries, and at most four can match the query hash
after masking the termination bit. Unwinding assertions stay enabled.
The command above runs serially. With `--parallel`, the runner checks
the two lookup proofs together when their loop bounds agree, keeping
the witness counts separate by harness and worker. Automatic assertion
reachability generated over 5 GiB of traces for the eight-row fixture,
exhausting 16 GiB while reading the report. For these two harnesses only,
the runner instead requires all three explicit coverage goals after the
lookup assertions, along with a complete successful verification summary.
The other proofs retain automatic reachability.

The ELF32 writer reserves the exact row count and narrows each symbol
before copying any payload. This keeps one loop over symbols. The earlier
fallible iterator collection made CBMC expand nested iterator loops for
each output row. Native tests in `bald-output-dyn-symbols` check that
range errors leave all payloads untouched and empty section ranges
suppress table copies.

## Verification results

On the change based on `2208b688c2`, Kani 0.68.0 with CBMC 6.11.0
verified all nine harnesses in batches with the runner's solver and loop
bounds. All 21 coverage goals were reached. The two lookups reached
three each, the ELF64 table proof two, the record proofs six, the hash
lemma two and the original scatter proofs five. All 30 native tests across
`bald-layout-dyn-gnu-order`, `bald-elf-abi`, `bald-input-elf32`,
`bald-output-dyn-meta` and `bald-output-dyn-symbols` passed.

## Mutation checks

Each production edit ran separately. The original two checks preceded
the serialization extension.

- Skipping the `versym` permutation in [order](../crates/bald-layout-dyn-gnu-order/src/lib.rs#L108)
  failed both the ELF64 lookup identity and the version-to-row check.
- Setting the terminator on every [emitted chain word](../crates/bald-output-dyn-meta/src/lib.rs#L154)
  failed the ELF32 emitted-word comparison.
- Reading the ELF32 visibility byte from the binding byte's offset
  failed the arbitrary-record Kani check for `st_other`.
- Clearing the hidden bit in `.gnu.version` changed the native lookup
  result during development. Replaying the edit after splitting the
  proofs failed the ELF64 table proof at the version-entry comparison.
