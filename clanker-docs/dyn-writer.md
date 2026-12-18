# Constructing and writing ELF version tables

[The full writer](../crates/bald-output-dyn-meta/src/lib.rs) emits one
16-bit version per dynamic symbol, one Verneed chain per provider and
one Verdef chain per definition. A definition starts its auxiliary
chain with its own name, then lists its parents.

[Writer.tables](../verification/DynWriter.lean) checks all three
successful emission loops over arbitrary finite lists. For each table,
the first copy starts at the section base, each subsequent copy starts
at the preceding end, the assigned range equals the payload length,
and the final cursor equals the base plus the preflight size. The
specification constructs bytes in ELF64 little-endian field order and
computes the next outer link from the actual auxiliary payload length.
It groups each definition name with the parent names in a single chain.
A last record has a zero next link, including a definition's own name
when there are no parents.

`Writer.bytes_exact` equates the complete stream of stores at any byte
with the stream from one contiguous write of those bytes. The result
includes bytes beyond either end, so it detects extra writes even when a
later store would undo their effect. `Writer.reopen` recovers the whole
table from any prior file after the stores and any subsequent disjoint
writes. `Writer.symbols_roundtrip` reads the emitted 16-bit words back,
including hidden bits, and recovers the supplied version indices in order.

## Connection to Rust

[The translator](../verification/dyn_writer.py) reads dev MIR from Rust
1.100.0. It projects the record constructors, field sources, terminal
branches, size arithmetic and write ranges. The ABI record order and
widths come from the C-layout declarations in `bald-elf-abi`. The input
field positions come from `bald-layout-types`. A fingerprint checks the
reviewed control flow and the remaining data transfers, including loop
backedges, range checks and conversions. The result must match
[the generated Lean program](../verification/DynWriterMir.lean).

The proof trusts the translation, the compiler, slice traversal, the
integer-offset getters, the section lookup contract and little-endian
POD copies. Enumeration starting at zero and incrementing by one makes
the last-element test equivalent to checking that the tail is empty.
The theorem models normal successful emission of each supplied section.
The caller must supply disjoint reservations and representable counts,
sizes and fields for an ABI interpretation. The mathematical octet
encoder retains only the low bits for out-of-range arguments. There is
no claim of transactional rollback when a later section fails. This
proof starts from the supplied layout records. It does not establish
that arbitrary version scripts yield the intended records.

## Tests

* [The assignment probes](../crates/bald-layout-dyn-strings/src/versions.rs)
  call the production definition builder and node selection for GNU
  and LLD scripts with explicit default, hidden, empty and unmatched
  bindings. The interning probe covers all 4,096 length-four histories
  with two providers, two names and both strengths, checking each
  prefix against first-occurrence order and accumulated strong uses.
  Starting at index 32764 exercises the highest legal assignment.
  Seven independent count checks include 32768 and 32769.
* [The native writer test](../crates/bald-output-dyn-meta/tests/version_writer.rs)
  emits six entire buffers, including guard bytes around the tables,
  multiple auxiliary counts, high-bit fields and empty chains.
  [Lean replay](../verification/DynWriterReplay.lean) supplies all
  expected bytes. Sixteen one-byte-short section reservations must fail
  without modifying the failed section or its suffix.
* Eleven MIR mutations must each change the projection and fail the
  fingerprint. In a separate run, regenerating Lean from three mutants
  without the fingerprint also broke the corresponding copy proofs.
  These changed the Vernaux flags source to the index, shortened a
  parent next link to four bytes and reversed the terminal Verdef branch.

With `RelrCodec` and `RelrStore` built on `LEAN_PATH`, reproduce with

```sh
cargo test --locked -p bald-layout-dyn-strings --lib version_probe
cargo rustc --locked --lib -p bald-output-dyn-meta -- --emit="mir=$LEAN_PATH/dyn-writer.mir"
(cd verification && lean -DwarningAsError=true -o "$LEAN_PATH/DynWriterMir.olean" DynWriterMir.lean &&
 lean -DwarningAsError=true -o "$LEAN_PATH/DynWriter.olean" DynWriter.lean)
python3 verification/dyn_writer.py --mir "$LEAN_PATH/dyn-writer.mir" --check --native
```

## Replacement encoder

[Requirements::encode](../crates/bald-elf-replace-dynsym/src/imports.rs)
appends the version-need records to a vector. It narrows the library
count to 32 bits and each auxiliary count to 16 bits.
[DynEncodeRefines](../verification/aeneas/DynEncodeRefines.lean) proves
the actual Aeneas translation returns the specified bytes and count when
each non-final next offset and the output vector fit. The proof covers
integer casts, array iteration, both enumerators and all byte appends.
The unused permanent-index set is an arbitrary list of entries.

[Encode.equivalent](../verification/DynEncode.lean) proves the same
Verneed and Vernaux bytes as the full writer specification for arbitrary
finite ordered lists. It includes the low-bit semantics of integer casts.
`Encode.readback` proves equality with bytes read after the full writer's
actual sequence of modeled section stores. This comparison supplies both
writers with the same ordered records and string offsets. Two independent
layouts can use different offsets, orders and indices.

`Encode.representable` rules out count truncation and next-link overflow
when each library has at least one requirement and the flattened indices
are distinct and below 32768. It derives the length bounds from the
index space. The general modular equations concern normal returns and
do not predict panics on malformed inputs. The compiler, Charon,
Aeneas, standard library models and allocation success are trusted.

Run [the Aeneas checks](aeneas.md). The standalone proof driver also runs
[dyn_requirements.py](../verification/dyn_requirements.py). It compares
a compiled probe with Lean on a hidden index, index reuse, new versions,
provider retention, weak flags, the allocation boundary and 65536 libraries.
All 19 Rust mutations must compile, return normally and disagree with Lean.
