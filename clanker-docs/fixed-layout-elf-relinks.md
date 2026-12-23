# Fixed-layout x86-64 ELF relinks

The invariant under test is that a successful in-place edit produces the cold
image and leaves enough correct cache state to make the next edit. A refused
patch must leave the starting image and cache available to the fallback. The
checks start with a matching image and cache, keep section sizes and placements
fixed, and exercise changes to both ordinary bytes and relocation dependencies.

## From the old object to the next cache

The finite model enumerates 16 relocatable ELF objects. Four independent bits
select a code immediate, a data literal, a symbol value and a RELA addend.
The text contains a PC-relative call. The data contains two absolute 64-bit
references to the same symbol with different addends. The model calculates
their relocated values directly from the x86-64 formulas.

Every old object transitions to every new object in both ordinary cache mode
and reserved-layout incremental mode. For each of the 512 transitions the
test opens a sealed one-object cache, calls the production loose-object patch
builder, and submits the result to the file-backed output writer. An accepted
patch also writes the note, entry and section fields and reseals the notes.
The test compares the **entire image and cache file** with independently
relocated bytes and a fresh cache recording. The fresh recording uses the
production wire encoder and recomputes the checksums from scratch.

For these objects, preserving the symbol value and addend must admit the
patch (128 transitions). Changing either must refuse it at this stage
(384 transitions). The model supplies no separate binding repair. It checks
the old bytes in full on refusal.
The equality after an accepted edit is precisely the starting condition for
the next transition, so the check covers any sequence of accepted edits within
this finite family. The model fixes the generation, command, placements and
output identity. The CLI check below exercises real output identity and fallback.

## Symbolic obligations

[A Lean proof](../verification/aeneas/CompareGaps.lean) covers the production
section comparator for contributions of any length and any ordered relocation
fields. A contribution is unchanged exactly if every byte outside the fields
is the same. Changed gaps are listed only for data with more than one field
and at most eight changed gaps. Otherwise the section is reported as changed.

For a fixed-position `R_X86_64_64` record, the old and new symbol indices
range independently over all 32-bit indices, and the old and new signed
addends range over all 64-bit values. The production scalar comparison must
report exactly one pending binding check when either dependency changes.

The publication harnesses exercise both outcomes of that check. A pending
binding check must cause the production validator to refuse the plan before
loader validation. The accepted-case proof starts at the typed window passed
to the serial writer. The 512-transition file test checks how production
admission constructs that window. With stable binding and layout, the writer
preserves the relocated value `S + A` and copies the new body. Both the
symbol address and the addend range over their full widths. The 12-byte contribution can occupy any of five
placements in a 16-byte image. A symbolic byte index checks the complete new
image, including its surroundings, against a cold write. A second index checks
all 256 bytes of a cache projection against the expected field stores. Hashes
and checksums are opaque values in this proof. The finite model above computes
and authenticates them using the production formats. In the refusal harness,
backtrace capture is disabled and entering the loader check fails the proof.

## Through the linker executable

The Linux x86-64 test enumerates eight combinations of code bytes, data bytes
and a weak or strong binding. A second input stays untouched and calls through
a data pointer to the winning definition. Each variant has a cache-disabled
link as an oracle. Linux executes that oracle and checks its exit status.

The test traverses all 64 directed transitions using one cache and output
path. It compares each of the 128 linked executables byte for byte, including
its SHA-1 build ID. Reinstalling identical input must take the null route.
Changed body bytes with the same binding must take the patch route. A changed binding must leave the patch route and cannot take a
null hit. The next body edit must patch again. The traversal checks one seed,
48 patches, 16 null links and 63 binding-change fallbacks.

## Runtime cost

With Rust 1.100.0 and the same release profile, the x86-64 Linux linker from
main at `cadff42e62` and the verification branch were byte-identical (SHA-256
`606de5fc1cea03f0e1fbfa563146f6d66601be5c85d8d3683096f8f9f2923234`).

The paired whole-link benchmark pinned one thread to one CPU, with 32 objects,
1,024 body bytes and 128 relocations per object, reserved layout and a 40 ms
settling delay before each seed. Each binary ran 64 warm links per case.
The runner also checked the complete output against a cache-disabled link in
every round.

| Warm edit | Main median | Branch median | Paired branch/main wall ratio (95% bootstrap interval) | Route count on each build |
| --- | ---: | ---: | ---: | --- |
| No edit | 2.191 ms | 2.187 ms | 0.9978 (0.9774–1.0143) | 64 null |
| One object | 2.485 ms | 2.448 ms | 0.9935 (0.9774–1.0015) | 64 patch |
| All objects | 2.820 ms | 2.809 ms | 0.9930 (0.9874–0.9980) | 64 patch |

Ratios are medians of within-round ratios. The intervals resample the 64
paired ratios 10,000 times per case. With identical binaries the observed
timing differences measure run-to-run variation.

## Reproduction

Use the pinned Rust toolchain, Kani 0.68.0 and a built checkout of the [Aeneas
fork](aeneas.md) in `$AENEAS`. The executable check requires
x86-64 Linux, GCC and an executable temporary directory.

```sh
python3 scripts/check-crates-aeneas.py "$AENEAS" input-patch-compare
python3 scripts/kani.py bald-fast-relink-commit
cargo test --locked -p bald-fast-relink-commit --lib every_transition
cargo test --locked -p bald --test incremental_relinks fixed_layout_edits_match_fresh_links
```

To repeat the timing comparison, supply release linkers built with the same
toolchain and flags, a new working directory and a CPU available to the runner.

```sh
python3 scripts/bench-relink-vs-cold.py --baseline "$MAIN_BALD" --bald "$BRANCH_BALD" \
  --work "$BENCH_DIR" --json "$REPORT" --cpu "$CPU" --threads 1 --incremental \
  --rounds 64 --objects 32 --bytes 1024 --relocations 128 --settle-ms 40 \
  --case null --case body-one --case body-all
```

Resizing, relaxation, dynamic linking, concurrent writers, crash recovery and
hash collisions are outside this claim.
