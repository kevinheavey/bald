# No `include!`; share code through crates

Decided by the user (2026-12-19): Bald does not use `include!` to share source
code. `scripts/check-include-macros.py` enforces it and runs with the other
pre-commit checks.

## Why

The `#[path]` ban (`scripts/check-path-attributes.py`) had no matching ban on
`include!`, so `include!` became the workaround. By the time the check was
added there were 420 uses in 288 files, in these forms:

- **Proof and library share a file.** `lib.rs` and `proofs.rs` both
  `include!("scatter.rs")`. The proofs module defines items with the same
  names first (for example `IndexedParallelIterator` as std's `Iterator`, or
  a smaller `vec!`), so the included code compiles against those instead of
  the real ones. The code being proved is therefore built differently from
  the code that ships, and nothing says so where it is defined.
- **Expression splices.** `let span = include!("span.rs");` and match arms
  such as `=> include!("deferred/count.rs")`. The included file is not valid
  Rust on its own, so neither rustfmt nor an IDE can read it as a unit.
- **Reaching into another crate.** `bald-wasm-types/src/partial.rs` includes
  `bald-wasm-tables/src/*.rs`, and test targets include `../src/driver.rs`.
  The other crate's private layout becomes an unstated API.
- **`verification/` probes** that paste crate sources into standalone proof
  crates.

Each of these hides which crate owns the code and skips the visibility and
dependency checks that crates and modules give.

## What to do instead

- Code that two places need goes in a crate, often a small one. Bald already
  splits work into many narrow crates, and `scripts/check-crate-size.py`
  pushes in the same direction.
- When a proof needs different dependencies than production, make the swap
  an interface the compiler checks. Don't rebuild the code against shadowed
  names. Most of these proofs swap types (a scheduler such as `Par`, or
  `Vec`), and `kani::stub` can't do that because it only replaces functions.
  Make the code generic over a scheduler trait instead: production passes
  `bald_par::Par`, and the proof passes a scheduler that picks the chunking
  and order adversarially (see the three-chunk, reversible `Par` in
  `bald-bucket-sort/src/proofs.rs`). For the small, fixed-capacity `Vec`
  models, first check whether Kani can handle std `Vec` within the proof's
  bounds; keep a model only if measurement shows it's needed, and pass it as
  an explicit type.
- A test that needs internals belongs in that crate's unit tests, or the code
  it needs becomes public API in a crate the test can depend on.
- An expression fragment becomes a function.

## What is allowed

Only `include!(concat!(env!("OUT_DIR"), "/name.rs"))`, which is the standard
way to use code a build script generated. Prefer no build script at all (see
"Tables built at compile time" below). `include_str!` and `include_bytes!`
of data files (linker scripts, option grammars) are outside this rule.

## The baseline

`scripts/include-macro-baseline.txt` lists, per file, how many uses predate
the check. The check fails when a file has more uses than its count (a file
that isn't listed counts as zero), and also when a file has fewer. In that
case run `scripts/check-include-macros.py --update`, which only lowers counts
and drops files, and commit the smaller baseline. The goal is an empty
baseline. Start with the uses that cross crate boundaries.

## Kani proofs built with `include!` were deleted

Kani work had stopped, so on 2026-12-19 the user chose to delete every proof
that reached production code through `include!` instead of rebuilding it
behind interfaces. That removed 213 uses and 234 harnesses (86 crates have no
Kani proofs left; see the accounting note in `kani-roadmap.md`). Each file
that had been shared only with a deleted proof was pasted back into its one
remaining user, which removed another 115 uses. After that, 93 uses remain in
69 files. A third of them (24 uses) are in `verification/` probes; the rest
are unit and integration tests reaching into `src/`, and production files
split into fragments. Git history keeps the deleted proofs if Kani work
resumes.

## Tests kept outside `src/` by `include!`

Many `mod tests { include!("../tests/unit/x.rs") }` wrappers kept unit tests
and Kani proofs out of `src/`, which is all that
`scripts/check-crate-size.py` counts. They were evading the 1,000-line limit.
Turning them into real modules took 22 crates over it. The user chose to
split those crates rather than exempt tests from the count, and to delete the
Kani proofs in them (see the accounting note in `kani-roadmap.md`). That
added 19 small crates, and the baseline fell to 58 uses in 42 files. When a
crate's tests can't stay in its `src/` because of the limit, split the crate.
Don't move the tests to `tests/` behind `include!`, and don't widen visibility
only so that integration tests can reach private items.

## The last uses

The rest went on 2026-12-19 too, and the baseline is now empty. How each
kind was handled:

- **Shared with a Loom model.** `bald-output-populate` keeps its model in
  `src/control/loom_model.rs` under `cfg(all(test, loom))`, and switches its
  primitives in `src/loom_sync.rs`. The jobserver's token loop moved to
  `bald-jobserver-tokens`, behind a `Jobserver` trait that its Loom test
  implements. Run them with
  `CARGO_TARGET_DIR=target/loom RUSTFLAGS="--cfg loom" cargo test -p CRATE`
  (`cfg(loom)` is in the workspace's check-cfg list).
- **Tests that included `src/`.** They became `#[cfg(test)]` modules, or the
  code moved to a crate that the test can depend on (`bald-gc-closure`,
  `bald-args-parse-pe`, `bald-test-support-dyn-info`, and
  `bald_llvm_yaml::walk`).
- **`verification/` probes.** A probe links the crate as an `--extern`
  (through `link_probe.build_probe`) and uses its public items. Where a
  driver needs to change production code, it copies the source by markers
  and declares it with `mod`, as `relr_native.py` does for `in_place`.
  `bald-elf-replace-dynsym`'s `imports` module became public so the
  incremental probe could use it. The GC observer reads `GcPre` and the ring
  table through public accessors instead of `GcGraphView`'s private fields.

Aeneas pins items by path and MIR: see `verification/aeneas/control/*.txt`
and `control.sha256`. Moving `Requirements::encode`, `in_place` or
`select_live_inputs` to another crate or module, or changing their bodies,
breaks `scripts/check-aeneas.sh` and the Lean proofs, so check those lists
before you move anything. `in_place` stayed in `bald-elf-replace-tables/src/lib.rs`
and the dynsym `imports` module stayed where it was for this reason. Aeneas
isn't installed in the cloud sessions, so `.github/workflows/aeneas.yml` is
the only place it runs.

## Tables built at compile time, not by build scripts

On 2026-12-19 the user chose to drop build scripts where `const` code can do
the same job. Four had read a text table and written packed Rust data:
`bald-msvc-syntax`, `bald-itanium-demangle-ast`, `bald-pe-auto-export` and
`bald-riscv-isa-implications`. Each now keeps the table as a Rust list in
`src/` and builds the packed form in `const` blocks: one name string plus
integer spans, so the tables need no load-time relocations (a `&[&str]`
table needs one per name in a PIE, and a `match` returning `&'static str`
compiles to such a table). The tables were byte-identical to the build
scripts' output. A PIE linking all four had the same 1,254 relocations and
the same `.text` size as before. `bald-demangle-tables`, the build scripts'
helper, was deleted.

Give each output its own by-value `const` (`const SPANS: [..] = PACKED.1;`
then `&SPANS`). A reference into a larger const (`&PACKED.1`) puts the whole
tuple, scratch arrays included, into `.rodata` once per reference. Doing
that grew the test binary's `.rodata` by about 39 KB.

Still generated by build scripts:

- `bald-lto-built` compiles the LLVM LTO helper with `llvm-config` and a C++
  compiler. It needs a build script.
- `bald-args-spelling` generates `matches!` patterns from about 800 option
  names, which a test collects by scanning the parsers' sources. `const`
  code can't produce patterns. The alternatives are a sorted table with
  binary search, which changes the lookup, or committing the patterns as
  Rust source. Committing them would take the crate over the size limit.
- `bald-driver-options` builds a double-array trie from about 900 lines of
  option lists, and generates named `macho_arity` constants. Building the
  trie in `const` code is possible but large, and the crate is already at
  999 lines.
