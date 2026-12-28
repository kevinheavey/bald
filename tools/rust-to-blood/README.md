# rust-to-blood

Translates Bald's crates to [Blood](https://github.com/anomalyco/blood).
[DESIGN.md](DESIGN.md) explains how and why. It is not part of Bald's build.

```sh
blood --version                              # 0.0.25
./check.py bald-elf-relr                     # translate, build, compare all tests
./bench.py bald-elf-relr relr 8-dense,100    # same output? how fast?
./mutants.py bald-elf-relr                   # do broken crates fail alike?
./check.py $(./leaf_crates.py | cut -f1)     # every plain leaf crate
```

The output is in `out/CRATE`: `src/lib.blood` is the crate, `src/rs.blood`
the runtime and `src/main.blood` runs a test or benchmark by name. A construct
that is not supported is reported with its file and line, and the crate is not
done.

## Results

`check.py $(./leaf_crates.py | cut -f1)` covers the libraries without
dependencies, `unsafe`, raw pointers, `dyn`, threads or `&mut` fields. Of the
60 with tests, 41 are done and their 172 tests agree. Of the 51 with unit tests
in `src`, 37 are done. Every crate that translates also builds, and no test
that ran gave a different result. The other 19 are refused for:

| Cause | Crates |
|---|---|
| Files, paths, processes or the environment; in `aarch64-encoding` only in one test | `aarch64-encoding`, `available-memory`, `chroot`, `file-ranges`, `input-file-name`, `msvc-profile`, `pressure-stall`, `test-support-lto`, `test-support-python`, `validate-needed`, `wildcards` |
| `ptr::eq` in a test; in `wasm-memory-policy` also an array of values kept as an iterator | `wasm-memory-policy`, `wasm-room`, `wasm-unresolved` |
| A value that keeps a `&mut` or a view and is moved out of its place | `library-target`, `ragged-table` |
| `catch_unwind` in a test | `indexed-names` |
| Atomics and `loom` in a test | `jobserver-tokens` |
| A `HashSet` probed with another type | `macho-section-name` |

`mutants.py --count 150 --seed 11` on the done crates: 143 mutants that Rust
compiles, 76 of which fail a test, and the same verdicts in both languages.

Time compared with Rust's release build, median of 5 rounds with the same
output each time (one shared 4-core machine; single cases vary by 10% or more):

| Benchmark | Blood / Rust |
|---|---|
| `bald-elf-relr` `relr`, two shuffled cases | 0.85 and 0.86 |
| `bald-elf-relr` `relr`, eight sorted cases | 1.29 to 1.85 |
| `bald-elf-hash`, three benchmarks, six cases | 0.97 to 1.03 |
| `bald-binary-write` `leb`, four cases | 0.64 to 0.73 |
| `bald-ragged-table` `build`, `thin` and `unknown` | 0.48 and 0.42 |
| `bald-ragged-table` `build`, `skew` and `wide` | 1.20 and 2.05 |

The sorted `relr` cases measure `sort_unstable`: Blood's takes longer than Rust's
on input that is already in order.

The `thin` table is not built faster: glibc returns the freed table to the
system each time, and Rust needs the same time as Blood when told not to
(`glibc.malloc.trim_threshold` and `mmap_threshold`).

## Proposed changes to Bald

None is applied. Each would let a crate count as done:

- `bald-wasm-room`: let `custom_name` return the name's `Range<usize>`. Its test
  can then compare the range where it now compares addresses.
- `bald-indexed-names`: use `#[should_panic]` tests in place of `catch_unwind`.
- `bald-aarch64-encoding`, `bald-wildcards`: move the test that runs `llvm-mc`
  and the one that creates files to a crate for such tests.
- `bald-ragged-table`: `RaggedTable::iter_mut` keeps the rest of a `&mut` slice in
  `scan`. A method that calls a closure with each row needs no such value.
