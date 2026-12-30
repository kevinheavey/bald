# Hand-off, 30 December 2026

Where the work stood when it was put down. This is a snapshot, not a rule: the code,
`check.py` and `crates.txt` are right where this disagrees. Decisions and their reasons
are in `DESIGN.md`.

## State

Of the 546 crates in `crates.txt`, at commit `e6c2960f44`:

| Result | Crates | Tests that agree |
|---|---|---|
| pass | 211 | 1,031 |
| uncalled | 195 | 503 |
| partial | 39 | 247 of 389 |
| no tests, but builds | 101 | |

No test that ran differs from Rust. All fixtures pass, and so do the probes for seeds 1 to 3,
but for the first of the known differences below. In 23 crates Blood rejects a function that no
test reaches.

A crate `passes` if all of it translates, Blood builds it, and each of its tests has the
same outcome in both languages. `uncalled` is the same, but for functions that only other
crates call. In a `partial` crate some functions are refused; the tests that don't reach
them agree.

Of the 1,418 Bald crates outside `crates.txt` at the last survey, 112 translated without a
refusal, and Blood rejected some of those. `crates.txt` has the crates that are worth
checking for each change.

## Run it

Needs Blood 0.0.25 on the `PATH` and the Rust of `rust-toolchain.toml`.

    cargo build --release
    ./check.py --stage bald-coff-archive        # one crate
    ./check.py --stage $(cat crates.txt)        # all, 25 to 45 minutes on 4 cores
    ./fixtures.py                               # about 3 minutes
    ./probes.py --seeds 1-2                     # about 5 minutes
    ./mutants.py --count 10 CRATE               # for a crate that newly passes

`probes.py` ends with 1 because of one known difference: see "Known differences".

After a merge, run the fixtures: several times git joined two changes without a conflict,
but wrongly.

## Known differences

The first two are loud, the third only costs time. Only the last changes what a program does
without saying so; no wrong result besides it is known.

- `zip` of lists of unequal lengths, read from the back, stops the program (`iterators`
  seeds 2 and 3). Refusing it would be better.
- If a temporary file or folder can't be made, the program stops where Rust gives an `Err`.
- Items that own a list of references are copied when they are taken in turn with another
  iterator. That costs time, and changes no result.
- If the first of two caught jobs panics, the second does not run (`caught.rs`).

The last rounds of probes found eleven kinds of silent wrong results, all fixed or refused
now. Most were where a value is put back into its place or a comparison is replaced. So the
first thing to do is to write aimed probes for `freed.rs`, `open_enums.rs` and
`own_order.rs`, which have none. `whole_lists.rs`, `raw_entries.rs` and `released.rs` are
as new.

## Next

What stops the most untested crates (crates it touches, as of the survey):

| Cause | Crates | |
|---|---|---|
| `MmapRaw` | 94 | raw memory, out of scope |
| `Arc<Source>`, bald-dso-definitions `lib.rs:368` | 83 | raw memory |
| `TwinIndex` in a cell that is filled once, bald-par `lib.rs:397` | 67 | Blood's cells hold no views |
| `str::as_ptr` in bald-input-origin | 57 | the address is the result |
| `Weak<OutputTransaction>` | 40 | an `Arc` has no count of its owners here |
| bald-script-parse `lib.rs:131` | 37 | see below |
| `*mut u8` in bald-parallel-write | 35 | raw memory |

Smaller, and thought possible:

- The lock of `Vec<thin_outputs::Original>`, bald-par `lib.rs:610`: wasm-emit, wasm-image,
  wasm-gc-roots, archive-prefetch.
- A closure returned inside an `Option`: build-id-ledger:169, args-remap:45 and :143.
- `slice::Iter` in an `Option` variable: dso-definitions:699.
- `Cow<str>` and `Cow<[u8]>` as hash keys: wasm-replace-selection, resolve-group-passes.
- `HashMap::remove` on tables with references (resolve-types:920); `HashTable::iter_mut`
  where no order shows (wasm-names:147).
- An entry that is kept in a variable and used in both arms of an `if`: macho-rel-support
  `eh_frame.rs:97`.
- The length of a `skip` and `map` behind `impl ExactSizeIterator`: pe-icf-candidates:111.
- pe-resources-read keeps an iterator and closures in a struct; `kept_iters.rs` may do.
- `DirBuilder`, `CString::new`, `fs::read_link`, `NamedTempFile::persist`, `JoinHandle`,
  `CommandArgs`, `Path::try_exists`, `Builder::make_in`.
- macho-incr-image `overlay.rs:55`; reloc-records `lib.rs:11`; pe-placements, an own
  `Iterator::next` whose result is kept.
- `&mut` fields in enum variants: coff-archive:322 (6 crates).
- The sort of `&mut` specs from the values of a hash map, script-parse:131 (about 20
  crates). It needs a proof that the ranks are unique, or a stop on equal ones.
- `and_then` on the `Option<&mut Vec<u64>>` of `get_mut`: macho-incr-slots `local.rs:78`.
- A lazy static whose function reads another one: fixture `lazy_statics`, `most`.
- output-build-id: a match on a `[u8; 16]` behind a reference, which Blood rejects.
- A value taken out on the right of `||` is put back out of scope. Blood rejects that, but
  the translator should refuse it itself.

Translated, but Blood rejects the result:

- validate-bitcode `Bits::blob` and `functions`: a view of a field of a struct that
  changes later.
- script-spec-index `finish`, macho-rel `hide_unexported`, macho-rel-rewrite `plan`:
  references kept in a map or list.
- macho-rel-debug `apple::merge`, macho-sans-debug `unit_source_path`: no text view of bytes.
- pe-resources `name_level`: `std.BTreeMap` lends no key.
- pe-incr-select `hold`: `UseUninit`. Probably a bug in Blood, but no small program shows it.
- pe-incr-metadata `fixed.rs:7` and `guard.rs:20`.
- cache-path-policy `read_cold`, pe-manifest-merge `merge_into`: nobody has looked at these.
- test-support-python `steps`, `cases` and `Case::all`.

## Can't be done, or not faithfully

- Raw memory: `MmapRaw`, `NonNull`, `UnsafeCell`, `MaybeUninit`, `UninitVec`, and images
  that several threads write (output-content, output-code-fill, macho-finish-relocate,
  pdb-symbol-indexes, elf-crel, reloc-records, pe-incr-export-patch).
- What shows the order of a hash table: archive-extract:447, script-parse-state:125, and
  `Debug` of a `HashSet`. Or the order of threads: icf-types.
- `Vec::capacity`, identity by address, `slice::as_ptr`, `RandomState::new`.
- Whether code runs in a thread pool: output-compare-policy:18, pdb-source-names:45.
- The payload of a panic: 2 of the 3 tests of bald-join. A panic ends a Blood program.
- `Weak` from `downgrade`, and the count of an `Arc`'s owners. A wait with a lock that threads share, as Blood has no
  condition variable.
- wasm-instructions needs `wasmparser`.
- A function that returns `&'static [T]` in some forms (args-parse-pe): Blood takes the view
  for one that escapes.

## Branches

Everything that was checked is in `claude/rust-to-blood`. The branches
`claude/rust-to-blood-*` of the nine parallel sessions hold nothing more, except:

- `claude/rust-to-blood-dyn` has one commit more, `75075fccd7`: a text of its own for a
  variable that gets checked text later, for script-parse-expr. It does not work yet: Blood
  rejects its fixture, `some_ways`. The place to look is `takes_checked` in `fields.rs`.

## In Bald

`crates/bald-args-spelling/src/parsed-options.txt` is out of date: six options are
missing. That crate's own test rewrites it, so look at `git status` after running it.
