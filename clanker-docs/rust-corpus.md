# Rust crate corpus

`scripts/rust-corpus` compiles popular crates once and replays their links with any
Bald (see its `README.md`). This records runs of 2026-12-24 and 2026-12-25 on x86-64 Linux with
Rust 1.100.0, whose default linker is LLD 23.1.5.

The recorded links are published in the `rust/` directory of the
[Gentoo linker corpus's dataset](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/main/rust),
so `corpus.py fetch` and `corpus.py test` need no compiling.
The first revision, of 2026-12-25, has 765 units in 11.4 GB. The second one, of 2026-12-26, which is pinned, has all 834 in 18.3 GB. The source packages of its base system are in
[another dataset](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/main/rust).

Before the upload, all objects were searched for tokens, private keys and paths of the machine
that recorded them, and the compiled files, records and tables for email addresses. What there is comes
from the published crates. A new revision needs the same check.

## Results

The corpus pins 338 crates and 834 units (a crate in one mode), all of them recorded.
Bald at `408c05f2` did this with them:

| | |
| --- | --- |
| Links | 15,004, all as the reference linker's |
| Programs run | 18,135 |
| Tests in them | 131,071. None differed in every one of up to ten more runs |
| Relinks after edits | 1,606 in 25 programs, each equal to a full link |

An empty store that `fetch` had filled from the first revision gave the same as the store that recorded it.

The relinks take every change from one to another of a program and three edits of it. How many
were full links depends on the checks that keep a patch from loading other archive members, or
the same ones in another order, than a full link:

| Bald | Re-placed | Patched in place | Nothing to do | Full link |
| --- | --- | --- | --- | --- |
| `0f188f7d` | 635 | 13 | 507 | 451 |
| `cd9a8b0485`, with new checks after wrong patches elsewhere | 543 | 11 | 507 | 545 |
| With the two changes below | 648 | 11 | 507 | 440 |

113 of the full links are the first ones, which have no cache yet. Two changes lowered
the number of the others:

- An edit makes rustc move functions to a new codegen unit of a library, while unused code
  still asks for them. A full link loads that new member, and now the relink does so too
  (`asked_afresh` in `bald-elf-replace-demand`).
- Members with constructors that an unchanged input surely asks for when the link comes to
  their archives keep their order (`bald-elf-replace-settled-order`).

99 units were also replayed with `--icf=all`, `--emit-relocs`, `-z pack-relative-relocs`
and `--compress-debug-sections=zstd` added to each link of both linkers.

No link, test, unwind record, dynamic symbol or relocated address differed in a way
that is a fault in Bald. Tests that fail do so with the reference linker too: they need
the network, Cargo or files that crates.io's archives leave out.

The comparison itself was tested by corrupting the address field of 120 calls and
`lea`s in one of Bald's files, one at a time: `contents.py` reported 104, and 36
of 40 corrupted exception tables. On another file it reported 89 of 120 and 24 of 40.

## Time

On 4 cores, with other work on the machine:

| | |
| --- | --- |
| Compiling and recording the 834 units, once | 18 hours |
| `fetch` of all of them from a local directory | 66 seconds |
| First test in a store, 765 units | 67 minutes |
| Testing a later Bald that writes the same bytes, 442 units | 4 minutes |
| The relinks of 25 programs with a new Bald | 15 minutes |

A later Bald costs least where it writes the same bytes as an earlier one, since verdicts
are kept by the hash of a file. The Balds here were a few commits apart, and all did.
What a replay needs of the store takes 11 GB, and `RUST_CORPUS_HOT_GB` more.

## Differences that are not faults

The scripts accept these:

- Bald marks static programs with indirect functions `ELFOSABI_GNU`, as GNU ld does.
- Bald makes a plain `R_X86_64_GOTPCREL` load or call direct. LLD does so only
  for `GOTPCRELX` (see [compatibility.md](compatibility.md)).
- LLD keeps `rust_eh_personality`, and all that it calls, in Rust libraries in which no
  kept function needs it. Bald drops it, which saves most of a small library.
- LLD also keeps the exception tables of functions that it drops. A program can then need
  `libstdc++` for the type of a `catch` that it no longer has (seen in the `zmq` crate).
- In static glibc programs, Bald keeps `__nptl_version` and a few unused pthread functions.
- GNU ld keeps more unused functions and imports, and in musl programs its
  `__do_init` misses the start of `.eh_frame` after it has merged records. That code
  does not run, since nothing defines `__register_frame_info`.
- Tests of terminal programs are often flaky. In 25 runs of `skim`'s `tiebreak` tests, 17 failed with LLD's
  file and 18 with Bald's, each time in other tests.
- With `--icf=all`, LLD folds functions that have the same code but other unwind records, such as the
  cold parts that only call `abort`, and keeps one of the records. Bald only folds those that unwind alike.
- With `--icf=all`, `addr2line` names another one of the functions folded into one.

## Limits

- Only x86-64 Linux. Other targets need a base system of their own and an emulator.
- Crates' archives often lack test data, so some crates' tests do not compile.
- `contents.py` does not compare functions whose name several files define, and
  takes an address of a constant without a symbol for right if its first byte is.
- Debug information is only compared through `addr2line`.
