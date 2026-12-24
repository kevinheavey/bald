# Rust crate corpus

`scripts/rust-corpus` compiles popular crates once and replays their links with any
Bald (see its `README.md`). This records the runs of 2026-12-24 on x86-64 Linux with
Rust 1.100.0, whose default linker is LLD 23.1.5.

## Results

The corpus pins 338 crates and 834 units (a crate in one mode). So far 442 units are
recorded, and Bald at `0f188f7d` did this with them:

| | |
| --- | --- |
| Links | 3,389, all as the reference linker's |
| Programs run | 4,982 |
| Tests in them | 59,028, all with the same outcome |
| Relinks after edits | 1,606 in 25 programs, each equal to a full link |

Bald re-placed the changed objects in 635 of these relinks and patched 13 in place. In
507 nothing had changed, and 451 were full links, 113 of them because there was no cache yet.
The relinks take every change from one to another of a program and three edits of it.

35 units were also replayed with `--icf=all`, `--emit-relocs`, `-z pack-relative-relocs`
and `--compress-debug-sections=zstd` added to each link of both linkers.

No link, test, unwind record, dynamic symbol or relocated address differed in a way
that is a fault in Bald. Tests that fail do so with the reference linker too: they need
the network, Cargo or files that crates.io's archives leave out.

The comparison itself was tested by corrupting the address field of 120 calls and
`lea`s in one of Bald's files, one at a time: `contents.py` reported 104, and 36
of 40 corrupted exception tables.

## Time

On 4 cores:

| | |
| --- | --- |
| Compiling and recording the 442 units, once | 5.3 hours, with other work on the machine |
| First test, with the reference linker's part | 23 minutes for 391 units, likewise |
| Testing a later Bald | 4 minutes |

A later Bald costs least where it writes the same bytes as an earlier one, since verdicts
are kept by the hash of a file. The Balds here were a few commits apart, and all did.
What a replay needs of the store takes about 2.5 GB.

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
- With `--icf=all`, `addr2line` names another one of the functions folded into one.

## Limits

- Only x86-64 Linux. Other targets need a base system of their own and an emulator.
- Crates' archives often lack test data, so some crates' tests do not compile.
- `contents.py` does not compare functions whose name several files define, and
  takes an address of a constant without a symbol for right if its first byte is.
- Debug information is only compared through `addr2line`.
