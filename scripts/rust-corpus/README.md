# Rust crate corpus

Compiles popular crates once, keeps the inputs of every link, and from then on
links and tests them again with any Bald without running rustc. See
`clanker-docs/rust-corpus.md` for results.

```sh
scripts/rust-corpus/corpus.py fetch                      # once: download the recorded links
scripts/rust-corpus/corpus.py test --bald target/release/bald
```

`fetch` gets what others compiled from [`rust/` in the Gentoo linker corpus's
dataset](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/main/rust):
the links and their inputs, the reference linker's results, the root file system and the
toolchain. `fetch ripgrep --mode edit` gets one crate or mode. `corpus.py build` compiles
and records instead, which takes hours.

`test` is the command for a new Bald. It links every recorded program, compares
the files with the reference linker's, runs the crates' tests, and ends with
what changed since the last Bald. It exits with 1 if there is any problem.

## Setup

Needs x86-64 Linux, an ordinary user (it refuses root), Python 3.11 or newer,
and `bwrap`, `zstd`, `ldd` and `choom` on `PATH`. Nothing else of the host is
used: programs are compiled, linked and run in a root file system unpacked from
the pinned packages of `base.tsv`, with the pinned Rust toolchain. A copy of the
Bald under test takes the host's libc along, so it may come from any host.

A few hundred crates need about 40 GB while they are built. `RUST_CORPUS_TARGET_GB`
(20) limits the compiled dependencies and `RUST_CORPUS_HOT_GB` (8) the unpacked
inputs. `RUST_CORPUS_TEST_SECONDS` (120) limits each test program.

Everything is kept in `$RUST_CORPUS` (default `~/rust-corpus`):

| Directory | Contents | Can be deleted |
| --- | --- | --- |
| `cas` | Link inputs by SHA-256, compressed | No |
| `units` | For each crate and mode: the links, and how Cargo runs the tests | No |
| `dl`, `base` | Pinned downloads, and the root file system unpacked from them | Yes, if the servers or the dataset still have them |
| `refs` | What the reference linker's files looked like and did | Yes, costs one more run |
| `results`, `runs.jsonl` | One result for each linker, crate and mode | Yes, loses the history |
| `memo` | Verdicts by the hash of a linked file | Yes, costs time |
| `src`, `hot`, `work` | Unpacked sources and inputs, and compiled dependencies | Yes |

## Commands

- `pin NAME[@VERSION] --mode debug --mode release` adds a crate to
  `crates.toml` and its dependencies to `locks.txt`, or moves it to a new
  version. A crate that has to keep its own `Cargo.lock` needs `--own-lock`.
- `build [NAME...] [--mode MODE] [--shard 1/4]` does what is not done yet, crates
  with few dependencies first. It stops when less than 10 GB of disk are free
  (`--min-free-gb`). Two builds can run at once if they have different modes.
- `test --bald FILE [NAME...] [--mode MODE] [--shard 1/4] [--failed]` skips the
  units (a crate in one mode) that this Bald has done. A Bald is known by the
  hash of its file; `--label` gives it a name. `--keep DIR` copies both linkers'
  files where they differ. `--as ld.bfd` tests Bald's GNU ld behaviour with the same
  links; the facts then differ from LLD's where GNU ld's do, so look at the other
  problems. `--against lld` compares with LLD where the build used GNU ld, and
  `--bald lld` tests LLD itself, which shows what is not Bald's fault.
  `--with=--icf=all` adds an argument to every link of both linkers.
- `fetch [NAME...] [--mode MODE] [--shard 1/4]` downloads the units from the dataset's
  revision in `dataset.json`, and only the objects that the store lacks. Each is checked
  by its SHA-256. `--from DIR` reads a copy of the dataset's `rust/` directory.
  `--sources` adds the archives of all dependencies, so that `build` needs no other server.
- `publish DIR` writes the store's units to a directory in the dataset's form. Objects
  that the pinned revision has stay where they are, and new ones go to new packs, which are
  all that DIR then has. A unit whose crate or any dependency of it has no free
  licence is left out and listed. `--upload` adds the files to `rust/` in
  the dataset, which is public, and pins the new revision; commit `dataset.json` then. It
  needs `hf` (`huggingface_hub`) with a login. It never deletes, and changes only the index files
  there. `--base-sources` does the same for the source packages of
  `base.tsv`, which have a dataset of their own.
- `status` says what is built and what each run found.
- `export FILE` and `import FILE` move the store to another machine, or merge the
  parts that several machines built with `--shard`. The archive is not
  compressed, since its contents are.

## Modes

| Mode | Build |
| --- | --- |
| `debug`, `release` | Cargo's profiles, as the crate changes them |
| `edit` | `debug` with incremental compilation, then three edits of a source file: a branch that never runs, one that also needs a new function and data, and moved lines. Bald links them through its cache in an order that has every change from one to another. Each file is compared with a full link, and the tests run with the last |
| `lto`, `abort` | `release` with fat LTO, and with `panic=abort` and line tables |
| `split` | `debug` with unpacked split debug info |
| `musl`, `static` | Static PIE with musl and with glibc |
| `nopie` | `relocation-model=static` |
| `dylib` | `prefer-dynamic`, linked with the shared standard library |
| `bfd` | GNU ld instead of rustc's LLD |

In `crates.toml`, `modes` lists a crate's modes, `args` adds arguments to Cargo
(such as `--features`), `env` adds variables, and `timeout` limits each Cargo
command in seconds (default 2400).

## What is compared

- Whether the link succeeds, and its warnings.
- The file by itself, with `scripts/elf_verify.py`.
- What the loader and debuggers see: dynamic symbols, versions and relocations by
  name, libraries, thread-local storage, RELRO, notes, global symbols, and
  every function's unwind record. A digest of these is kept for the reference. If it
  differs, the reference links once more to show how. Where GNU ld is the
  reference, only the header, libraries, exports and thread-local storage are compared:
  it keeps more unused functions and imports than Bald and LLD. Functions that LLD
  keeps only for an unused `rust_eh_personality` may be missing.
- The bytes of every function and object that both files name (`contents.py`). Where they
  differ, both must hold an address of the same symbol, import, thread-local or constant.
  This finds a wrong address in code that no test runs. The exception tables of the
  functions are compared in the same way.
- The source lines that `addr2line` gives for 300 functions in up to two programs of
  each unit.
- Whether the loader finds all libraries and symbols of each program and
  loads each shared library. Static programs have no loader, so they only run.
- What each program prints for `--version` and `--help`.
- Each test of the crate's own test programs. What differs runs three more
  times with both linkers, and seven more if they still differ. It counts only if a test, or
  the exit status, was never the same with both.

Tests that need the network, Cargo or root fail with both linkers.

Raise `VERSION` in `compare.py` or `contents.py` with every change that could change a verdict.
Results of an earlier version count as missing.

## Safety

Crates are untrusted. `corpus.py` downloads and unpacks their archives by pinned
checksum. Their code only runs in a `bwrap` sandbox, as is true of the linkers,
which read files that this code made. The sandbox has no network, no
environment of the host, and read-only access to the root file system,
the toolchain and the store. It can write to the crate's scratch directories and to the
compiled dependencies that crates share. A crate could thus affect a later build in the
same mode, but not the store's earlier contents: these are checked against their hashes as they are added.
