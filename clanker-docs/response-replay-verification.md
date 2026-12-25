# Response-file verification

A response file can supply a whole link command line. Losing an empty operand,
splitting a quoted path, or consuming the first byte of the next word can
change which option receives which value. Bald's reproducer writes a response
file, and the loader reads one using GNU, LLVM POSIX, or Windows quoting.

## What is proved

The contract starts with the native bytes of each argument after the
reproducer has rewritten paths and switches. Each argument can be empty or
hold any bytes, and has to fit in memory with its quotes and escapes.
The theorems are about the shipped functions of
`crates/bald-response-bytes`, with and without overflow checks. Kani had
checked single steps, and the loops on arguments of one byte.

- [ResponseWords](../verification/aeneas/ResponseWords.lean) states each grammar
  as a function on lists of bytes: `posixText` for GNU and LLVM POSIX quoting,
  `windowsText` for Windows. `posix_loop` and `windows_loop` say that the shipped
  loops give their text and stop where they do, for any bytes, including syntax that
  Bald's writer never makes.
- [ResponseFiles](../verification/aeneas/ResponseFiles.lean): `write_exact` says
  what the writer appends. `written_word_reads_back` says that every reader returns the
  argument from it, whatever follows, and stops at the line feed. The next word
  therefore starts afresh, also after an empty one.
- [ResponseQuoted](../verification/aeneas/ResponseQuoted.lean): the loader scans
  a word up to its first quote and finishes it from there. `quoted_word_exact` says
  that this gives the text and the end that the whole decoder gives, also when the
  text is borrowed from the input.
- [ResponseSplit](../verification/aeneas/ResponseSplit.lean): the loader splits a whole POSIX
  file with `posix_words`. `posix_words_exact` gives its words, for a file of at most half the address space.
  [ResponseReference](../verification/aeneas/ResponseReference.lean) shows in `reads_reference` that they are the words
  of `splitGnu`, with which the reference linker reads response files like GNU ld 2.44.
- [ResponseMark](../verification/aeneas/ResponseMark.lean): a file with a UTF-8 byte
  order mark is read as the file without it, whether it is text or native bytes. The old
  loader put the mark into the first argument when it took the native path. A real ELF
  regression uses a response file starting with `-r` followed by a non-UTF-8 input
  filename.

## Where the proof ends

Bald preserves an empty quoted argument in every dialect. LLVM 22's POSIX
tokenizer drops that word. Replaying empty operands in Bald therefore differs
from replaying them with that reference. Native filenames follow the host's argv
rules. The word-level theorem stops before nested `@` expansion, typed
native-path transport, option parsing, path rewriting and filesystem access.
The scan of a Windows file up to the first quote and the storage of spans have
integration coverage rather than a proof of the whole loader.

## Running the checks

```sh
scripts/check-crates-aeneas.py --format args ~/aeneas response-bytes
cargo test -p bald-response-bytes -p bald-response -p bald-reproduce
cargo build -p bald-elf -p bald-pe
python3 scripts/verify-response-replay.py target/debug
```

The loader test reads nested files through `Arguments::load`, snapshots the
expanded argv, and checks each original argument after restoring it. It covers
every string through length three over twelve syntax and ordinary bytes, long
backslash runs, and native Unix filenames. It supplies conflicting modes and, on the Unix-style
drivers, an output filename spelled like another mode switch. It exercises the
GNU ELF, LLVM ELF, Mach-O, Wasm, and PE driver names. Existing tests also cover the
GNU NUL cutoff and UTF-16 decoding.

The last command runs on Linux with Clang, GNU ld, ld.lld, and lld-link on PATH.
It captures real ELF and PE links, removes the original object, and compares
each replay byte-for-byte against the same linker's direct output. Incremental
layout is disabled for comparability. Pinning it hid two reproducer bugs: a
replay under `--chroot .` skipped the debug-information probe, and a layout
chosen by `BALD_INCREMENTAL` or GCC's options in `COLLECT_GCC_OPTIONS` was not
recorded. A second pass therefore links ELF (and Wasm, when `bald-wasm` is
built) with and without `-g` and with those variables on the original link
only. It then runs the first line of `replay.txt` with none of them set. The
PE flavor is left out because `/INCREMENTAL` also changes the `/OPT` defaults,
so a layout chosen by the environment does not replay yet. Only the reference ELF replay removes
the archive's leading `--chroot .` for compatibility with GNU ld and older LLD.
