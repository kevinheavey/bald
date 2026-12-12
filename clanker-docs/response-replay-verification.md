# Response-file verification

A response file can supply a whole link command line. Losing an empty operand,
splitting a quoted path, or consuming the first byte of the next word can
change which option receives which value. Bald's reproducer writes a response
file, and the loader reads one using GNU, LLVM POSIX, or Windows quoting.

## What Kani checks

The contract starts with the native bytes of each argument after the
reproducer has rewritten paths and switches. Each argument can be empty or
contain any non-NUL byte. The encoded command line must fit in memory.

The production writer and both the UTF-8 and native-byte readers call the
transitions in `crates/bald-response-bytes/src/quoting.rs`. Proofs live in
its Kani-only `proofs` module. They check these induction steps:

- With the POSIX reader inside double quotes, appending one encoded byte emits
  exactly that byte, consumes precisely its encoding, and leaves the reader
  inside double quotes. This holds for either POSIX dialect and any lookahead.
- With the Windows reader inside quotes, the decoded prefix agrees with the
  original except for the writer's pending run of backslashes. Appending a
  slash extends that run. Appending another byte restores the entire pending
  run and the byte. Kani quantifies over the machine-sized run length,
  including odd and even lengths, subject to representable output size.
- Opening starts a fresh word. Closing restores any trailing slashes, emits
  no spurious quote, and leaves the newline as an unquoted boundary. The next
  word therefore starts in the initial state, including after an empty word.

By induction the transition contract composes across any number of bytes
and words. The proof of this statement relies on the production loops applying
the checked transition once per step. Four bounded harnesses connect the actual
loops through the canonical encoded bytes of an arbitrary one-byte argument
followed by an empty argument. One checks what both writers emit. Three check
the decoded words and exact boundary offsets in each dialect.

For manually written files, an independent POSIX transition table checks every
source byte, open-quote state, and lookahead. For Windows, zero and one slash
are checked separately. A further proof adds two slashes to any run and checks
the resulting output count, source consumption, and quote state. These checks
include syntax that Bald's writer would never generate.

A separate bounded proof adds a UTF-8 BOM to a two-byte payload with a symbolic
final byte. On the old loader this failed whenever an invalid byte selected the
native path. The first token acquired the BOM. The loader now strips the mark
before choosing the representation. A real ELF regression uses a response file
starting with `-r` followed by a non-UTF-8 input filename.

## Where the proof ends

Bald preserves an empty quoted argument in every dialect. LLVM 22's POSIX
tokenizer drops that word. Replaying empty operands in Bald therefore differs
from replaying them with that reference. Native filenames follow the host's argv
rules. The word-level theorem stops before nested `@` expansion, typed
native-path transport, option parsing, path rewriting and filesystem access.
The optimized scans, allocation, and storage of spans also have integration
coverage rather than an arbitrary-length whole-loader proof.

## Running the checks

```sh
python3 scripts/kani.py bald-response-bytes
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
chosen by `BALD_INCREMENTAL` or GCC's `-O2` in `COLLECT_GCC_OPTIONS` was not
recorded. A second pass therefore links ELF (and Wasm, when `bald-wasm` is
built) with and without `-g` and with those variables on the original link
only. It then runs the first line of `replay.txt` with none of them set. The
PE flavor is left out because `/INCREMENTAL` also changes the `/OPT` defaults,
so a layout chosen by the environment does not replay yet. Only the reference ELF replay removes
the archive's leading `--chroot .` for compatibility with GNU ld and older LLD.
