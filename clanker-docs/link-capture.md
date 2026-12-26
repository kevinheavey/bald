# Replaying recorded links

[`bald-validate-capture`](../crates/bald-validate-capture/README.md) records one x86-64 ELF
link in a directory: the command, every file that the linker looked for and whether it was there, and the
output. `LinkReferenceCaptureMain` checks such a link later, without its original files.

```sh
scripts/build-link-checkers.sh DIRECTORY  # LinkReferenceCaptureMain
pin=$(link_snapshot run saved /path/to/ld.bfd ARGUMENT...)
LinkReferenceCaptureMain --replay-capture saved "$pin"
LinkReferenceCaptureMain --json --replay-capture third "$pin3" --after first "$pin1" --after second "$pin2"
```

The pin is the SHA-256 of the manifest. Keep it apart from the capture. With `--after`, the first capture is
the latest link and the others follow from oldest to newest. Each output is judged by its own
command and inputs. The first one that fails ends the run.

| Exit status | `status` in the JSON record | Meaning |
| --- | --- | --- |
| 0 | `verified` | Each output has the meaning of our own link of the same command |
| 1 | `contradiction` | The output is wrong |
| 2 | `unsupported` | We cannot link this command, or cannot compare the output. It may be right |
| 3 | `missing_or_invalid_evidence`, `usage` | The capture is damaged or incomplete, or the arguments are wrong |

## What is checked

1. The manifest has the digest of the pin, exactly the expected fields, and no environment variable that could
   change the link.
2. Every file in the capture has the digest that is its name, whether the link needs it or not.
   Two lookups of one path have the same result.
3. The Lean linker reads the command and plans the link. It sees the recorded files only. If it
   looks for anything else, the capture is incomplete.
4. The output passes [the comparison](system-link.md#comparing-other-linkers) with that plan.

The linker's name selects GNU or LLD behavior. Bald behaves like LLD unless it is
called `ld.bfd` or `--flavor` comes first. The recorded linker is never run.

## Reading a capture

[`Demand`](../verification/LinkReferenceCaptureDisk.lean) runs the command and planner with two
interpretations of each disk operation. Its pure specification uses `CoreLink.Snapshot`. Its IO
implementation must prove each successful result agrees with that specification on every disk
matching the observations. [`Verified.anywhere`](../verification/LinkReferenceCapture.lean) combines
those proofs with the comparison. The list of observed buffers occurs only in proofs and is erased
when compiled. A matching disk must supply the exact bytes seen, even for repeated reads.
Paths are compared by spelling apart from `.` and repeated slashes, so an `INCLUDE` cycle through
a symbolic link is not seen as one.

The lookup table holds digests and recorded absences. A probe or canonicalization needs only
that table. A read opens the digest under the capture directory, checks the buffer against the
digest and gives that same buffer to the planner. A later read checks again. Before reporting
even an unsupported command, replay checks any outstanding files and the output. Thus an unused
damaged file still defeats a replay. The output is opened for comparison after planning.

Replay can release raw input buffers as the planner finishes with them. Memory still includes the
plan, the comparison, a whole file during a read, SHA-256 padding and the full output during
comparison. A large individual archive or output can still be expensive. Repeated reads trade
extra hashing and IO for space.

### Measuring peak memory

Run `python3 verification/link_reference_capture_rss.py DIRECTORY/LinkReferenceCaptureMain` on
Linux. It assembles 128 distinct x86-64 objects with 4 MiB each of zero-filled `.debug_info`,
links them with GNU `ld.bfd -s`, writes a v2 capture and removes the build directory. It uses
`wait4` for the native checker alone. With Lean 4.36.0 and the checker build's optimization
levels, both versions verified 128 selected inputs, 536,870,912 excluded debug bytes and a
4,824-byte output. On this four-core cloud computer:

| Replay | Peak RSS (KiB) | Elapsed (s) |
| --- | ---: | ---: |
| Eager, `90b0966237` | 689,572 | 39.12 |
| On demand | 86,028 | 143.81 |

These single runs overlapped other tests and compilation. The times include repeated serial
hashing in the new reader and parallel hashing in the old one. This isolates retention of raw
input files with little work for comparison. It does not measure Firefox, Clang or the memory
needed for millions of relocations. In a separate six-object run, changing the first blob after
its first read closed (Linux `IN_CLOSE_NOWRITE`) caused a SHA-256 mismatch on reread, exit 3.

## Links from `--reproduce`

LLD's `--reproduce` writes an archive with the inputs and a `response.txt`, which starts with `--chroot .`. The names in it are
relative, but a linker script in the archive, such as glibc's `libc.so`, still has absolute ones. So in LLD's mode, the checkers put
the directory after `--chroot` in front of each absolute path that they read, as LLD does (`readFile`):

- This holds for objects, archives, libraries and scripts, and for the files of `--version-script` and `--dynamic-list`. The last `--chroot` counts, wherever it stands.
- It does not hold for looking a name up. LLD looks for `-lx` in an absolute `-L` directory without the root, and then reads
  the file below the root. Bald looks below the root too.
- `..` is not resolved first. Bald stops at the root instead.
- The directories of this system, such as `/usr/lib`, are not searched.
- The name of a file has the root in it, also where a program needs a library without DT_SONAME.

GNU ld has no such option, so it is an error in its mode.

The recorder reads LLD's spellings there, such as `--hash-style gnu` and `--Bstatic`. An option outside its lists is an error, and
then `LinkReferenceCompare` still compares the output. [The test](../verification/link_reference_capture.py) does, with files that are only right below the root. So does
[the LLVM part](../scripts/upstream-elf/llvm.py) of the upstream programs.

## The JSON record

`--json` prints the fields that [the scripts](../scripts/validator-corpus.py) read.

- `checked_relocations` counts all relocations of the compared sections by type, under `compared`.
- `not_reached` lists the input sections of a stage that no reference led to. They were not compared.
- `excluded` counts the debug information of the selected objects.
- `established` does not include build IDs, debug information and symbol tables, which nothing here checks.
- `retained_relocations` and `folded` are always 0.

## The recorder

The recorder stays in Rust and depends on `bald-validate-invocation`. A
linker does not report the names it failed to find, and an absent file can matter as much as a present one. The
recorder therefore works out the lookups from the command before it runs the linker, which also lets it notice files that change
during the link. That crate is what knows them, so a plain list cannot replace it. The replay does not trust the list:
the Lean linker does its own search, and fails if the two differ on a name that it needs.

## Limits

- `-r` and other machines are unsupported.
- `INCLUDE` and `ASSERT` in a script found by `-l` are unsupported.
- Each output of an incremental link is compared with a new link of its current inputs. A function that Bald moved
  may leave [a jump at its old address](system-link.md#moved-functions).

[The test](../verification/link_reference_capture.py) records links by GNU ld, LLD and Bald, deletes
the build directory, moves the captures and replays them. It then changes one byte in each file of a
capture, and edits manifests in ways that a digest cannot reveal.
