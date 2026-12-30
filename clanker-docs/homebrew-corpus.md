# Homebrew corpus

`scripts/brew-corpus` builds Homebrew formulae from source in isolated macOS
guests (see its `README.md`). This records the 50-formula pilot of 2026-12-23
and a run of 291 formulae that followed.

Guest: macOS 26.6.2, Apple clang 21, ld-1267, Command Line Tools without
Xcode, arm64. Dependencies came from bottles, so only the named formula was
linked by Bald in each guest.

## The pilot

| Run | Linker whose output was used | Built and passed `brew test` |
|---|---|---|
| capture | Apple's `ld` | 45 of 50 |
| bald (`022e3c547a`) | Bald | the same 45 |

The other five fail alike with both linkers. `blueutil` and `switchaudio-osx`
need Xcode. The tests of `curl`, `git` and `nim` use the network, which the
guest does not have.

The bald run made 2,120 links besides configure probes. The few that failed
fail with Apple's `ld` too, or are option queries.

The capture run compared about 5,500 links, 3,400 of them configure probes.
Its formulae were linked by several Bald commits, because the fixes below were
made during it. Two disagreements were faults in Bald:

- SQLite's configure links an executable with `-current_version` and
  `-compatibility_version`. Bald refused it, so SQLite was configured
  differently. Fixed.
- Redis's test modules call `ld` with no `-platform_version`. Bald refused
  all 48. Fixed: the first object gives the platform.

Bald also accepts `--help` and `--version`, which Apple's `ld` refuses.

## Differences in structure

`guest/check.py` compares segments, sections, load commands, imports, exports
and signatures. Most differences are deliberate or harmless: literal sections
keep their own names, `__stub_helper` and `dyld_stub_binder` are absent, an
empty `__DATA` is omitted, and Rust executables export fewer symbols.

Not yet settled:

- Apple's `ld` accepts, and Bald refuses: `-init` outside a dylib,
  `-undefined suppress` or `warning` without `-flat_namespace`,
  `-sub_library` and `-sub_umbrella` that match nothing, `-interposable`, and
  `-make_mergeable`. No formula used them.

## The larger run

On 2026-12-24 and 25, 291 formulae were built in `bald` mode: Bald's output
was used, then `brew test` ran. They were chosen for what the pilot lacks:
Swift and others that need Xcode, Haskell, OCaml, D, Zig, large C++ and Rust
programs, link-time optimisation, and projects that call `ld` themselves. Two
guests ran at once, with Xcode 26.1.1 and later 26.4.

272 built and passed, with several Bald commits, because failures were
rebuilt after each fix; those that had passed were not. Bald made about
17,000 links besides configure probes.

Three faults in Bald were found, all fixed:

- `unar`: `install_name_tool` found too little room after the load commands.
  Bald now leaves more header padding by default.
- `open-mpi`: with `-flat_namespace`, a dylib's missing dependency ended the
  link. Apple's `ld` goes on.
- `herdr`: `-all_load` also loaded clang's runtime library, which clashed with
  Zig's copy. Apple's `ld` passes over it (see `compatibility.md`).

The other 19, none of them traced to Bald:

| Formulae | Cause |
|---|---|
| `influxdb`, `gambit-scheme`, `graph-tool`, `librefang`, `agda` | still compiling after 90 minutes; linking took seconds in the first four |
| `aider`, `haskell-stack`, `hopenpgp-tools`, `mycli` | broken by newer dependencies; `mycli` fails alike with Apple's `ld` |
| `swiftly`, `baguette` | Swift 6.3.3 rejects the source, as does Xcode's older Swift |
| `apfel` | uses an SDK newer than Xcode 26.4's |
| `qrupdate`, `eccodes`, `lume`, `opencrabs`, `sing-box` | the source cannot be downloaded, or is not what the formula expects |
| `multiqc` | not in the guest's copy of the formula list |
| `curl-impersonate` | 9 of its 783 tests fail behind the guest's proxy |

Only `mycli` was also built with Apple's `ld`. For the others the cause was
read from the logs.

Link times for the largest ThinLTO links, in seconds, measured once each with
both linkers in the same guest while another guest was building. Apple's `ld`
always ran first, so Bald found the inputs already cached:

| Output | Apple's `ld` | Bald |
|---|---|---|
| `libz3.dylib` | 98 | 102 |
| `z3` | 96 | 100 |
| `cmake` | 124 | 97 |
| `ccmake` | 111 | 93 |
| `cpack` | 103 | 77 |
| `ctest` | 94 | 36 |

`bench.py` times captured links again with the linkers taking turns. It showed
two faults, both fixed: LTO kept functions that only dead native code used
(`redis-server` now has 4,514 text symbols against 4,512, and the same 378
exports), and Bald read every ThinLTO module three times (see `LTO.md`).

Most first failures came from the guest and not from the formula: hosts that
the proxy refused, tools that cannot use a proxy (`guest/direct.txt`), and
Metal tools that Homebrew's sandbox could not mount.

## The dataset

`scripts/brew-corpus/guests.py` records release and debug builds for the public dataset (see the
[README](../scripts/brew-corpus/README.md)). What was learnt while making it:

- Everything runs in the local guests. GitHub's hosted Apple silicon machines were tried first: on 2026-12-29 most
  jobs were dropped after 15 minutes without a machine.
- `ld`'s `-dependency_info` does not list the files of options such as `-exported_symbols_list`. The shim adds every file that the
  arguments name.
- A link can be repeated under another root: rewrite `-L`, `-F` and the paths of inputs, and pass `-syslibroot ROOT` before
  the SDK's, so that the install names of indirect dylibs are found too. Apple's `ld` and Bald both search each root.
- With `-O0 -g` forced in Homebrew's compiler wrapper, some recipes fail only because CMake's debug type renames the library
  (`libfmtd.a`). Those are built again with the release type and the same compiler options.
- Section sizes, imports, exports and load commands are the same when Apple's `ld` repeats a link, so they
  show whether a record is whole.
- A temporary failure to download a source must stop the packing. Counted as a missing licence, it left out a whole formula
  without a word: `orc`, while its server answered 503.

The run of 2026-12-29 covered 154 formulae in both configurations. `gdal` (its dependencies took too long to install) and
`libslirp` (its download has another checksum than Homebrew's) gave nothing, and `vim` did not build for debugging.
The published revision has 5,131 links of 135 formulae, 2,567 release and 2,564 debug. Linked again in a clean guest from the
published files, all have the recorded facts with Apple's `ld`. Bald (of 2026-12-26) made every link, and 258 differ, all in one
way: Apple's output imports `dyld_stub_binder` and Bald's does not. They are exactly the links with Apple's lazy binding, from
`-no_fixup_chains`. Section sizes, sections, load commands and segment protections are the linker's choice and were not compared.
