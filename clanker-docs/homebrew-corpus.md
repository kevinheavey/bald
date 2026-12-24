# Homebrew corpus

`scripts/brew-corpus` builds Homebrew formulae from source in isolated macOS
guests (see its `README.md`). This records the 50-formula pilot of 2026-12-23.

Guest: macOS 26.6.2, Apple clang 21, ld-1267, Command Line Tools without
Xcode, arm64. Dependencies came from bottles, so only the named formula was
linked by Bald in each guest.

## Results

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

- In an LTO executable, Bald keeps global functions that nothing uses, where
  Apple's `ld` lets LTO drop them. `redis-server` has 4,848 text symbols
  against 4,142, and 579 exports against 378.
- Apple's `ld` accepts, and Bald refuses: `-init` outside a dylib,
  `-undefined suppress` or `warning` without `-flat_namespace`,
  `-sub_library` and `-sub_umbrella` that match nothing, `-interposable`, and
  `-make_mergeable`. No formula used them.

## A larger run

The bald run of 50 took 1.7 hours, one guest at a time. The pilot found
options that Bald refused, and no program that linked and then misbehaved. A
run of about 300 formulae in `bald` mode, with `capture` only for the failures,
would take one night. Choose formulae for what the pilot lacks: Swift and
others that need Xcode (which needs a larger image), Haskell, D, large C++
programs, and projects that call `ld` themselves. A sweep of all 7,500 is not
justified unless that run still finds faults.
