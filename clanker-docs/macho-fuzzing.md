# Fuzzing Mach-O links with the proven checkers

Four kinds of generated or unusual links go through the proven checkers of
[images](macho-image-check.md) and [runtime tables](macho-runtime.md).
None needs macOS. [scripts/macho_lean_checkers.py](../scripts/macho_lean_checkers.py)
says how to build the checkers into a directory, called `DIR` here.

| Command | What it links |
| --- | --- |
| `uv run --script scripts/fuzz-macho-options.py --checkers DIR` | Generated C, C++ and assembly under random options, compared with `ld64.lld` |
| `uv run --script scripts/difftest-macho-runtime.py --checkers DIR [--cpp] [--eh]` | Generated programs in about twenty fixed variants, compared with `ld64.lld` |
| `BALD_INTERNAL_VERIFY_OUTPUT=$PWD/scripts/verify-output.py BALD_VERIFY_MACHO_LEAN=DIR cargo test ...` | Whatever a test links |
| The same variables with `fuzz-symbolized-macho --bald PATH` | Generated objects that define and use the same few names |

Bald ignores these variables unless it is built with the `test-hooks` feature,
as `cargo test` does. For `PATH` above, build it with
`cargo build --profile ci-test --no-default-features -p bald-macho -p bald-env --features bald-env/test-hooks`.

`fuzz-symbolized-macho` also needs `--arch x86_64`: its arm64 functions are
random bytes at odd addresses, which the runtime checker refuses.

## The options fuzzer

Each seed makes a program and splits its objects between the command line,
file lists, archives (plain, thin, forced, hidden, `-ObjC`), a dylib and
`-r`. The link is a program, a program with a dylib, a dylib, or a bundle,
some with `-bundle_loader`. It is for macOS, Mac Catalyst, iOS or its
simulator. The options set export lists, aliases, order files, stripping,
ICF, names, places and sizes of sections and segments, kinds of fixups, and
the smaller load commands.

[macho_runtime_rare.py](../scripts/macho_runtime_rare.py) adds what compilers
seldom write: literal pools, pointer sections, `section$start` names,
pointers next to a page's end, odd zero-filled sections, aligned
thread-locals, terminators, absolute names, weak imports, selector stubs and,
rarely, 128 MiB of code between a branch and its target.

A seed passes if the checkers accept Bald's image, both images tell dyld the
same, both programs behave alike in the emulator, and both linkers agree on
whether to link at all.

## Known differences

Often `ld64.lld` is wrong or differs from ld64. `EXPECTED` in the fuzzer and
`differences` in `macho_lean_checkers.py` list these cases, with reasons.
Images that the checkers refuse from `ld64.lld` are not compared. Three
effects can hide a bug in Bald:

- With `-dead_strip`, only what Bald lacks is reported, since the linkers keep
  different data that nothing uses.
- Programs whose constructors ran in another order are not compared.
- Runtime tables are checked only in images up to 4 MiB, since the checker
  hashes 700 KiB a second.

- Programs that throw are not compared if they link a `-r` object that cannot be
  split at its symbols. `ld64.lld` then gives every function the first
  exception table.
- In an object made with `-r`, Bald drops code that nothing refers to and that has only an
  assembler label (`l1`), if another file supplies its weak functions. `ld64.lld` keeps it, and
  so can import a function that Bald does not. Seed 302446 shows this.

## What was run

On Linux with four cores, in December 2026, against LLD 23:

| Run | Amount | Time |
| --- | --- | --- |
| Options fuzzer while it was written | 5,400 seeds | 1 hour |
| Options fuzzer, new seeds after the fixes | 34,500 seeds, of which the last 11,857 differed nowhere | 2 hours |
| Runtime difftest with the checkers, in C, C++ and with exceptions | 180 programs, about 20 links each | 10 minutes |
| `fuzz-symbolized-macho`, compared with LLD | 1,451 cases of 9 links | 25 minutes |
| The same, with the checkers | 3,582 images | 10 minutes |
| All Mach-O link tests with the checkers | 6,300 images | 25 minutes |

They found these bugs in Bald, all while the fuzzer was being written. Each has a test.

- With `--icf`, each folded function kept its own frame in `__eh_frame`, so
  several covered the same code. [Links of real programs](macho-apps.md) found
  this too.
- `__mh_execute_header` became an absolute symbol in an image without
  `__TEXT,__text`.
- `-dead_strip` kept unused functions of a dylib that the compiler lets the
  linker hide (`.weak_def_can_be_hidden`).

Later, [random links of archives](../verification/link_order_programs.py) found that
Bald kept the wrong copy of a weak definition if archive members load each
other. The options fuzzer missed it: its weak copies are mostly alike.

The checkers refused four kinds of good image, and now accept them: programs
at a fixed address, static programs with pointers but no table of indirect
symbols, a function without instructions at the end of a section, and a re-exported
thread-local.

The checkers still refuse some test links on purpose. Those define their own
`_tlv_bootstrap`, use data as a personality routine, map the first page, or
hold thread-local or unwind records that no compiler writes.

`verification/macho_link_fuzz.py` runs 80 fixed seeds in CI.
