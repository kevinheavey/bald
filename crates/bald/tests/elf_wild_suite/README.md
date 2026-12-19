# Wild's ELF tests, judged by GNU ld

`elf_wild_suite` runs Wild's x86-64 ELF integration tests (vendored in
[`sources/`](sources/README.md)) as Bald's own tests:

```sh
cargo test --release -p bald --test elf_wild_suite -- --nocapture
```

For every configuration a test's `//#` directives describe, the runner
compiles the sources as Wild's harness does, then links them twice: with GNU
ld 2.44 (`/opt/bald-test/binutils-2.44/bin/ld.bfd`) and with Bald running as
`ld.bfd`. Shared objects and relocatable inputs are linked by the same linker
as the program (or the one `SoSingleLinker` names). It then checks that

- Bald fails exactly when GNU ld fails, with any wording (`ExpectError`
  wording is Wild's; GNU ld decides whether the link fails);
- the loader-visible tables match GNU ld's: ELF type, PT_INTERP, PT_DYNAMIC,
  DT_NEEDED, DT_SONAME and the `.dynsym` names (defined or undefined);
- `ExpectSym`, `ExpectDynSym`, `NoSym`, `NoDynSym`, `ExpectDynamic`,
  `NoDynamic`, `ExpectSection`, `NoSection`, `Contains` and `DoesNotContain`
  hold for Bald's output wherever GNU ld's output satisfies them (each symbol
  property separately; the others are Wild's layout and are printed as
  "not checked");
- with `RunEnabled`, both programs exit 42 (through `dlopen` for `RunDynSym`).

Wild's output diff (`DiffIgnore`, `SecEquiv`, ...), its warning and message
wording, `ExpectSectionBytes`, `ExpectProgramHeader`, `ExpectInstructions` and
its other layout assertions, and its Wild-only test modes (`TestUpdateInPlace`,
`DriverMode`, ...) are not reproduced. A configuration both linkers reject
although Wild expects success passes (Bald agrees with GNU ld) and is printed
as a note, as is one Wild expects to fail and both link.

Nothing is skipped silently. Configurations the host cannot run (a missing
tool, compiler flag or glibc version) print `skipping:` with the reason.
Every other configuration that is not run is in [`skips.txt`](skips.txt) with
a reviewed reason: Wild-only features, options GNU ld lacks, and tests whose
expectation is Wild's or LLD's rather than GNU ld's. Configurations where
Bald disagrees with GNU ld are in [`known-failures.txt`](known-failures.txt);
the runner fails when one of them passes, and on entries that name no
configuration. `BALD_WILD_SUITE_FILTER=<substring>` runs matching
configurations only; `BALD_WILD_SUITE_KEEP=1` keeps the build directory.
