# Mach-O programs

`verification/macho_link_programs.py` builds real programs through `clang`,
`clang++` and `rustc` and compares what they do. Every program is built once
per linker, for arm64 and x86-64, and must print the expected output and exit
with the expected status. The sources are in `verification/macho_link_programs/`.

```sh
python3 verification/macho_link_programs.py            # LLD and Bald, and Apple's ld on a Mac
python3 verification/macho_link_programs.py --linker lean=PATH --only '^c-'
python3 verification/macho_link_programs.py --list
```

The programs cover fixup formats, archives, dylibs that pass on other dylibs,
single symbols passed on from another library, aliases, resolvers,
weak symbols, unusual instructions, ranges that end where another constant starts, constructors, thread-locals, export lists, bundles, calls
across more than 128 MB, C++ exceptions within and between images and through frames that only
DWARF records describe, also behind a length of zero in `__eh_frame`, selector stubs, Objective-C classes and categories, and Rust and Swift programs,
dylibs and static libraries. Two links must fail.

A program's `without` names linkers that cannot link it. LLD ignores `-reexported_symbols_list` and
`-alias_list`. Apple's linker leaves out what only a pattern in the first list matches, so
`c-reexport-patterns` is for Bald and the Lean linker. So is `c-labels-inside`, where the others
[lose a string](macho-link-relocations.md#offsets-into-strings). Neither LLD nor Bald supports
`.symbol_resolver`, so only Apple's linker and the Lean one link `c-resolver`.
`cxx-frame-gap` has a length of zero between the records of `__eh_frame`. LLD drops the records behind it, and Apple's
linker refuses the object for arm64 ("empty CIE") and fails an assertion for x86-64. Its old linker (`-ld_classic`) refuses it for x86-64 and drops the records for arm64. Bald's programs run
right on a Mac.

## Linux and Mac

| | Linux | Mac |
| --- | --- | --- |
| Libraries and headers | A few, in `macho_link_programs/sdk` | The real SDK |
| Programs run in | `scripts/macho_dyld_emulator.py` | macOS, with Rosetta for x86-64 |
| Finished files read by | `llvm-objdump` | `codesign` and `dyld_info` |
| CI | The `formats` job of `lean-proofs.yml` | `macho-programs.yml` |

Linux only links the Objective-C and Rust programs, because the emulator does
not have the libraries that they call. Programs which need the C or C++
standard library, `dlopen` or Foundation are left to a Mac, and so are Swift's.

[The Lean linker](macho-linker.md) links the programs for both machines in both places.

The Mac workflow runs every night and by hand:
`gh workflow run macho-programs.yml --ref BRANCH`. macOS runners are
sometimes scarce, and GitHub cancels a job that waits too long for one.

These differences come from macOS and not from a linker, so the programs
avoid them:

- Linkers sign arm64 images but not x86-64 ones, unless asked.
- dyld aligns thread-locals to 16 bytes at most.
- Apple's Clang makes `int x;` a tentative definition, and Apple's `ar`
  leaves those out of an archive's index. LLD then does not find them.

## Captured commands

The driver calls a script which saves each link and then runs the linker.
With `--keep DIR`, the files stay in `DIR/PROGRAM/ARCH-LINKER/`. Each
`link-N/args` there is a response file, and the inputs it names are next to
it. To repeat a link, run `ld64.lld @link-1/args` in that directory.

Drivers pass these options besides inputs, `-o`, `-L` and `-l`:

- For any link: `-demangle`, `-dynamic`, `-arch`, `-syslibroot` and either
  `-platform_version` or, for an older linker, `-macosx_version_min`.
- For images: `-dylib`, `-bundle`, `-bundle_loader`, `-dylib_install_name`,
  `-dylib_current_version` and `-dylib_compatibility_version`.
- Only for speed or LTO: `-mllvm`, `-lto_library` and `-no_deduplicate`.
- From `rustc`: `-dead_strip` and `-exported_symbols_list`.

Bald is tested both as LLD and under the name `ld`, since drivers pass
different options to each.
