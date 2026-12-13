# Validating Windows x64 links

This test-time command checks a PE32+ image against the ordered COFF objects,
an explicit link contract and, for named imports or exports, the Microsoft
import library. It reads no cache, map or linker trace. A successful exit
covers the checks below. Any unsupported input or mismatch fails the run.

## Run the campaign

Use a Linux host with Clang and lld-link on PATH. From the repository root run

```sh
cargo build --locked --no-default-features -p bald-pe -p bald-validate-pe
cargo test --locked -p bald-validate-coff --test fields
python3 scripts/check-validator-dependencies.py --built-pe target/debug/bald-validate-pe target/debug/bald-pe
python3 scripts/verify-validator-pe.py --linker target/debug/bald-pe --validator target/debug/bald-validate-pe
```

Pass `--debug --zlib PATH --wine wine` to the last command for the compiled zlib
campaign with execution. Use Debian's zlib_1.3.dfsg+really1.3.1.orig.tar.gz.
[The fixture helper](../../scripts/validator_adler.py) verifies its SHA-256
and calculates expected checksums with Python. The small default case
requires no download or runtime.

Each of LLD, fresh Bald and incremental Bald links the DLL and EXE five
times. The edits swap two calls, change the seed and provider version,
restore the originals and repeat without edits. On the incremental run
the harness requires five patch links and three no-ops across the two
outputs. It checks the linker's route statistics separately from the
Rust verdict. A repeated no-op must leave both images byte-identical.

Wine runs each successful pair. The entry checks that the TLS callback
ran, the provider reports the right version and both functions match
the expected answer at each of nine lengths in the zlib case. Swapping
the functions leaves the answers unchanged. The Rust check still has to
reject the previous image against the new call relocations.

## Check a pair

For the harness files, run both commands in the directory of the link.
Add `--incremental` to both for a reserved Bald layout.

```sh
bald-validate-pe checks.dll --dll checks.dll --implib checks.lib \
  --export adler32 --export adler32_z --export revision adler.obj version.obj
bald-validate-pe app.exe --entry start --implib checks.lib --provider checks.dll \
  --import adler32 --import adler32_z --import revision main.obj data.obj other.obj tls.obj
```

The caller supplies the original files and flags. Both checks must use
the same library and provider name. Each invocation checks one image.
The client check alone cannot say which DLL the operating system will load.

* [The COFF reader](../bald-validate-coff) derives the live definitions,
  local symbol identities, implicit addends and complete relocation sites.
  It handles NODUPLICATES, first-wins ANY and one-level associative COMDATs.
  It checks both archive indexes against member offsets, the descriptor
  names and the named short code imports against the contract.
* The PE checker checks the AMD64 console image, section ranges and
  permissions. It uses aligned contribution order within each kind and
  sorted subsection suffixes. With incremental space it locates subsequent
  contributions by their first non-padding literal before any relocation.
  A second pointer-only contribution without such an anchor is unsupported.
  BSS in this layout must be a single trailing contribution. It checks
  all contribution bytes outside the relocation fields, the derived TLS
  alignment and all remaining mapped padding.
* The checker follows each REL32 through REL32_5, ADDR32NB and ADDR64
  reference, including references to specific IAT slots. It checks the
  lookup table, IAT, names, hints, generated thunks, export RVAs, ordinal
  indexes, entry point, sorted runtime function ranges, unwind bytes,
  TLS template, index and single callback. The image's DIR64 sites must
  match the object-derived set exactly. It applies those blocks to a
  private copy and checks every field and TLS address again at a second base.

## Debug links

The harness option `--debug` builds the EXE from CodeView objects with
`/debug /pdb:app.pdb`. Add `--pdb app.pdb` to the Rust EXE command.
The DLL command is unchanged. A CodeView input or PE debug directory
without a supplied PDB fails validation.

The [PDB reader](src/pdb.rs) checks the PE debug record's file offset,
RVA, absolute path, RSDS GUID and age against the MSF 7 side file. It
checks the DBI age and machine, module paths in object order, the section
map and a copy of the PE section headers. For every live, nonempty input
contribution it checks the module, section, offset, length and original
COFF data CRC, including implicit addends before relocation. It checks
bounds and overlap for generated contributions too. The PDB never chooses
where an input was placed in the image.

The debug campaign checks 15 side files. Each of the three link modes
must reject ten malformed files and two stale ones whose GUID and ages
were updated to match the new EXE. The harness uses a private copy with
a same-length path so the side file stays untouched between edits.

This covers unstripped DBI V70 with 4096-byte MSF pages and local paths
in the original build tree. Type records, local variables, public symbol
indexes and line tables remain unchecked. A CRC is a regression check,
not a guarantee of provenance.

## Limits

Use direct objects with `/nodefaultlib /opt:noref,noicf /dynamicbase /fixed:no`,
default bases and alignments, and either a console entry or a no-entry DLL.
The checked pair has one provider with short archive names and uses all
its named exports via dllimport. No static libraries, CRT, LTO, arbitrary
section merges, delay imports, forwarded exports, resources, ARM64
or i386. The checker assumes valid compiler input. It checks translation
of unwind data without proving that the compiler described the prologue
correctly. The tests cover Wine on Linux. Native Windows application
histories and general DLL search and initialization behavior remain open.
