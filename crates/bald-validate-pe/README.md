# Validating Windows x64 links

This test-time command checks a PE32+ image against the ordered COFF objects and libraries,
an explicit link contract and, for named imports or exports, the Microsoft
import library. It reads no cache, map or linker trace. A successful exit
covers the checks below. Any unsupported input or mismatch fails the run.

## Run the campaign

Use a Linux host with Clang and lld-link on PATH. From the repository root run

```sh
cargo build --locked --no-default-features -p bald-pe -p bald-validate-pe
cargo test --locked -p bald-validate-coff -p bald-validate-coff-policy --tests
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
  contributions using an input literal before the first relocation or a
  unique interior literal. Pointer-only or zero-only contributions must
  fit the next aligned address. BSS must be a single trailing contribution. It checks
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
The DLL command is unchanged. A PE debug directory or CodeView debug
information requires a PDB. Clang 22 also emits compiler identification
without `-g`. A relocation-free, non-COMDAT `.debug$S` containing only
an empty object name and an x64 compiler version does not require a PDB.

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

## Windows C++ application

[The gzip campaign](../../scripts/verify-validator-pe-app.py) links a C
startup object, a C++ filter, the actual zlib compressor and decompressor,
and two system DLL import libraries. Use the same pinned source archive
as above. With Clang, lld-link, llvm-lib, llvm-dlltool and Wine on PATH run

```sh
python3 scripts/verify-validator-pe-app.py --linker target/debug/bald-pe \
  --validator target/debug/bald-validate-pe --zlib /path/to/zlib.tar.gz --wine wine
```

On Windows use `--native` in place of `--wine wine` and pass the two
`.exe` tools. Omitting both execution options runs the structural checks
only. The [native workflow](../../.github/workflows/validator-windows.yml)
and the Linux deep validation job exercise the two execution paths.

Each linker mode publishes eight versions. A live compression level
changes from one to nine, an unselected member changes, the two competing
providers reverse order and return, the client drops and restores the
compressor, then repeats unchanged. The incremental run requires three
full links including the initial one, four patches and a byte-identical
no-op. Timing-based patch backoff is disabled for this route check.
Python verifies binary input and output, the gzip level flag, empty
streams, truncated input and the removal of the compression command.

A typical fresh invocation for the generated files is

```sh
bald-validate-pe zip.exe --entry mainCRTStartup --pdb zip.pdb start.obj zip.obj \
  --archive config.lib --archive backup.lib --archive auxil.lib --archive codec.lib \
  --system msvcrt.dll msvcrt.lib --system kernel32.dll kernel32.lib
```

* Pass direct objects first and static archives in original command order.
  The [archive reader](../bald-validate-coff/src/archive.rs) checks the
  indexes against the first defining members, then follows undefined
  externals in COFF symbol order, including backward references to earlier
  libraries. Each selected member becomes a checked object. PDB attribution
  must identify the right archive and member. An unselected member cannot
  create a dependency.
* Declare each system DLL and its named code import library in order.
  The checker derives the needed subset from COFF symbols, checks the
  descriptors and separate lookup tables, and requires one thunk per IAT
  entry. Plain CRT calls must reach the thunk for the requested function.
  Calls through dllimport must reach its slot. A permutation of the thunk
  targets alone preserves the set of slots but fails the caller check.
* Use `--lld` for LLVM's ordinary-before-COMDAT ordering within an object.
  Use `--incremental` for Bald's reserved layout. With archives, moved
  text and associated unwind contributions require unique aligned literal
  matches outside the relocation fields. Runtime function records follow
  the resulting code addresses.
* When the incremental EXE drops the compressor, pass
  `--previous-object zip.obj prior.obj` with the previous client saved
  from the validated link. The other inputs must be unchanged. The checker
  derives both selections, verifies that every currently required member
  remains present and checks the contents and relocations of all three
  retained members. The earlier selection cannot change live definitions
  except for identical read-only literal COMDATs. TLS, changed imports,
  directives and initializer sections are unsupported in this case. The
  caller supplies the previous input and is responsible for its provenance.

## Compiler-selected libraries and startup

Add `--mingw /path/to/mingw.deb` to the gzip campaign to run a second
eight-revision history. Use the pinned
[MinGW-w64 12 package](https://deb.debian.org/debian/pool/main/m/mingw-w64/mingw-w64-x86-64-dev_12.0.0-5_all.deb)
with llvm-ar and llvm-objcopy on PATH. The harness checks SHA-256 before
extracting the SDK's cinitexe.o and strips its DWARF. The fixture supplies
a small startup function that passes both SDK arrays to MSVCRT's
`_initterm` before calling main. It packages that function and the SDK
object in startup.lib. The named system imports and oldnames library
are generated for this test.

Clang in clang-cl mode links three direct objects. It gets no explicit
entry point or library paths on the link line. To check the resulting
image, pass the resolved files in first-request order, including imports.

```sh
bald-validate-pe zip.exe --defaults --pdb zip.pdb config.obj second.obj zip.obj \
  --system msvcrt.dll msvcrt.lib --archive oldnames.lib --archive startup.lib \
  --system kernel32.dll kernel32.lib --archive codec.lib --archive auxil.lib
```

* `--defaults` assumes an x64 console application with main and
  mainCRTStartup. The checker reads literal `/DEFAULTLIB` basenames from
  direct COFF objects and compares them with the supplied paths. It
  never opens a path from a directive. The caller establishes search
  paths and file provenance. Selected members can repeat requests.
  Static and import providers must be disjoint.
* The checker follows a single `/alternatename` fallback or indexed
  COFF weak alias to a concrete definition. A strong definition takes
  priority. Switching either alias alone leaves the original instruction
  bytes and PDB contributions unchanged. Stale calls must still fail.
* The checker derives the two null-bounded arrays from the SDK's
  `.CRT$XC*` and `.CRT$XI*` sections and the C++ objects' `.CRT$XCU`
  entries. Each constructor gets a checked 64-bit relocation in input
  order, including after rebasing. A reserved incremental gap must stay
  zero. Swapping two valid function pointers must fail even when both
  loader fixups are still correct.
* Two constructors compute the gzip level in an order-dependent way.
  The edits change a seed, redirect a fallback, supply a strong override,
  retarget the weak archive alias, reverse constructor order, restore
  and repeat. The incremental run requires six full links including the
  initial one, one patch and a byte-identical no-op.

## Optimized console images

The same `--mingw` campaign also builds the filter with one extra C
translation unit compiled with `/Gy`. For these fresh links, add
`rates.obj` after `zip.obj` and pass `--ref` for `/opt:ref,noicf` or
`--ref --icf` for `/opt:ref,icf`. Include `--lld` for LLVM outputs.
These options require `--defaults` and exclude TLS and incremental layout.

* The [reachability check](../bald-validate-coff/src/optimize.rs)
  starts at mainCRTStartup and all regular sections. It follows relocation
  targets and associative COMDATs from the selected objects. A pair of
  mutually recursive functions and their four unwind contributions must
  disappear together until a constructor calls into the cycle. A change
  confined to a dead function must leave the previous link valid.
  `/opt:ref` also removes import thunks used only through the IAT.
* Identical code folding covers relocation-free leaf functions without
  associated contributions, and relocation-free unwind records with
  matching names, bytes and alignment. This profile expects the first
  equivalent contribution to survive. It checks each call and runtime
  function record against that owner. One edit moves a call between two
  shared bodies while preserving both bodies byte for byte.
* LLD also shares suffixes of narrow byte-aligned string COMDATs under
  `/opt:icf`. The checker derives the pool and offsets from the original
  bytes, checks every literal and pointer, and requires a single PDB
  contribution for the entire pool. Bald retains separate contributions.

The two linker modes and two optimization settings each run six revisions.
The campaign requires four acceptances after dead edits, 16 stale image
rejections, eight controls and 120 executions. General folding across
relocations, control-flow equivalence and arbitrary merged strings remain
outside this profile.

## Limits

For explicit inputs use `/nodefaultlib /opt:noref,noicf /dynamicbase /fixed:no`, default bases
and alignments, and a console entry or a no-entry DLL. The explicit application
uses minimal startup code with the real MSVCRT argument, allocation and
exit functions, and Kernel32 file I/O. The defaults profile also supports the two fresh optimization modes above. Full SDK startup libraries, the C++
standard library, exception handling, LTO, other weak search modes, arbitrary
section merges, delay imports, forwarded exports, resources, ARM64 and
i386 remain outside the profile.

The checker assumes valid compiler inputs. It verifies translation of
unwind data without proving that the compiler described the prologue
correctly. It checks declared DLL bindings without modeling runtime DLL
search or initialization.
