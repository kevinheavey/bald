# Experimental MSVC LTCG

The MSVC-style PE driver recognizes MSVC `/GL` objects and selected library
members. Pass `/LTCG` to start code generation immediately. Without it, Bald
retries input loading once when native extraction reaches a whole-program
object. An unused indexed member does not trigger the retry. With
`/LTCG:OFF`, the compiler converts each selected `/GL` module to native
COFF independently. This preserves calls across translation units.

The Windows CLI loads Microsoft's `c2.dll` directly on x64 and ARM64.
Linux Bald runs the same Rust backend in a Windows companion under Wine.
Bald writes the PE image in both cases. Native-only inputs skip C2 entirely.
The automatic path follows `/DEFAULTLIB` from the command line and selected
objects, including mixed native and `/GL` libraries.

Use the toolset that compiled the inputs. LTCG disables the general
image cache. A deterministic CLI link can opt in to [image reuse after
selection](#image-reuse-after-selection). An implicit retry skips both
image reuse and patch recording for generated objects.

To run a current `bald-c2.exe` explicitly, pass its absolute path with
`--msvc-c2-bc26=<path>`. This selects the current protocol for lazy
indexing, library requests, optional roots, debug information and PGO.
The worker and its C2 DLL participate in the cache identity. A worker
failure ends the link. Bald never retries code generation with an older
protocol. Keep using `--msvc-c2=<path>` for BC25 non-profile requests or
[`--msvc-ltcg=<link.exe>`](#microsoft-link-backend) to use Microsoft LINK.

## Direct C2 backend

Use tools from a matching Visual Studio installation. Bald
checks the [exact DLL file version](../crates/bald-c2-toolset/src/version.rs) and target
before loading C2. The toolset directory can stay the same across patches.
For example, 14.44.35207 contains both tested 19.44 versions in different
releases. Check the file with `(Get-Item $env:BALD_C2_DLL).VersionInfo.FileVersionRaw`.

Each version in this table is supported with Hostx64 tools for x64, x86
and ARM64. Use the matching target's DLL and libraries.

| Toolset | Accepted C2 file versions |
|---|---|
| VS 2019 | 19.29.30159.0 |
| VS 2022 | 19.30.30715.0, 19.31.31107.0, 19.32.31342.0, 19.33.31631.0, 19.34.31948.0, 19.35.32217.1, 19.36.32548.0, 19.37.32826.1, 19.38.33145.0, 19.39.33523.0 |
| VS 2022 | 19.40.33821.0, 19.41.34123.0, 19.42.34444.0, 19.43.34810.0, 19.44.35217.0, 19.44.35230.0 |
| VS 2026 | 19.50.35741.0, 19.51.36263.0, 19.52.37032.0, 19.53.37101.0 |

Native Windows ARM64 Bald accepts Hostarm64 C2 **19.44.35230.0** and
**19.52.37032.0** for ARM64 and x64 output. Hostarm64 also accepts
**19.42.34444.0** and **19.43.34810.0** for x64 output. Native Arm hosts can also
target x86 with **19.52.37032.0**. Select the target tools and matching
libraries in the Native Tools environment. Compiler file versions are checked separately for each
host. Even for the same ARM64 output and toolset, changing the compiler
host triggers a fresh incremental build.

The ARM64 compiler also accepts `/arm64EC /GL` with C2 **19.44.35230.0**
and **19.52.37032.0** on both hosts. Hostx64 also accepts the listed builds
from 19.29 through 19.43 for ARM64EC. The historical tests use
`/MD`, the matching ARM64 CRT and SDK 10.0.22000.194 for 19.29–38.
With those SDK libraries Microsoft LINK itself fails some static CRT links. Use `/machine:arm64ec` at link
time and select the ARM64 CRT and SDK libraries with EC indexes.
The compiler's profile database identifies this target as ARM64X.

On pushes affecting MSVC support and weekly, the
[compiler inventory](../scripts/ci/msvc-compat.py) probes the installed
x86, x64 and ARM64 targets for the native host, even when a matching CRT
is absent. It checks full and incremental links against LINK, records IPDB
table descriptors and runs images on compatible hosts. For a new patch it
runs the validation script against a private copy of Bald. The job never
installs a worker into a release or changes the built-in compiler list.

VS 2017 C2 19.16.27054.0 rejected the generator interface. Use the LINK
backend with its matching toolset instead. Keep the toolset's
`mspdbcore.dll` beside C2. VS 2026 requires it at startup. Earlier toolsets
use it for external compiler PDBs, including full generation after C2
declines an incremental link. Bald skips that initialization for recognized
embedded type streams on the older toolsets. Other versions require
separate validation.

### Windows

Use a matching Native Tools PowerShell prompt. Bald finds the compiler
under `VCToolsInstallDir` using the running linker's architecture
(`Hostx64` or `Hostarm64`) and the target encoded in the objects.
The CLI needs no extra executable. To select a trusted installation outside
that environment, set `BALD_C2_DLL` to the absolute path of its matching
compiler DLL.

```powershell
cargo build -p bald-pe --no-default-features
$bald = (Resolve-Path target/debug/bald-pe.exe).Path
cl.exe /nologo /c /O2 /GL /Z7 /MD /EHsc main.cpp helper.cpp
& $bald --flavor lld-link /LTCG /debug:full /out:app.exe main.obj helper.obj
```

For automatic `/GL` links with `bald-pe-lib` on Windows, install a trusted
`bald-pe.exe` from the same build beside the application. The library
starts it as a compiler worker and keeps library lookup, PE layout and
output in the host. Unindexed lazy IR needs a separate indexing pass on
a cold link. Warm links can skip both workers when the index, selection
and generated object all match.
The launcher checks the file identity to avoid relaunching the application
through an alias. Applications using `LinkOptions::with_isolated_linker`
already provide a linker and need no sibling. Native-only links need no
worker. Command-line links run C2 directly in the linker process.

In a [Windows Server 2025 test](https://github.com/kevinheavey/bald/actions/runs/50242459813/job/154958064069),
running C2 19.44 in an embedded host retained 2,688 handles and 19,312 KiB
of private memory over 96 links after warmup. Native and isolated links
held their handle counts steady. Releasing compiler interfaces alone
allowed replacing the inputs but left process resources behind. Exiting
the worker reclaims them even on a compiler error. After this change,
the embedded host held 95 handles at both 8 and 104 links on
[Windows x64](https://github.com/kevinheavey/bald/actions/runs/50246515920/job/154971370363)
and 93 at both checkpoints on
[Windows ARM64](https://github.com/kevinheavey/bald/actions/runs/50246515920/job/154971369609).

An embedded caller can replace selected `/GL` inputs as soon as `link`
returns, including on a cache hit or a duplicate definition. The
[regression test](../crates/bald-pe-lib/tests/msvc_ltcg.rs) reuses one
host, rewrites the inputs and checks for sustained handle growth.

To compare process memory and handle counts on Windows, run from a
Visual Studio Native Tools PowerShell. The test alternates two inputs
and checks their exit codes at the beginning and end of each series.
The three series share a host, so compare the change within each series.

```powershell
cargo build --locked --profile ci-test -p bald-pe --no-default-features
$env:BALD_TEST_PE_EXE = (Resolve-Path target/ci-test/bald-pe.exe).Path
cargo test --locked --profile ci-test -p bald-pe-lib --no-default-features --test msvc_ltcg -- --ignored --show-output --test-threads=1
```

### Linux

Install `wine64` on PATH and place `bald-c2.exe` beside the Linux Bald
executable. Build the companion from the same checkout on an x64 Windows
Rust toolchain, or cross-compile with an MSVC target linker and SDK.

```sh
cargo build --release --target x86_64-pc-windows-msvc -p bald-c2
cp target/x86_64-pc-windows-msvc/release/bald-c2.exe target/release/
```

Set `VCToolsInstallDir` to the absolute Linux toolset root or `BALD_C2_DLL`
to the compiler path. Linux paths use drive mappings from the active Wine prefix.
Bald launches the companion automatically for `/LTCG` with IR inputs.
There is no wrapper script. Set `LIB` to semicolon-separated Linux library
directories for Bald's native library lookup.

For Linux builds, run the Linux driver. When running the entire Windows
`bald-pe.exe` under Wine 10.0 and 11.0 on Debian, repeated tiny links
occasionally ended with SIGSEGV during shutdown, even after writing a
correct image or reporting the expected error. The Linux driver with
its Wine companion returned the expected error in 1,000 repetitions of the
same missing-symbol test and matched LINK in 300 definition comparisons.
Treat abnormal process termination as a failed link.

### Validating an installed patch

For a trusted MSVC 19.29 or later patch outside the table, open its
Native Tools PowerShell for the intended host and target. Use x64 Bald
with Hostx64 or ARM64 Bald with Hostarm64. Install the corresponding MSVC
Rust target for the host, and have Python and llvm-pdbutil on PATH.
Hostx64 targeting ARM64 also needs the Python package Unicorn 2.1.4.
Build Bald first, then run this from the repository root.

```powershell
./scripts/validate-msvc-c2.ps1 -Bald $bald
& $bald --flavor lld-link /LTCG /out:app.exe main.obj helper.obj
```

The script builds a temporary Rust companion restricted to the host,
target and four compiler version fields. It checks generated code, PDBs
and normal discovery with an isolated copy of Bald. The x64 suite also
tests weak symbols, archives, C++ runtimes and bigobj. The x86 and ARM64
suites check incremental generation, lazy inputs, per-file code generation
and C++ runtime images. For Hostx64 targeting ARM64 the script emulates
the CRT-free entry and checks the C++ images and their debug records.
The CI suite also runs those images on Windows on Arm.

For ARM64EC use ARM64 target tools on either host and run
`./scripts/validate-msvc-c2.ps1 -Bald $bald -Arm64EC`. This checks the
pinned helper, automatic LTCG, incremental debug links and hybrid CRT
imports. The native Arm runner also trains and uses a profile. The
ARM64EC pin is separate from the ordinary ARM64 pin.

Only after the checks pass does the script install the companion beside
Bald. This directory must be writable during validation and trusted at
link time. The filename is `bald-c2-bc26-<platform>-<version>.exe`.
Hostx64 uses `x64`, `x86`, `arm64` or `arm64ec`. Hostarm64 uses
`arm64-native`, `arm64ec-native`, `arm64-x64` or `arm64-x86`.
Bald checks only that location for an exact match. The validated
companion keeps the private compiler interface in a child process.
Built-in versions keep the normal compiler path. Repeat validation
after updating to another unlisted patch. Changes to compiler interfaces
or database layouts may require source changes.

### How it works

1. Bald builds a [manifest](../crates/bald-pe-msvc-inputs/src/manifest.rs)
   with native references, archive symbols, offsets and explicit roots.
   For in-process generation, Bald opens an input on first selection and compares
   its bytes with the loaded snapshot while denying writes and deletion.
   C2 reopens the verified path under that guard. If the input was remapped,
   has changed, or cannot be locked, Bald stages the loaded bytes privately.
   Later archive members reuse the same path. The manifest, selection
   and native COFF result stay in memory. External helpers still receive
   all IR inputs before launch. The [Rust backend](../crates/bald-c2/src/windows/mod.rs)
   passes absolute paths to C2 without changing the working directory.
   Before an in-process call, Bald checks the producer version in each
   selected unit's recognized `.cil$gl` record against the DLL file version.
   This catches mismatches that can terminate the compiler host. No
   compiler path from the IR is executed.
2. The backend calls `DllGetObjHandler` with the MSVC anonymous object class
   and a version-specific interface ID. It reads eager objects and follows
   undefined references through the archive index. For each selected IR
   unit, C2 supplies the public symbols, opaque handles and directives.
   The [library resolver](../crates/bald-pe-driver-msvc/src/libraries.rs)
   applies the PE driver's ordinary search paths and suppression rules.
   For a lazy default library, it sends only index entries matching unresolved
   names and reads native symbol records when a member is selected.
   It indexes independent default libraries in parallel and installs them
   in search order. Additional directives can trigger another search before
   weak fallbacks. The automatic companion uses BC26 for these requests.
3. The [symbol pass](../crates/bald-c2-symbols/src/lib.rs) gives C2 separate
   lists of externally callable definitions, imported functions and
   unreachable COMDATs. Under `/OPT:REF` it follows compiler handles within
   each module and resolves cross-module references by name. It retains
   compiler-generated initializers, possible weak targets and symbols
   shared with native code. `/WHOLEARCHIVE` loads every member, then
   ordinary reachability applies to its functions. If C2 cannot supply
   dependencies, Bald leaves the discard list empty.
4. C2 supplies the generated sections, relocations, symbol table and
   auxiliary records through in-memory interfaces. The [COFF writer](../crates/bald-c2/src/windows/coff.rs)
   preserves their indices and restores the IR directives in `.drectve`.
   It computes the final layout before copying payloads, then copies each
   section and relocation buffer once into an exactly sized COFF object.
   Automatic `/LTCG` uses full generation with or without `/DEBUG`.
   C2 can make different inlining decisions in incremental mode. Only
   `/LTCG:INCREMENTAL` asks for an IPDB on the automatic path. The explicit
   BC25 and LINK backends require incremental generation for debug links.
   Bald resolves libraries, applies final section GC and writes the
   requested image and PDB.

### Per-file compilation and progress

Microsoft LINK implements `/LTCG:OFF` on `/GL` inputs by invoking its
CVTCIL converter for each selected module. Bald uses
[C2's per-file interface](../crates/bald-c2/src/windows/convert.rs)
directly. It performs the library search once and sends the selected
objects to at most four workers at a time because C2 also runs its own
threads. Each worker handles up to eight independent compiler sessions
before exiting to release process-scoped resources. Conversions that
share a `/Zi` compiler PDB run serially in the same queue. Bald compares
type-server GUIDs, so different paths to the same PDB cannot put it in
two queues. For an unfamiliar type stream, all potential type-server
users share a queue. Known embedded streams can still run in parallel.
Results are collected in input order, so scheduling cannot decide which
COMDAT wins. Calls between source files use the ordinary ABI. The PE
linker receives individual native objects with the original directives,
archive member names and debug sections. No combined IOBJ or IPDB is
written, even with `/LTCGOUT`.
An unused indexed archive member requires no conversion. This mode
requires the same MSVC compiler as the inputs and the automatic backend.

Use `/LTCG:STATUS` to print progress percentages from C2. The default
is `/LTCG:NOSTATUS`. Both enable combined compilation and preserve an
existing `/LTCG:INCREMENTAL` request. A later `/LTCG:OFF` disables
combined compilation. Changing just the progress setting leaves the
release reuse key unchanged. The command-line compiler reports progress
as it runs. Worker output is collected at the end of the request.

Rebuild older BC26 companions to use these options. Their manifest
readers reject the extended mode byte.

### Reusing a full LTCG link

Ordinary automatic `/LTCG` can skip the compiler on an unchanged selection.
Bald saves the generated object and debug section ownership in a private
`.ltcg` entry. It can recreate a deleted image, PDB or explicit `/LTCGOUT`
from that entry. A selected IR edit requires a fresh full generation.
Use `/LTCG:INCREMENTAL` for partial recompilation. Training, per-file
conversion and legacy BC25 requests bypass the full object cache.
For `/LTCG:OFF`, `.c2obj.N` entries store each selected module's native
bytes in input order. Each slot needs matching IR, compiler and type
dependencies. CVTCIL can write a shared compiler PDB. Bald releases
its lookup handles before conversion, recompiles the affected PDB group
and keys the output using the resulting database. Reordering may cause
extra conversions. One unrecognized
type dependency leaves other slots eligible.

### Incremental code generation

Pass `/LTCG:INCREMENTAL` to keep C2's native object and database next
to the output. For `/out:app.exe` the files are `app.iobj` and `app.ipdb`.
`/LTCGOUT:dir/custom.iobj` places both files under `dir`. Other extensions
are kept when appending `.ipdb`. Full `/LTCG` with an explicit `/LTCGOUT`
writes just the object. Native-only links skip these outputs.

On an automatic incremental release link, Bald first runs the current
symbol and library selection. It can then skip C2 code generation if the
[selection fingerprint](../crates/bald-c2-symbols/src/reuse.rs) matches
the [verified object and database](../crates/bald-pe-msvc-inputs/src/pair.rs).
The fingerprint includes the compiler path and exact version, the input
manifest, every selected IR payload and member range, library queries and
replies, external roots, code generation options and the final selection.
Bald always reruns native linking. A native code edit can therefore change
the image while reusing the same compiler output. The check uses file
contents and covers libraries found through directives, even if their
timestamps are unchanged.

With caching enabled, Bald saves the selection and the sequence of
library requests in a checksummed `.c2sel` file beside the object cache.
Windows hosts check the compiler version. The key includes the identity
of an embedded worker or separately validated patch companion. Under Wine,
Bald checks the worker, compiler DLL and recorded compiler version. This requires
an absolute host path or a mapped Wine drive for the DLL. If Bald cannot
identify the compiler it runs normal selection. Replay checks the version,
manifest, selected IR and compiler PDBs again. Before each request, the
hash of the preceding inputs must match. Each answer comes from the
current library search and enters the hash for the next check. A late
miss passes the answers already obtained to normal C2 selection so
directives are applied once. A missing or damaged file also falls back
to normal selection. Keep this cache in a trusted directory.

With `/time`, `pe-c2-replay` reports reuse before C2 initialization.
On this path Bald verifies both incremental files and skips writing
the private copies. Debug links and partial generation still need the
database in memory. Exact release hits can reuse a verified IPDB digest.
Otherwise Bald checksums the IPDB in blocks of at most 64 KiB.

The [digest cache](../crates/bald-c2-artifacts/src/lib.rs) records file
identity, length, modification and change times for workers, Wine DLLs,
profile streams and incremental databases. It requires settled timestamps
and checks the open handle before and after reading. Windows also requires
a fixed local NTFS or ReFS volume. A missing, stale or damaged digest
causes a fresh content check. Use `--cache=0` on filesystems that can
change contents without updating file identity or either timestamp.

`pe-c2-stage` records private writes
when the compiler needs prior state. A changed profile still invalidates
reuse even when the selection matches.

The automatic BC26 backend asks the driver to compare this fingerprint
with a single `K` request. A hit reuses the driver's checked bytes and
reports `Bald reused the unchanged MSVC LTCG object`. No object transfer
back from the companion is needed. Debug replay uses the validated
IPDB to split the IOBJ into debug modules. Explicit `/LTCGOUT` retains
the complete type payload. Unrecognized producer or type records
skip this shortcut. [Profile use](#profile-guided-ltcg)
has a separate object cache. The version 2 IOBJ trailer covers the
fingerprint and both files. Older pairs get a fresh build.

When the selection changes, C2 decides which functions to regenerate.
This works with `/INCREMENTAL:NO` and does not enable
Bald's image cache. Bald keeps a versioned checksum of both files after
the COFF string table, checks the target and link mode, and supplies
private copies to the matching compiler. Missing, changed or mismatched
state triggers fresh generation. Treat the build directory as trusted.
The checks detect accidental damage. A failed link does not commit the
replacement files. C2 can decline incremental generation for inputs such
as `/Gy-`. A data-only edit can also leave the compiler database untouched.
Bald still publishes a changed native object and compares the code,
relocations, section layout and symbol slots before reusing that database.
A copy can renumber symbols, weak fallbacks and relocations without changing
their meaning. In this case Bald keeps the original pair together after
checking the code, data, symbol bindings, relocation targets and, for debug
objects, source checksums, line records and types. If a native edit changed
the selection, Bald verifies the original object again and publishes it
with the new fingerprint. The next identical release link can skip C2
without giving the old database a reordered symbol table. An incompatible layout
without a matching database forces fresh code generation on the following
link. An existing IOBJ stays current during repeated `/Gy-` builds even if
the IPDB is absent. Explicit BC25 helpers do not receive previous state.

Release links omit unused CodeView type payloads from the implicit IOBJ
while retaining section numbers and auxiliary lengths. `/DEBUG` and an
explicit `/LTCGOUT` preserve the type payloads.

For debug links, C2 can change cross-module type indices when copying
functions from a previous object. The [debug reader](../crates/bald-pe-msvc-ltcg/src/reuse.rs)
uses the counted `S_CALLERS` layout on the private copy so C2 also
updates `S_INLINEES` references. It restores the original record kind
before writing the output. Bald tracks the procedure, code size,
record position and size so an existing `S_CALLERS` record can coexist
with an inlinee list. An ambiguous match prevents partial copying. The validated pair still permits complete
replay for an identical selection. When the IPDB still uses the previous symbol
slots, Bald checks the new stream owners against the original object before
using its module assignments for the new PDB.

For full debug links and for incremental requests that C2 declines, the
automatic backend
[converts C2's section records](../crates/bald-c2-symbols/src/owners.rs)
from opaque input tokens to module numbers. It uses the original symbol
definitions for COMDATs such as vftables that are absent from those
records. For repeated local names, Bald also checks that each source
module has exactly one emitted code section in order and that the explicit
C2 section assignments agree. Missing, duplicate or contradictory evidence
leaves the assignment to the other CodeView and IPDB checks. The Wine companion sends only the numbered table through the
private link directory. The public IOBJ stays a normal COFF object.
The automatic BC26 companion must understand full debug generation and
the release fingerprint request and native `LARGEST` records. Rebuild
the companion alongside Bald,
including any locally validated patch companion. Legacy helpers without
the table can only resolve procedures with a unique function ID and name
in an embedded type stream.

Debug inputs can include a precompiled header. With `/Z7`, the `/Yc`
provider's `.debug$P` supplies the type prefix imported by the `/Yu`
consumers. With `/Zi`, the objects can share the compiler PDB. An object
built without debug information may have a CodeView module header with
no corresponding type stream.

MSVC can inline a function from an object that uses a different compiler
PDB. The [scope reader](../crates/bald-pe-msvc-ltcg/src/scopes.rs) matches
each import to the exporting module and its local index. The
[symbol writer](../crates/bald-pdb-symbols/src/lib.rs) translates that index
through the exporting module's type or item map after type merging. This
supports `/Z7`, `/Zi` with shared or separate compiler PDBs, and mixtures
of both formats. The writer shares compiler PDB maps across modules.
If a compiler PDB is unavailable, Bald issues `LNK4099` and preserves the
other modules' debug information. References into the missing PDB use
`T_NOTTRANS` for types and zero for unavailable item IDs.

`scripts/probe-msvc-ltcg.py --direct-c2` compares a 101-function program
with LINK before and after an edit. It checks C2's compilation counts,
the executed result, failed links, damaged and missing files, output
naming and, with `--pdbutil`, the debug information on a warm link.
Release tests switch library paths, replace an archive in place, change
exports and edit a native caller. Each checks both the reuse decision
and the program's exit code. `--bigobj` also repeats a release link with
34,000 functions, checks the 32-bit section count and runs both images.
`--runtime --pdbutil` adds two-module C++ tests with embedded types, mixed
inputs and separate compiler PDBs. They check two successive warm links,
compare PDB records and inlinee names with LINK, then remove a compiler PDB
to test the warning and the surviving module's line information. The
probe also tests `/Yc` and `/Yu` with both debug formats, with and without
`/Gy`. It checks full and incremental builds against matching LINK
commands, including procedure ownership by object name.

### Weak externals and large objects

The [selection pass](../crates/bald-c2-inputs/src/lib.rs) reads native COFF
weak search policies and asks C2 for the defaults of weak IR symbols.
An explicit definition overrides a weak default. A weak reference alone
searches archives for its own name only with SEARCH_LIBRARY. A strong
reference that precedes a SEARCH_NOLIBRARY record can still pull in an
archive definition. On 14.29 through 14.35 a later strong reference
also triggers the search. SEARCH_ALIAS suppresses that search. For competing
defaults, Bald keeps the first one unless a SEARCH_ALIAS replaces an
anti-dependency. A later alias with a different default can be an error.

The backend processes `/include` and `/alternatename` from the command line
and from selected native and IR objects. The automatic path follows
embedded `/ENTRY`, `/SUBSYSTEM` and `/EXPORT` directives, including
aliases that select code from another library. A chain such as
`/alternatename:hook=step /alternatename:step=alt` needs an independent
reference to `step` to activate the second rule. Defining `step` directly
also works. COFF weak alias chains have separate rules.

The automatic backend supports `/includeoptional:name` and
`/includeglob:pattern` with `/GL`. Optional names pull a library member
only if it is still lazy after the ordinary references have been resolved.
A pattern can also retain definitions in direct objects. A missing match
is harmless. When an optional request selects an IR member, Bald keeps
the selected symbol alive through both C2 and final section GC. The
legacy BC25 helper requires exact `/include` names.

The automatic backend accepts mixed native and `/GL` objects between
`/start-lib` and `/end-lib`. Bald reads external names from native COFF
and asks C2 for the definitions of all lazy IR objects in one worker.
C2 registers an input with its process as it reads the symbols, so this
scan runs separately from code generation. Only selected members can
supply directives or code. When several members define the same symbol,
the first matching member in input order wins. Ordinary indexed libraries
and groups containing only native objects skip this worker. The legacy
BC25 helper does not accept these groups with LTCG.

With caching enabled Bald saves the names for each batch of lazy IR in
`.c2idx.0`, `.c2idx.1` and subsequent files. A hit requires the same
compiler identity, IR contents and recognized type dependencies. Bald
reassembles cached symbol lists in current input order and stages only
missing or changed members. A complete hit skips the indexing worker. With
`/time`, `pe-c2-index-reuse` means all batches hit and `pe-c2-index-worker`
means at least one needed a scan. A changed unused member can require
a scan without invalidating the generated code. An index of at least
16 KiB can save small changes in a `.delta` file up to one eighth of the
original size. The next larger update compacts the current membership.
Checksums cover each file independently. A missing patch costs a rescan.

Bald shares validated compiler PDB digests across batches on supported
local filesystems. Incremental debug replay can also use a checksummed
`.c2groups` table of section indices. The generated object and IPDB must
match the saved pair. Uncertain ownership still requires the normal
debug parser. A large PGD history (at least 64 KiB) can save the decoded
set of merged runs under a named cache base. Every profile-use link
still inspects the count directory and PGC headers, including renamed files.

Thin archives use paths relative to the library, including libraries
found through `/DEFAULTLIB`. For an indexed member, the selector sends the
driver a header offset and the driver opens the file on demand. A missing
indexed file is an error only when selected. Some versions of `llvm-ar`
omit the names of MSVC IR definitions from the index. Bald checks the
otherwise unindexed files for `/GL` headers and uses the same worker as
`/start-lib` to obtain their definitions. Such a library needs the
matching compiler even if code generation ultimately selects no IR.
`/WHOLEARCHIVE` reads every member. The explicit LINK backend
materializes thin inputs before linking.

The backend reports native overrides by input number and member offset.
Bald validates the offsets and splits those members out of the lazy
archive. When a weak default cannot satisfy an independent reference,
the backend records the name for a check after native library selection.
Ordinary links skip this check. Rebuild the automatic Wine companion and
Bald together. An explicitly supplied `--msvc-c2` helper receives the older
BC25 manifest and needs all IR libraries listed explicitly.

For competing tentative and initialized IR definitions, the initialized
definition supplies the compiler handle. In combined code generation,
pick-any definitions in `/GL` take precedence over native pick-any
definitions, including when the native object appears first. When a
selected native object also defines a template or inline function,
Bald marks the IR definition externally callable. Otherwise C2 can
specialize the function for a constant seen only in IR, breaking native
calls with different arguments. Conflicting strong definitions cause an
error.

When an earlier native `LARGEST` definition already satisfies native
callers, a later pick-any needs an IR reference to enter code generation.
The BC26 manifest reports those native leaders before C2 builds its live
set. An IR caller can still keep the competing definition alive. During
the final link, native leaders compete in input order. Each winner keeps
its own selection rule. The generated contribution competes last. Native
`LARGEST` wins a tie against either a generated pick-any or a generated
`LARGEST`, such as an RTTI-enabled virtual table. A native pick-any
yields to either generated definition regardless of size. Bald identifies
the combined object by its original input buffer.

With `/LTCG:OFF`, converted objects compete in input order. Bald groups
selected members with their original archive so that a later import
library cannot displace a selected local function. If both a code import
and its local definition are selected, Bald diagnoses the duplicate.
The first pick-any wins a tie. A later `LARGEST` replaces a pick-any
even if smaller.
Once a `LARGEST` definition wins, only a larger contribution can replace it.
In both modes a single `NEWEST` is accepted and a second one is rejected.
When a `SAME_SIZE` or `EXACT_MATCH` definition encounters another with the
same policy or a `LARGEST`, LINK compares the checksums recorded in the
section definitions. Matching checksums keep the first definition.
Bald reads the checksums during the existing COFF symbol walk.
These rules apply only when an actual MSVC compiler contribution is
present. Plain LLD, MinGW and GNU links retain their own selection rules.

For a function import, `hook` is executable code and `__imp_hook` is the
address slot read by an indirect call. A code import can satisfy both
names. A data import provides only its slot. When an anti-dependency
precedes a strong reference to a function, the backend looks for a code
import under the slot name. If necessary Bald requests that slot from a
default library. A real slot takes precedence over an anti-dependency.
An anti-dependency from the slot to its own function uses an imported or
local pointer, so callers never load instruction bytes as a pointer.

The automatic path infers console, GUI and wide entry points from active
definitions. A CRT reference can pull an application entry point from an
archive. Native startup routines in default libraries can reference further
`/GL` members. A startup library can supply its own native `DllMain` stub
before an unrelated lazy callback is selected. DLL tests check the effect
of the actual process attach callback.
For delayed imports, the compiler can select `__delayLoadHelper2` from IR
and the PE writer checks for the helper when an import survives. Tests
cover local and imported targets, anti-dependencies and the unload table.

The writer switches to bigobj above 0xfeff sections. It uses 32-bit
section numbers and 20-byte symbols and auxiliary records, preserving
both halves of associative COMDAT section numbers. The PDB reader
accepts bigobj input and can generate bigobj debug objects per module.

### Direct backend limits

- Direct [profile-guided LTCG](#profile-guided-ltcg) uses the MSVC driver syntax
  on Windows and under Wine. Bald checks the PGD format and target machine.
- The compiler ABI is undocumented. A crash inside C2 can terminate the
  Windows CLI. Embedded and Wine links isolate C2 in a worker.
  There is no automatic fallback to LINK.
- The selection pass handles ordinary indexed libraries, mixed archives,
  thin archives, `/wholearchive`, `/start-lib`, local exports and includes.
  The selection tests compare both input orders with LINK for inline
  functions, selectany arrays of different sizes, and mixed native and
  IR policies including SAME_SIZE, EXACT_MATCH, LARGEST and NODUPLICATES.
  Some conflicts cause LINK and Bald to reject the input.
  Coverage of CRT startup, delayed imports and C++ runtime libraries is
  most extensive on x64.
- The COFF writer stores long section and symbol names in one string
  table. The final PE truncates mapped section names to eight bytes.
  When offsets grow past 32 bits, Bald first tries placing the largest
  section or relocation block last. A full release link can also separate
  independent trailing `.data` and `.rdata` contributions into extra COFF
  objects. References to their external symbols remain relocations.
  Local edges, associative sections, code and COMDATs stay together.
  An inseparable object, a single oversized section and an oversized
  debug or incremental object still have to fit COFF's field widths.
  PE image limits are unchanged.
- The writer accepts legacy undefined weak externals and section class
  104. Full release generation can omit line metadata for function
  definitions, `.bf`, `.ef` and multi-slot `.file` records, preserving
  all symbol indices. Use LINK when those payloads must be preserved.
  Unrecognized auxiliary layouts are rejected.
- Use `--direct-c2` in the probe below to test automatic selection. The
  probe runs LINK for independent comparison builds and sets `BALD_C2_DLL`
  to the matching compiler for its staged-toolset tests.

## Microsoft LINK backend

Use the exact MSVC version and target tools that compiled the inputs.
This example uses PowerShell in the Visual Studio x64 Native Tools environment.

```powershell
$link = Join-Path $env:VCToolsInstallDir "bin\Hostx64\x64\link.exe"
cl /nologo /c /O2 /GL /Z7 /MD /EHsc main.cpp helper.cpp
bald-pe --flavor lld-link "--msvc-ltcg=$link" /debug:full /out:app.exe main.obj helper.obj
```

A CRT-free link with an explicit entry point also works.

```powershell
bald-pe --flavor lld-link "--msvc-ltcg=$link" /nodefaultlib /entry:entry /subsystem:console /out:app.exe caller.obj gl.lib
```

The [driver](../crates/bald-pe-driver-msvc/src/lib.rs) recognizes the
MSVC anonymous object class ID in direct inputs and library members.
For a link containing such objects, it stages the explicit inputs in a
private temporary directory and runs LINK with `/ltcg:incremental`,
`/ltcgout:generated.iobj` and a temporary output image. Giving LINK the native
objects, entry, exports and archive selection flags lets it discover
references and choose members without synthetic definitions. LINK still
does a link pass. Allow scratch space for the inputs, a second image and
the compiler's intermediate files. Bald consumes the optimized COFF object,
keeps the native inputs, rebuilds mixed archives with only their native
members and writes the requested PE image, import library and PDB. The
temporary image and any temporary PDB are discarded.

The explicit `--msvc-ltcg=<absolute path>` backend disables final image
replay. A link with only ordinary inputs skips LINK. On Windows an explicit
named cache can reuse LINK's generated object on deterministic, CRT-free
release executable links with only direct `/GL` inputs. For example,

```powershell
bald-pe --flavor lld-link "--msvc-ltcg=$link" --cache=stage /brepro /nodefaultlib /entry:start /subsystem:console /time /out:app.exe start.obj
```

Bald checks the command, response, inputs, compiler PDBs, LINK, C2 and
MSPDBCore before using `stage.mslinkobj`. On a hit `/time` reports
`codegen_passes=0`. Bald still links the native image. Missing or damaged
entries, changed keys and `--cache=0` require fresh generation. Archives,
debug or incremental output, PGD updates and implicit library search
stay on the ordinary path.

### Profile-guided LTCG

Bald can run C2 on Windows or through Wine and write both the training and
optimized PE images. Use a matching Visual Studio developer shell with
`pgort.lib`, the profiling runtime DLL and `pgomgr.exe` installed.
Run both links from the same directory. In PowerShell:

```powershell
cl /nologo /GL /O2 /c main.c
$flags = @('--flavor','lld-link','/LTCG','/PGD:app.pgd','/OUT:app.exe','main.obj')
bald-pe @flags /GENPROFILE
.\app.exe
bald-pe @flags /USEPROFILE
```

On Linux use the automatic Windows companion as for ordinary LTCG.
Set `BALD_C2_DLL` to the absolute host path to the selected `c2.dll`,
put `wine64` on PATH and pass host paths for the PGD and library directories.
The driver reads drive symlinks in `$WINEPREFIX/dosdevices` (default
`~/.wine/dosdevices`). It prefers Z: for database names when that mapping
covers the host path. The default Z: mapping to / also works before
Wine creates a new prefix. UNC paths and relative drive paths are unsupported.
Run the training executable under Wine with the matching runtime DLL.
Bald launches the toolset's adjacent `pgomgr.exe` under Wine for new counts.
With `LIB` set to the host CRT and SDK library directories, test this path using
`python scripts/probe-msvc-ltcg.py --direct-c2 --profile --bald target/release/bald-pe --wine-msvc-bin "$MSVC_BIN"`.

To optimize a Bald-trained application with Microsoft LINK, use the same
toolset and supply the original inputs and link options explicitly. In
the example above, you can replace the last command with the following.

```powershell
link.exe /LTCG /USEPROFILE /PGD:app.pgd /OUT:app.exe main.obj
```

Direct C2 training adds a compact `/pogo/linkinfo` record to the PGD.
It identifies Bald and records the command-line input names and MSVC
switches. Keep their spelling consistent across links. LINK checks options
such as `/OPT:REF`, and legacy `/LTCG:PGOPTIMIZE` also checks input names.
Retraining replaces a stale record in the same stream and leaves an
identical one alone. Before merging counts, both the command-line and
embedded PE linkers check the version 2 training record
for newly supplied link options such as `/OPT`, `/INCLUDE` and `/ENTRY`
(LNK1268). Legacy PGOPTIMIZE also checks input names (LNK1269).
Ordinary profile use and PGUPDATE allow renamed objects. Databases
without this record remain usable by Bald.
Bald updates the name map and MSF directory, releasing the old directory
pages so LINK can merge counts. The profile and counter streams stay in
place. For an older Bald database missing this record, repeat the
training link and collect fresh counts.

Run representative workloads on the instrumented image to create
`.pgc` files. `/FASTGENPROFILE` is also available. By default the database
uses the output path with a `.pgd` extension. The runtime receives the
database stem in UTF-8, including spaces and Unicode characters. Keep
matching counts beside the database for `/USEPROFILE`. Bald merges them
with the selected toolset's `pgomgr.exe` before invoking C2. You can leave
the count files in place between links. Bald skips launching the merger
when it finds no count files or can confirm every run was already merged.
Use `/time` to see `pe-c2-profile-merge` when Bald launches the merger
or `pe-c2-profile-reuse` when it reuses the existing profile.

For each version 20 count file, Bald checks the database signature and
compares the embedded run time and GUID with the merge records in PGD
stream 12 since the last `pgomgr /clear`. Replacing a file with fresh counts
under the same name still triggers a merge. Bald streams the directory,
opening one count file at a time regardless of the number of unrelated
files. A valid numbered count with another program's stem and a different
database signature can stay in the directory without starting the merger.
A matching signature still requires a history check even after a rename.
Bald reads history in chunks of at most 64 KiB across arbitrary MSF
extents. Unknown formats, ambiguous signatures and read errors fall back
to `pgomgr.exe`. Bald still rejects an untrained database.

Bald reads the MSF directory and the 288-byte profile header in stream 6.
Training always runs C2 and reads the stream 9 counter table directly
into the COFF object. Both paths check the version 44 format and target
machine. A version or machine mismatch reports the actual value before
Bald writes any changes. Update an older BC26 companion together with Bald.

For a project that may receive a different PGD version, pass
`"--msvc-ltcg=pgd-fallback:$link"` with the absolute path to a trusted Microsoft
LINK in the matching toolset. With automatic profile use or update,
Bald reads the MSF stream 6 signature and version before merging counts.
For a recognizable POGO header with a different nonzero version, LINK
owns the entire invocation and decides whether it supports that database.
Training, missing headers, invalid signatures and version 44 stay with
Bald. There is no retry after a failed link. The flag cannot be combined
with an explicit backend. Omit it to retain the direct error on unknown
versions.

On an automatic link using an existing profile, Bald can reuse
the generated object after selecting the current inputs. The selection
fingerprint covers the compiler, mode, database path, selected IR and
library resolution. C2 updates the database during optimization, so Bald
also records a checksum of the PGD streams after generation. A later
link computes the checksum after merging new counts and before C2 can
lock the database. Bald skips this read when there is no cached object.

C2 can move pages and increment the database age even on a cache hit.
Bald reads the current streams in bounded chunks, ignoring the old MSF
directory, physical layout and age. Changes to profile contents invalidate
reuse even if the file size and timestamps match.

Use `/time` to distinguish `pe-c2-reuse` from `pe-c2-codegen`. Native
edits still run the native link. The
private cache holds one object with the `.pgo` suffix under the usual
Bald cache path. Use `--cache=PATH` or `BALD_CACHE=PATH` to set the base
path for `.ltcg`, `.pgo`, `.c2sel`, `.c2idx.N` and digest files on automatic links. Set
the value to `0` to disable these files. The command line takes precedence.
This leaves explicit incremental output files alone. Keep the cache in a
trusted directory. Missing or damaged entries fall back to generation.
For full debug links the cache also checksums the section ownership
table. Bald can recreate the PDB and an explicit `/LTCGOUT` from a hit.
The private cache format is version 2. Older entries are replaced on
the next generation.

On Windows, `/Zi` reuse requires an absolute drive path to a PDB on a
fixed local NTFS or ReFS volume. The PDB may be outside the build tree.
Bald hashes each shared PDB once per path per selection or index batch
and holds a read guard while the compiler uses it. Unrecognized, remote,
missing or busy dependencies prevent a hit. Linux hosts translate absolute
Wine compiler PDB paths through the active drive mappings.

Bald passes the database and probe options during C2 initialization,
before C2 reads any IR. Like LINK, it uses `-pgi` for training and `-pgu`
for profile use, including both legacy optimization modes. Waiting until
`CodeGen6` can crash C2 during profile use on C++ applications such as
Ninja with `/MD`.

#### Incremental profile use

For repeated builds with edits, request incremental generation on the
optimized link. Keep the training link at full LTCG.

```powershell
bald-pe --flavor lld-link /LTCG:INCREMENTAL /USEPROFILE /OUT:app.exe main.obj
```

This also works with `/USEPROFILE:AGGRESSIVE`, `/LTCG:PGOPTIMIZE` and
`/LTCG:PGUPDATE`. The [incremental pair](#incremental-code-generation)
takes the place of the private profile object cache. After a code edit C2
can copy unaffected functions from the IOBJ. Inspect the compiler's
function counts to see how many it regenerated. A matching link
can skip code generation entirely. The native link still runs.

Bald merges pending counts before considering either kind of reuse.
It binds the pair to the optimization mode, absolute database path and
PGD stream contents left by C2. A change to any of these starts a fresh build.
Like LINK, Bald accepts `/LTCG:INCREMENTAL` during training but generates
all instrumentation afresh. It honors explicit `/LTCGOUT` without
publishing an IPDB. Use `/time` to see `pe-c2-full-instrumentation`.

The [Ninja test](../scripts/ci/msvc-profile-ninja.py) builds Ninja 1.12.1
with `/MD` and `/MT` on each complete x64 toolset on the runner. It runs
full and incremental profile use, checks reuse on unchanged links, then
edits a C++ function and checks partial recompilation and the new program
output. This covers MSVC 14.29, 14.44 and 14.52 on x64 and 14.44
on x86 and native ARM64.

#### Profile options

The training options take a comma-separated list. `/GENPROFILE` defaults
to `COUNTER64,NOEXACT,PATH,TRACKEH`. `/FASTGENPROFILE` defaults to
`COUNTER32,NOEXACT,NOPATH,NOTRACKEH`. Choose one counter width, `EXACT`
for thread-safe increments, `PATH` for path-sensitive counts and `TRACKEH`
for exception tracking. Each switch can override either set of defaults.
`MEMMIN` and `MEMMAX` set the training memory reservations in bytes.
The runtime and the database receive the same limits.

```powershell
$flags = @('--flavor','lld-link','/LTCG','/OUT:app.exe','main.obj')
bald-pe @flags '/GENPROFILE:EXACT,COUNTER32,PGD=Training Data.pgd'
.\app.exe
bald-pe @flags '/USEPROFILE:AGGRESSIVE,PGD=Training Data.pgd'
```

`AGGRESSIVE` favors speed over size. Use the same database for both
links. Specifying different names with `/PGD` and `PGD=` is an error.
Legacy `/LTCG:PGINSTRUMENT` (`PGI`), `/LTCG:PGOPTIMIZE` (`PGO`) and
`/LTCG:PGUPDATE` (`PGU`) select generation, optimization and update
respectively. Update asks C2 to match existing counts with changed code.

For the explicit Microsoft backend add
`"--msvc-ltcg=$((Get-Command link.exe).Source)"` to `$flags` for both links.
Microsoft LINK then owns the entire final link, including the PE image,
PDB and profile database. Bald translates lazy inputs and optional roots
and leaves toolset-specific profile extensions to LINK.
Use native LINK paths and options. Bald rejects additional double-dash
options. LINK manages its own incremental state for profile use.
Microsoft LINK owns image publication for these requests. Long argument
lists use a private UTF-16 response file. Thin archives and groups have
stable staged names across profile phases. Keep the working directory,
temporary root, target name and argument positions stable. A conflicting
live staging directory is an error.
An explicit `--msvc-c2=<helper>` can train and optimize with a current
BC26 companion. Use the same toolset as the inputs and set up its
`pgomgr.exe` alongside C2. Legacy BC25 helpers and `/LTCG:OFF` cannot
perform PGO.

### Image reuse after selection

For example, run the following command twice with the same inputs.

```powershell
bald-pe --flavor lld-link /LTCG /Brepro --cache=app.cache /time /out:app.exe main.obj
```

Only explicit deterministic one-shot links through automatic C2 with a
named cache are eligible. The linker still loads inputs, resolves library
requests, merges pending counts and checks the generated code. Training
always runs. The `.c2image` record covers the command, working directory,
linker, compiler identity, selected COFF bytes, imports, resources and
destinations. Bald verifies output contents before skipping layout and
writing. Deleting or changing an output requires another native link.
Compiler PDB searches include missing candidates and the contents of
the resolved file. Unknown switches, untracked dependencies and
diagnostic requests can prevent a hit. Use `--cache=0` to disable reuse.

`pe-c2-image-replay` reports a hit. The `/time` counters distinguish C2
generation requests, indexing workers and members, index payload and
header writes, compiler PDB content reads during lookup, conversions,
buffered IPDB bytes and native output work. They describe work in the
specified phase. They do not measure total process I/O or elapsed speedup.

### Libraries and debug information

MSVC can encode CRT dependencies in the IR. The native object generated by
LINK can omit them. The driver passes the original search directories
(including `/libpath` and `LIB`) to LINK and requests `/verbose:lib` in English.
It replays the discovered library basenames in search order through Bald's
normal `/defaultlib` processing. Global `/nodefaultlib` disables this.
The driver stages the already loaded `/def` bytes so export roots are visible
during optimization.

Use `/Z7` for embedded CodeView or `/Zi` with a compiler PDB available
at link time. Request the final PDB with `/debug:full`.
An incremental object can contain many independent `.debug$T` streams.
The [MSVC debug reader](../crates/bald-pe-msvc-ltcg/src/lib.rs) checks
the format of C2's temporary `.ipdb`, associates the function and data
records with modules, and builds a debug-only COFF input per module.
The PDB writer resolves cross-module references as on the direct backend.
PDB relocation and dead-code filtering use the original object's local
symbols, COMDAT associations and final placements. The collector locates
the shared owner once and validates each module's section numbers.
Each generated section is a PDB contribution of the module that has its
symbols, as with LINK: a debugger looks for an address's lines there.
Sections with neither symbols nor an associated parent stay with the IOBJ.

### LINK backend limits

- The [IPDB reader](../crates/bald-pe-msvc-ltcg/src/ipdb.rs) recognizes
  x64 layouts 0x41b (19.16.27054), 0x41f (19.29–19.44, 19.50 and 19.51)
  and 0x420 (19.52–19.53). Format 0x41f has three x64 record layouts.
  The reader checks table spans against target-specific record sizes.
  ARM64EC uses 56-byte module records in 19.29–40, 60 in 19.41–44 and 64
  in 19.52. On newer 0x420 producers Bald can recognize an existing
  layout if the counts and 16-byte alignment of all three tables imply
  unique, supported record widths for the target. For an unknown layout, a separate C2 owner map can supply
  module assignments without interpreting the tables. Bald excludes
  these assignments from IPDB replay. LINK needs a known layout when
  there is no separate owner map.
- Discovery recognizes the 14 LINK search messages in the VS 2022
  14.44 language packs, including forms with the filename first.
  Use UTF-8 or BOM-marked UTF-16. Bald also detects unmarked UTF-16LE
  starting with six ASCII characters. Legacy code pages and new message
  formats may still require English output.
  Bald checks for conflicting basenames and verifies the resolved path
  against LINK's search. Keep the search paths in sync. Under Wine use
  host paths for Bald's library directories. For mapped paths Bald prefers
  exact spelling and accepts a unique simple Unicode case match for
  each directory or filename. It verifies the resulting library path. Several
  matches without an exact spelling are ambiguous.
- Explicit LINK requires ordinary private archives. On Windows with a
  standalone `/GL` input and a complete multi-member thin index, Bald
  asks LINK which slots it needs. Temporary objects advertise each
  member's indexed names and request distinct unresolved symbols.
  Bald replaces selected slots with their real bodies and repeats the
  search while new dependencies or roots remain. A chain of ordinary
  undefined references with unique providers in the same archive can
  be staged in one search pass. The members remain lazy during the
  final link. Duplicates, weak references, common symbols, new defaults
  and missing candidates can require more searches.
  No search object reaches the real link. Selecting a missing member
  fails. Other complete indexes use eager packaging and tolerate absent
  unused members. Incomplete indexes and `/wholearchive` require every
  member. Groups use LINK in librarian mode.
- Optional roots and globs include command-line defaults and native
  object directives. Staged LTCG and LINK-owned PGO follow LINK's
  library search for additional defaults, including ones requested by
  newly selected members. On Windows a private response file and an
  unresolved root stop discovery before code generation. The real
  pass checks for further search changes. The ordinary staged backend
  reports `codegen_passes` with `/time`.
  Only the final invocation receives profile options and user output
  paths. Bald reads the first linker member of indexed libraries for
  their names. Use `/time` to report librarian launches, member copies,
  largest staged batch, selection passes and skipped members.
- The [Windows matrix](../.github/workflows/msvc-pgo.yml) runs for
  matching main pushes and pull requests. To repeat it manually, run
  `gh workflow run msvc-pgo.yml --ref main`. The x64 and ARM64 builds
  produce binaries once for the project and cross-host tests. The
  MSBuild LZ4 release test uses `/DEBUG:FULL`. In full debug generation
  C2 may omit the owner of a static function. Bald checks the procedure ID and name
  against every module, including `/Zi` compiler PDBs at their recorded
  paths. It validates the GUID and age and reads the IPI stream once
  per server on demand. All procedure records must agree on one module.
  When modules share a compiler PDB, the same ID can occur in several
  files. For that case the known owners of executable sections must
  follow input order, and the closest known assignments on both sides
  must agree on a module that uses that PDB. At the beginning or end,
  the first or last module number supplies the outer bound. Inferred
  owners never extend those bounds. Conflicting matches, missing types and
  precompiled type prefixes cannot establish ownership. Use explicit Microsoft LINK for ambiguous
  debug PGO inputs.
- This toolset's documented LINK options expose the incremental object
  through `/LTCGOUT` and still perform image layout. The backend exports
  below give no supported code-generation-only interface. The direct C2 backend uses a private
  interface to avoid the extra link pass.

## End-to-end probe

Run [probe-msvc-ltcg.py](../scripts/probe-msvc-ltcg.py) to compile small
CRT-free C examples, link them and check their process exit codes. The probe
keeps input files, logs and images in a fresh directory. Omit `--backend`
to run only the independent code generation and replay controls.

```powershell
python scripts/probe-msvc-ltcg.py --bald target\debug\bald-pe.exe --backend "$link" --runtime --pdbutil llvm-pdbutil.exe
```

On x64 automatic `/LTCG` also tests weak externals, conflicting
definitions, library discovery and reuse across edits. The per-file
probe compares the entry point with LINK and checks that combined
compilation can still fold the call chain. Add `--runtime`
for CRT startup, delayed imports and mixed C++ templates with RTTI and
shared inline storage. Add `--bigobj`
with `--pdbutil` to compile 34,000 functions across 17 `/GL /Z7` modules,
call through a native function table and compare PDB counts against LINK.

```powershell
python scripts/probe-msvc-ltcg.py --bald "$bald" --direct-c2 --pdbutil llvm-pdbutil.exe --bigobj
```

On Linux use a Linux Bald binary and a working wine64 environment with the
usual Z: drive mapping to /. Export MSVC_BIN pointing to the Hostx64/x64
directory. Pass the absolute path of an executable launcher to Bald.

```sh
launcher=$(mktemp)
cat > "$launcher" <<'EOF'
#!/bin/sh
exec wine64 "$MSVC_BIN/link.exe" "$@"
EOF
chmod +x "$launcher"
python scripts/probe-msvc-ltcg.py --wine-msvc-bin "$MSVC_BIN" --bald target/ci-test/bald-pe --backend "$launcher" --rounds 9
```

For the C++ test add `--runtime`, with `INCLUDE` configured for CL and
`LIB` for Bald. Add `--pdbutil llvm-pdbutil` to check source files, line
ranges, publics and the PDB GUID and age against the image. Add
`--zlib /path/to/zlib-1.3.1` to build the library and run its example.
To exercise Windows process creation under Wine, supply a Windows build
of Bald and set `--backend` to the host path of the actual link.exe.
The [Windows acceptance workflow](../.github/workflows/ci-windows.yml)
runs the C, C++ and PDB probes in its release job. If the installed
14.44 toolset has a different C2 patch, that job downloads the matching
[Hostx64 tools](../scripts/ci/msvc-ltcg-tools.py) from Microsoft into a
private directory, verifies the VSIX hashes and prepends it to PATH
for the direct C2 tests. The installed CRT headers, libraries and SDK
remain in use.

For x86 and ARM64 select matching target tools and use `--pdbutil`
without `--rounds` or `--runtime`. Windows runs x86 and native ARM64
entries directly. On Linux and with Hostx64 targeting ARM64 install
Unicorn 2.1.4 in the Python environment to emulate the CRT-free entry.

To exercise the target CRT, select the matching tools and x86 or ARM64
libraries in a Visual Studio cross tools prompt. Build into a new directory
and run the images on a Windows host that supports that architecture.

```powershell
python scripts/probe-msvc-ltcg.py --bald "$bald" --direct-c2 --pdbutil llvm-pdbutil.exe --cross-runtime images
./scripts/ci/run-ltcg-cross.ps1 images
```

The Windows workflow runs the x86 images on Windows Server 2025 and
transfers only the ARM64 test executables to Windows 11 on Arm. Both
sets cover a C++ caller with the dynamic and static CRT, a lazy
`/start-lib` input, per-file conversion and incremental links with
a static library. The
[native ARM64 job](../scripts/ci/windows-ltcg-arm64.ps1) also builds
and runs this suite with the ARM64 linker and native compiler.
Replacing a member changes the expected sum
and process exit code from 42 to 46. The PDB must record the current
checksum of that source, even when C2 inlines the entire function.

### Application benchmarks

Use Python 3.12 or later in an x64 Native Tools environment.

```powershell
python scripts/probe-msvc-ltcg.py --bald "$bald" --direct-c2 --benchmark-projects --rounds 8
```

This downloads SHA-256 checked releases of zlib 1.3.1 and Ninja 1.12.1
and compiles them with `/O2 /GL /MD`. It compares fresh links with
both full and incremental LTCG on LINK and Bald. Each gets a warmup and
rotates through all four positions. Timings include process startup and exclude
compilation, PE verification and execution. Every zlib executable must
pass the compression example. Every Ninja executable must report the
expected version and dry-run a build. A separate two-way comparison
reuses one output name per linker and alternates order. Each measured
link must report either whole-object reuse or a C2 count showing at least
99% of functions reused. Under Wine, C2 occasionally regenerates one of
Ninja's 4,305 functions on unchanged inputs. The smaller controlled test
requires zero regenerated functions.

A third comparison alternates two precompiled versions of Ninja's
`--version` handler at the same object path. Each edit must change the
executed program and reuse at least 99% of the functions. The reported
edit times exclude compiling and replacing the input. A separate check
changes a native version string, then requires full object reuse on the
next identical link.

Add
`--pdbutil llvm-pdbutil.exe` to compare full and incremental debug links
of zlib with separate LINK reference builds and verify a real edit. The
same option rebuilds Ninja with `/Z7` after the release benchmark, times
alternating full links with `/DEBUG:FULL`, checks the executables and
compares the PDB line, procedure and inline-site counts and the procedure
owners in Ninja objects. The focused workflow runs these tests on its
pinned toolset, then validates the runner's newest complete x64 toolset.

### Upstream project builds

From an x64 Native Tools prompt with Python 3.12 or newer, run one project
per invocation. Each test stages a private copy of Bald as `link.exe` in a
temporary directory and checks the SHA-256 of the upstream source archive.

```powershell
python scripts/windows-ltcg-projects.py "$bald" cmake
python scripts/windows-ltcg-projects.py "$bald" msbuild
python scripts/windows-ltcg-projects.py "$bald" sqlite --rounds 4
python scripts/windows-ltcg-projects.py "$bald" cpython
python scripts/windows-ltcg-projects.py "$bald" openssl
python scripts/windows-ltcg-projects.py "$bald" llvm
python scripts/windows-ltcg-projects.py "$bald" vcpkg --rounds 4
```

The LZ4 1.10.0 tests select Bald through CMake's `CMAKE_LINKER` with Ninja
and through MSBuild's `LinkToolPath` with the VS2022 solution. They check
the commands and round-trip a source file through the resulting CLI.
The SQLite 3.50.4 test generates the amalgamation with NMake and compiles
it once. It alternates full LTCG links with LINK and Bald, excludes the
warmup pair and checks full-text search, math and database integrity for
every executable. The CPython 3.13.7 test builds the bootstrap utility,
core DLL and interpreter with zlib 1.3.1. The
OpenSSL 3.5.4 test uses Perl and NMake for a static build without assembly
and checks the CLI against a known SHA-256 digest.

The LLVM 19.1.7 test builds three tools with CMake and Ninja. It verifies
the staged linker path and LTCG flags in the build logs, demangles an MSVC
name with `llvm-undname`, and round-trips a function through `llvm-as` and
`llvm-dis`. This covers the libraries needed by those tools, including
LLVM Core, Support and the bitcode reader and writer. LLVM's optional
DIA reader is disabled because the runner lacks the ATL headers it needs.
The separate Bald PDB checks still run.

The [vcpkg sample](../scripts/msvc_ltcg_vcpkg.py) uses the 2026.10.16
registry and an isolated release triplet with static libraries, the dynamic
CRT and the active v143 compiler. It disables binary caching, reads the
install list for each port and checks for x64 MSVC `/GL` members at archive
boundaries. The [C++ consumer](../scripts/ci/vcpkg-ltcg.cpp) calls APIs from
Brotli, bzip2, cJSON, Expat, fmt, libogg, libpng, libyaml, LZ4, pugixml,
TinyXML-2, xxHash, zlib and Zstandard.

Both linkers receive the same installed archives and consumer object.
The sparse mode uses a [native C caller](../scripts/ci/vcpkg-ltcg-sparse.c)
that needs only zlib. The lazy mode uses the full C++ consumer. Both select
members on demand with `/OPT:REF,ICF`. The whole mode links the full consumer
with `/WHOLEARCHIVE` on each package library and `/OPT:NOREF,NOICF`.
The default mode names each package through `/DEFAULTLIB` and locates it
with `/LIBPATH`. The warm mode repeats this test with `/LTCG:INCREMENTAL`
and checks for at least 99% reuse after the warmup.
Each mode alternates the linker order, discards one warmup pair and runs
every executable. Only the warmup uses `/time` (Bald) or `/time+` (LINK).
Bald reports input preparation (`pe-ltcg-inputs`), compiler setup and member
selection (`pe-c2-load`), the generator call (`pe-c2-codegen`) and in-memory
COFF construction (`pe-c2-coff`). An external helper reports a single
`pe-c2-helper` phase. Timings cover only the link commands. vcpkg builds the
input archives with its normal tools. The comparison covers the final
consumer links.

### Native Windows x64 results

The [release reuse run](https://github.com/kevinheavey/bald/actions/runs/50228779159/job/154916151820)
used the optimized ci-test profile on Windows Server 2025 with MSVC 14.44.
Each cell gives median milliseconds for Bald / LINK over eight rotating
rounds, including process startup. Every image was checked and executed.
Fresh incremental links start with no compiler state. Unchanged links
repeat the incremental command in the same output directory.

| Project | Full | Fresh incremental | Unchanged incremental | Full with PDB |
|---|---:|---:|---:|---:|
| Ninja 1.12.1 | 4823 / 4862 | 4611 / 4654 | 192 / 448 | 5071 / 5092 |
| zlib 1.3.1 | 964 / 976 | 824 / 839 | 39 / 71 | — |

Bald reused the complete verified object in all 16 unchanged links.
LINK reported recompiling one of 4,305 functions on two Ninja links and
zero in the other rounds. The full Ninja debug comparison matched 614
line ranges, 1,300 procedures, 13,206 inline sites and 1,216 procedure
owners. Small timing differences on fresh links can vary between runs.

A [second run with code edits](https://github.com/kevinheavey/bald/actions/runs/50238509935/job/154948450836)
measured Ninja at 405 / 430 ms after replacing the version handler.
Both linkers regenerated one or two of the 4,305 functions in each
round. On that same runner the full link took 2,969 / 2,938 ms and
the unchanged link took 147 / 297 ms. Compare within a run since the
speed of the hosted machines varies.

The [focused Windows job](../.github/workflows/ci-msvc-ltcg.yml) builds
`bald-pe` without the LLVM adapter on pushes to `ci-ltcg/**`. It shares
[the probe script](../scripts/ci/windows-ltcg.ps1) with Windows acceptance.
In the [Windows Server 2025 run](https://github.com/kevinheavey/bald/actions/runs/50102020126)
both backends passed the archive, callback, DLL, PDB and C++ runtime tests
with MSVC 14.44.35207. Direct C2 matched LINK on 44 successful weak links
and 15 expected rejections. The bigobj test validated the image and unwind
data and found 34,000 line ranges in each of the two PDBs. That run used
a debug build.

The focused job now uses an optimized build. It runs 14.44 with the CRT
and stages 14.35, 14.50, 14.51 and 14.52 for CRT-free direct C2 probes.
Those cover both weak search rules and all direct x64 IPDB layouts.
The 14.50 run passes the 14.44 compiler to `--incompatible-cl` to check
that both linkers reject the mismatched inputs without leaving an image.
Timed rounds rotate link order for small direct and archive inputs.
The medians include process startup and exclude building and running the
test programs. Use them as a smoke test, not an application benchmark.

The [optimized Windows Server 2025 run](https://github.com/kevinheavey/bald/actions/runs/50107258832)
passed on all five toolsets, including the negative 14.50/14.44 test.
Each cell gives median milliseconds for direct objects followed by the
archive case. The build used the ci-test profile with opt-level 2.

| Toolset | LINK /LTCG | LINK /LTCG:INCREMENTAL | Bald direct C2 |
|---|---:|---:|---:|
| 14.35 | 34.69 / 33.29 | 42.79 / 41.28 | 43.46 / 40.29 |
| 14.44 | 37.82 / 39.75 | 45.71 / 45.03 | 45.93 / 46.26 |
| 14.50 | 37.94 / 38.68 | 47.47 / 45.01 | 47.67 / 47.21 |
| 14.51 | 39.17 / 38.83 | 47.80 / 45.96 | 47.70 / 47.17 |
| 14.52 | 41.23 / 41.43 | 50.63 / 47.70 | 50.21 / 49.01 |

### In-process Rust backend on Windows

The [Windows Server 2025 run](https://github.com/kevinheavey/bald/actions/runs/50128020415/attempts/2)
tested automatic `/LTCG` with the DLL selected for each toolset. It passed on
14.35, 14.44, 14.50, 14.51 and 14.52, including rejection of mismatched
14.50/14.44 objects. The separate compiler-bound Rust companion passed
validation with C2 19.52.37032.0. Here are the 14.44 median milliseconds
over eight rounds with fresh output paths.

| Input | LINK full | Bald full | LINK incremental LTCG | Bald incremental LTCG |
|---|---:|---:|---:|---:|
| Small direct objects | 45.97 | 37.43 | 51.90 | 43.08 |
| Small archive | 46.12 | 38.39 | 52.92 | 42.01 |
| zlib 1.3.1 example | 1084.21 | 1088.87 | 895.49 | 881.59 |
| Ninja 1.12.1 | 5319.32 | 5369.54 | 5088.70 | 5109.99 |

In this run the small direct link saved 8.54 ms relative to LINK.
The full application medians were within 1% of LINK. The samples overlap.
Compare within each run because runner performance varies.

A separate Wine 10.0 comparison used the same Windows Bald binary for
both paths, alternating the prior BC25 C++ executable and the in-process
Rust backend. Over eight measured rounds after warmup, medians fell from
233 to 221 ms for the small direct link, 884 to 814 ms for zlib, and
4368 to 4265 ms for Ninja. These include Wine process startup.

### Earlier subprocess results on Windows

Before moving C2 in process, the [BC25 run](https://github.com/kevinheavey/bald/actions/runs/50118462363)
used the same optimized profile. On MSVC 14.44, median link times in
milliseconds over eight rounds after a warmup were

| Input | LINK full | Bald full | LINK incremental LTCG | Bald incremental LTCG |
|---|---:|---:|---:|---:|
| Small direct objects | 37.57 | 40.19 | 44.15 | 46.91 |
| zlib 1.3.1 example | 979.91 | 998.90 | 851.25 | 833.33 |
| Ninja 1.12.1 | 4876.09 | 4946.37 | 4718.65 | 4758.65 |

Full generation saved 6.72 ms on the small Bald link. Incremental generation
saved 166 ms on zlib and 188 ms on Ninja. These are fresh links with
different C2 optimization strategies. The benchmark measures link time
and checks correctness. It does not measure runtime performance.

In the [first six-round run](https://github.com/kevinheavey/bald/actions/runs/50114995480),
full LINK and Bald took 3779.85 and 3834.43 ms on Ninja. Bald was about
1.4% slower on Ninja in both runs. The zlib ordering changed between runs.
The first run had full LINK samples from 862 to 1860 ms on zlib. Consult
the individual samples in the logs before drawing conclusions about small
differences on a shared runner.

The eight-round job also passed the five-toolset checks and separately
built and validated the runner's newest x64 helper with C2 19.52.37032.0.
Under Wine, the compiler-bound helpers for unlisted 19.31.31108.0,
19.51.36264.0 and 19.52.37035.0 passed the direct, archive, weak, runtime,
bigobj, PDB and zlib probes. The 19.51.36264.0 helper rejected 19.51.36263.0.
The standard helper rejected 19.51.36264.0 and ran a fresh full zlib link
on each of the 21 x64 builds in its table.

### Hostx64 version sweep under Wine 10.0

All 21 x64 builds in the table above passed the three-module debug tests
with embedded CodeView and a shared type-server PDB, the C++ runtime
tests with matching headers and libraries, and the 34,000-function bigobj
test. The weak-symbol probes matched the corresponding LINK on 59 cases
per build. Seven toolsets through 14.35 accepted 45 and rejected 14.
The remaining toolsets accepted 44 and rejected 15.

The zlib 1.3.1 example ran in release and debug builds on each toolset.
For each version, Bald and LINK agreed on the PDB line range, procedure
and inline site counts. LLVM 19's `llvm-pdbutil dump -l` can repeat lines
when the next module has no debug stream. For example, the dump of the 14.29 LINK
PDB repeated a guard dispatch range under four oldnames modules.
Dumping each affected module individually confirmed that it had no
lines. The probe excludes modules marked with stream index 65535.

With a 14.44.35230 caller and backend, both linkers accepted a callee
built by 14.44.35217 or 14.43.34810. Both rejected 14.50, 14.29 and
14.16 callees. Both also rejected a 14.50 caller paired with 14.44,
14.51 or 14.53 and a 14.29 caller paired with 14.44 or 14.16. Neither
successful combination implies general compatibility across releases.
The 14.16.27054 LINK backend passed the C, DLL and debug probes.

A paired timing check used the same optimized Linux linker, the same
14.44.35230 zlib inputs, and optimized helper builds before and after the
version changes. The command used the direct C2 backend and a fresh output
name, with the repository test setting disabling incremental layout.
After two warmup pairs, the first 20 pairs gave medians of 738.3 and
756.8 ms. A repeat with 40 pairs gave 689.9 and 689.3 ms. Each helper
was faster in 20 of those pairs. Both runs alternated the order, included
Wine startup and excluded compilation and execution of the output.
These measurements cannot rule out small differences.

### Results with MSVC 19.44.35230 under Wine 10.0

The direct C2 and LINK backends both passed the integrated probe. A
Wine process and DLL trace of a direct archive link showed the helper
loading `c2.dll` and no `link.exe`. The linked program returned 42.

The follow-up probe exercised 21 exact versions of the Hostx64 toolset
across x64, x86 and ARM64 under Wine. For the two cross targets the tests
used Unicorn to execute the CRT-free entry point. A separate 17-module
test checked the result before and after a data edit on all 42 cross-target
combinations. The Windows workflow separately exercises real C++ programs
on x86 and ARM64 with the installed compiler, outside that version sweep.

The x64 weak-symbol probe matched LINK for 44 successful links and 15
rejected inputs. It checks the exit codes and import tables of both images,
including calls to `provider.dll!hook` (61), a local function (17) and a
fallback function pointer (19). Negative tests cover unresolved names,
conflicting defaults and duplicate definitions involving import thunks.

A separate synthetic native caller used a bare anti-dependency without
a matching import slot. LINK 19.44 emitted a branch to the PE image base.
Bald retained the callable fallback. The probe excludes this malformed
LINK output from the executable comparisons.

The large x64 test returned 42 and produced 34,000 procedure records
and 34,000 line ranges with both backends. The direct C2 object had
136,034 sections. Of its associative COMDATs, 3,750 named a parent
above section 65,535.

The probe passed with a native caller, an all-`/GL` link,
native data, a native callback, pure and mixed libraries, an unused
library, and a DLL export exercised by a separate native client. Changing
the implementation at the same input path changed the exit code from 42
to 62. Both a missing callback and forced extraction of an unused member
with `/wholearchive` produced the expected unresolved symbol and no image.

With the Windows 10.0.26100 SDK, x64 C++ tests exercised `std::vector`,
`std::accumulate`, `printf` and `GetCurrentProcessId` with both `/MD` and
`/MT`. Both returned 42. The `/MD` PDB passed LLVM inspection. zlib 1.3.1
(15 library objects plus its example, `/O2 /GL /Z7 /MD`) passed the example
in release and debug links. Its output matched the Microsoft-linked
reference. Both PDBs had 222 line ranges, 222 procedure records and
253 inline sites according to LLVM. These counts do not establish that
every debugger operation works. Separate probes exercised DLL exports
by `/export` and `/def`.

On all three targets the debug test retained three line ranges with
`/opt:noref` and one with `/opt:ref`. LLVM reported the expected GUID and
age for each image. Both Linux and Windows x64 builds of bald-pe passed
under Wine, including the three-module `/Zi` case. The x86 and ARM64
entry points each returned 42 in Unicorn. Native Windows execution of those two
targets remains unverified.

Median wall time across nine links per case on Linux x64, using the
optimized `ci-test` build of bald-pe with `--no-default-features` and
MSVC 14.44.35207. The probe rotates the command order and uses new output
paths. Timing includes the Wine launch and excludes compilation, PE
validation and execution. Each timed image returned 42.

| Input | LINK `/LTCG` | LINK `/LTCG:INCREMENTAL` | Bald with LINK |
|---|---:|---:|---:|
| Native caller and two direct `/GL` objects | 144.26 ms | 148.02 ms | 149.71 ms |
| Native caller and three-member `/GL` library | 135.66 ms | 139.24 ms | 138.03 ms |

Wine startup and run-to-run variation matter at this scale. These tiny
tests establish compatibility only. In a separate seven-run check of
the archive code generation command, LINK took a median 363 ms with
`/out:NUL` and 172 ms with a private temporary image. The driver therefore
uses a temporary image. The controls below still exercise `/out:NUL`.

### Direct C2 weak selection timings

The following comparison used the Linux x64 development build of Bald,
an optimized Hostx64 helper and Wine 10.0. Each row compares the earlier
BC22 pair with BC23 on the same precompiled inputs. The driver ran with
`--no-fork` to include teardown and child CPU time. Each pair ran once
to warm up, then 21 times in alternating order. Times are medians in ms.

| Input | Earlier wall | Updated wall | Earlier CPU | Updated CPU |
|---|---:|---:|---:|---:|
| Native caller and three-member IR library | 172.81 | 181.97 | 157.85 | 163.90 |
| Same with a 64 MiB native debug section | 207.54 | 160.49 | 191.40 | 148.73 |
| Weak library search with a mixed archive | 181.99 | 181.99 | 162.51 | 163.67 |
| zlib 1.3.1 and example | 723.63 | 743.94 | 2052.74 | 2150.59 |

The large native input exercises the cost of staging a copy of bytes
that only Bald needs. Its paired wall times showed a consistent reduction.
For the other rows the 95% sign-test intervals for the median paired
wall time difference included zero. These runs cannot rule out a small
regression. CPU time can exceed wall time when C2 uses multiple threads.

A separate helper-only probe supplied 50,000 native weak records,
rotating search policies 1 through 3 with a defined fallback for each.
It included manifest parsing and compiler startup but omitted code
generation and final linking. Over 15 alternating pairs the median
wall time went from 345.38 to 342.73 ms and CPU time from 321.22 to
319.00 ms.

### Import thunk selection timings

Repeating the 21-pair comparison with BC23 and BC24 on the same host
gave median times of 166.87 and 161.56 ms for the native caller and IR
archive, 164.74 and 171.65 ms for the mixed archive, and 705.75 and
696.72 ms for zlib. The paired differences were noisy in all three
tests. With 50,000 weak records rotating through all four policies, the
helper-only medians over 15 pairs were 312.95 and 321.87 ms.

## Independent code generation and replay controls

### MSVC 19.44.35230 under Wine 10.0

[probe-msvc-ltcg.py](../scripts/probe-msvc-ltcg.py) ran on Linux x64 with
the Visual Studio 2022 x64 toolset and the Linux bald-pe 1.1.0 release.
All eight Windows processes returned 42 under Wine. These are small CRT-free
C programs. They use real MSVC code generation and no emulator placeholders.

| Case | Microsoft LINK | Bald |
|---|---|---|
| Direct `/GL` objects | Original LTCG executable and native replay passed | Native replay passed |
| Archive of `/GL` objects | Original LTCG executable and native replay passed | Native replay passed |
| Explicit root and callback | Produced an optimized object with `/out:NUL` | Direct executable and client of an exported DLL function passed |

For the first two cases, a native caller needs f, which calls g in a
different translation unit. LIB indexed f alone in a one-member library
and f, g and unused in a three-member library. The unused member refers to
a missing function. LINK reported generating two functions. Inspection of
the direct `.iobj` showed that f computed 2*x+2 without calling g.
Each replay sees only the native caller and the [incremental object](https://learn.microsoft.com/en-us/cpp/build/reference/ltcgout)
renamed to `generated.obj`. The control uses LINK with `/ltcg:off`.

The third case is the useful separation point. LINK gets the library,
`/include:f`, a native stand-in for bump and `/dll /noentry /out:NUL`.
The optimized f doubles its input and tail-jumps via a REL32 relocation
to bump. Only then does the probe compile the caller and actual callback.
Bald links these with the generated object, once directly and once with f
exported from a DLL. The stand-in would give 30. Both final programs gave
42. The intermediate LINK still performs linker work even with output sent
to NUL.

### Symbol discovery in the replay control

We supplied the root and callback by hand. LIB's index gives definitions.
It does not tell Bald that f references g and bump. The compiler backend
exports `DllGetObjHandler`, `InvokeCompilerPass`, `InvokeCompilerPassW`,
`AbortCompilerPass` and `CloseTypeServerPDB`. Their names do not establish
a supported interface for driving the backend independently of LINK.

## Earlier Linux tests using pre-existing incremental objects

[verify-ltcg-iobj.py](../scripts/verify-ltcg-iobj.py) ran with the Linux x64
[bald-pe 1.1.0 release](https://github.com/kevinheavey/bald/releases/tag/v1.1.0),
GNU nm and Unicorn. Each test links a new COFF caller with a relative branch
to one definition in a whole, unmodified `.iobj`. Bald's PE verifier checked
all three images. All twelve calls returned the expected values.

| Input | Architecture | Function | Inputs 0, 5, 9, 100 | Placeholder symbols |
| --- | --- | --- | --- | ---: |
| test3 | x64 | std size conversion | 0, 5, 9, 100 | 478 |
| TicTacToeMFC | x64 | ATL checked addition of 37 | 37, 42, 46, 137 with success status | 230 |
| DarkVoxel2 | x86 | Clamp between 2 and 8 | 2, 5, 8, 8 | 303 |

The original CRT, SDK and application dependencies are absent. The test
supplies inert data definitions for unrelated external symbols and maps only
the linked code and scratch memory into the emulator. Access to a placeholder
would fault. No sample runs as a native application. These checks cover
relocation and execution of the selected functions only.

A separate Wine 10.0 run exercised the x64 ATL addition using a new caller
that allocates shadow space, calls the original function through a REL32
relocation and returns the sum as its process exit status. All four exit
codes matched the table. The entry code and target function bytes were
checked before execution. The PE had no import table or TLS callbacks.
This run still used placeholders and a pre-existing cache. It did not run
MSVC or the original application.

The x86 clamp function is decorated as stdcall but reads ECX, EDX and one
stack argument, then returns with `ret 4`. A conventional stack-only call
gave incorrect answers. Microsoft documents [custom calling conventions for
x86 LTCG](https://learn.microsoft.com/en-us/cpp/build/reference/ltcg-link-time-code-generation).
The backend must see all external callers and exports before optimizing.
Even if a cached function name survives, its old calling convention can be
wrong for a new caller.

Reproduce from the repo root with GNU nm, uv and a Bald binary. The script
checks SHA-256 for each input before invoking any object tools. Keep the
samples outside the checkout.

```sh
samples=$(mktemp -d)
base=https://raw.githubusercontent.com
curl -fsSL "$base/koglecki/symulator_odkurzacza/b8110978212d1a7a45119322f1bd4e70d84b7fb9/x64/Release/test3.iobj" -o "$samples/test3.iobj"
curl -fsSL "$base/FATGTOFF/C_Plus_Plus/8cc0d1c96cc825e2a5cdcd07b47b56f3fabb25cf/TicTacToeMFC/x64/Release/TicTacToeMFC.iobj" -o "$samples/TicTacToeMFC.iobj"
curl -fsSL "$base/noexcept2005/DarkVoxel2/85a0a8efff7367fb992f13f31801eb2b7370f2fa/Release/DarkVoxel2.iobj" -o "$samples/DarkVoxel2.iobj"
uv run --no-project --script scripts/verify-ltcg-iobj.py --bald target/debug/bald "$samples"
```

## What the linker sees before code generation

The [LLVM cl-gl fixture](../crates/bald/tests/pe_upstream/lld/fixtures/lld/test/COFF/Inputs/cl-gl.obj)
and the matching library contain the same x64 object. The library index
lists `main`. Inside the object, the 32-byte anonymous header precedes a
COFF-like payload with machine field `0x0c13`. Its conventional symbol table
has section and compiler records, but no external `main`. The name appears
in `.cil$gl`. A [VS 2022 object from the test3 build](https://github.com/koglecki/symulator_odkurzacza/blob/b8110978212d1a7a45119322f1bd4e70d84b7fb9/x64/Release/Accelerometer.obj)
has the same header layout. Its `.cil$gl` contains both defined and referenced
names. String matching cannot tell us which symbols to extract or preserve.

An archive index can seed lazy definition lookup. It cannot enumerate the
references a selected member introduces. The [MSVC linker description](https://devblogs.microsoft.com/cppblog/linker-throughput/)
describes a compiler pass to collect public symbols and a second pass that
receives the resolved symbol table. I found no documented standalone API for
those two operations. The compiler path embedded in `.drectve` is input data.
Select tools from the configured Visual Studio installation. Microsoft
[requires an exact toolset match](https://learn.microsoft.com/en-us/cpp/porting/binary-compat-2015-2017)
even across minor versions.
