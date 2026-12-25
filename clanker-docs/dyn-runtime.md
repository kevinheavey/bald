# Dynamic ELF runtime coverage

The [versioned group proof](dyn-group.md) answers which definition
supplies an ordinary relocated word. Other questions require additional
state. A PLT entry can change after startup, two threads need different
addresses for the same symbol, and copying an object can move the address
seen by the original provider. The proofs below track how these changes
interact in memory.

## Evidence by feature

| Feature | Machine-checked result | Independent execution or image check |
| --- | --- | --- |
| [Lazy binding](dyn-lazy.md) | Initial PLT state, resolution on demand, failures, exact pending state and cached words after any finite call history in a fixed scope | 12 glibc histories with versioned functions, observed GOT contents, immediate modes and a missing strong import |
| [Changing lookup scopes](dyn-namespace.md) | Local groups, global promotion, first binding, provider lifetime and generation changes after close and reopen | 20 histories, 171 operation prefixes and 324 live words per linker across four linkers |
| [Thread-local storage](dyn-tls.md) | PT_TLS initialization, zero fill, isolation and address agreement for general-dynamic, initial-exec and static TLSDESC access | 20 relocated words, 48 addresses and eight blocks across four concurrent threads |
| [Indirect functions](dyn-ifunc.md) | The winning definition determines whether to invoke a resolver. IRELATIVE uses the load bias and addend. Each site receives its own returned address | Versioned IFUNC and ordinary replacement providers, three calls per load and six words checked per load |
| [COPY](dyn-copy.md) | Source selection excludes the executable. Provider references see the copy. The transfer preserves bytes beyond the copied prefix | 27 versioned size and hash combinations and 18 changed files |
| [Constructors and destructors](dyn-lifecycle.md) | Preinit, init and fini order, dependencies, first acquire and final release, balanced handle histories | 148 callback emissions in RELA and RELR runs, including PIE startup and reopen |
| [Target ABIs](dyn-abi.md) | Classification, implicit and explicit addends, target-endian reads and writes and preservation of surrounding bytes | Bald-linked data DSOs for all 21 architecture variants and a Rust probe of production ABI numbers |

## From archive members to dynamic records

[The combined checks](dyn-link.md) follow x86-64 ET_REL inputs through
archive selection, live data placement, direct provider retention,
symbol versions and publication. Read this first for the input
restrictions and the difference between acceptance of an output and
a proof about all production runs.

| Stage | Quantified result | Production comparisons |
| --- | --- | --- |
| [Rust control flow](dyn-rust.md) | Execution of the recognized provider loop and nested lookups | 14 MIR bodies and 2,560 provider decisions |
| [Archive extraction](dyn-archive.md) | Unique ordered trace, selected membership and shared definition promotions | 191 linked images and nine Rust queue tests |
| [GC and COMDAT](dyn-gc.md) | Reachability, signatures, sharding and retention | 34 links, including 80 groups |
| [Merging](dyn-merge.md) | Section claims, sorting, offsets, bytes and pooling | 44 linked images |
| [Placement](dyn-place.md) | Aligned layout, LOAD ranges, script arithmetic and pass restarts | 16,384 placement comparisons and 96 links |
| [Headers](dyn-headers.md) | PT_PHDR and PT_TLS positions, file bounds and write separation | 59 images |
| [GNU export order](dyn-export.md) | Bucket order, alias indices and lookup starting from unsorted classified symbols | 312 Rust calls and 12 linked pairs |
| [Repeated TLS references](dyn-tls-use.md) | Symbol, slot and relocation sharing for the supported accesses | 1,203 live uses in 22 consumers |
| [PLT scratch writes](dyn-scratch.md) | Omitted sections, alias capacities, copy ranges and x86-64 writes | 240 writer cases and 48 links |
| [Backend decisions](dyn-backend.md) | Site classification, lanes and AArch64 authentication policy | 87,696 ordinary Rust classifications and 53 links |
| [Relocation order](dyn-order.md) | Conservation of all occurrences across scatter, sort and publication | 4,620 Rust records and 63 linked tables |

## From raw inputs and scripts

[The grouped input theorem](dyn-proof.md) connects [ordinary and thin
archives](dyn-thin.md), [retention instructions](dyn-mir.md), selected
providers and mapped output records. It also accepts a user-supplied
link manifest.

The following results have their own hypotheses and native replays.

* [Conflict restart and ordered extraction](dyn-restart.md),
  [LTO callbacks and archive rescans](dyn-lto.md) and [DSO demand
  and diagnostics](dyn-dso.md)
* [Script parsing, evaluation and selectors](dyn-script.md),
  [MEMORY, overlays and PHDRS](dyn-region.md), and [GC roots and
  legacy coalescing](dyn-roots.md)
* [Chunked packing and sharded pooling](dyn-shard.md), [relocation
  scanning and synthetic records](dyn-scan.md), and [GNU TLS and
  specialized PLT layouts](dyn-variant.md)

## Decisions made by the linker

The following checks start from input objects, selected records or
placed output sections. Each guide describes which decisions its proof
derives and which earlier stages supply inputs.

| Linker stage | Result | Comparison with Bald |
| --- | --- | --- |
| [Direct provider selection](dyn-select.md) | First used SONAME, GNU and LLD policy, matching definitions, version keys and published indices | 2,560 Rust results and 16 versioned links |
| [GNU hash generation](dyn-index.md) | Exact candidate membership for all queries on bucket-ordered exports, including collisions | 18 linked tables and 140 byte edits |
| [TLS relocation inputs](dyn-flow.md) | ET_REL references, slot allocation, displacement and descriptor relaxation for the checked instruction forms | 401 input records, 333 slots and 34 relaxations |
| [TLS layout](dyn-tls-layout.md) | PT_TLS ranges, alignment, file template and x86-64 offsets from placed sections | 16 images and 84 applied fields |
| [Dynamic relocations](dyn-wire.md) | Width checks, REL and RELA encoding, ordering, publication and decoding of selected records | 1,323 Rust cases on 21 targets |
| [x86-64 PLT](dyn-plt-x86.md) | Classic and split IBT writes and dispatch, plus retpoline and TLS descriptor byte contracts | 1,156 ordinary slots, 428 retpoline slots and 10 TLS stubs |
| [Other PLT targets](dyn-plt-arch.md) | Operand fields, branch targets and effective addresses across 20 targets | 370 production entries and 24 linked fixtures |

## How the proofs fit together

[The mixed graph checker](dyn-runtime-graph.md) combines these features
on x86-64. It follows DT_NEEDED through shared dependencies and cycles,
checks required versions, relocates providers before reading COPY sources,
and installs TLS from the relocated memory. Its proof covers arbitrary
numbers of reachable files, records and calls in an accepted group.

| Additional result | Independent check |
| --- | --- |
| [Mixed graphs](dyn-runtime-graph.md) with two COPY objects, marked PLT calls, two TLS blocks containing relocated pointers, IFUNCs, RELR and callbacks | Six glibc loads, 74 trace mutations, 12 changed inputs and 12 policy mismatches |
| [Concurrent binding](dyn-concurrent.md) with multiple slots and a shared resolver state | 24 three-caller races and one eager run |
| [Dynamic TLS](dyn-dtv.md) with lazy allocation, thread writes, unload and ID reuse | 96 addresses over three load cycles and four persistent threads |
| [Object lifetimes](dyn-lifetime.md) with cycles, nested opens and closes, NODELETE and registered destructors | 32 glibc traces |
| [Portable group loading](dyn-portable.md) with ordered versioned lookup in real files | 126 linked graphs across 21 targets and 78 glibc runs across 13 targets |
| [Special PLT writes](dyn-special.md) for PowerPC64 ELFv1 descriptors and SPARC64 instructions and indirect entries | Six guest executions including a 32,925-import SPARC64 executable |
| [Rust emission](dyn-emit.md) for relocation constructors, lazy slots and callback tags | 21 MIR mutations and 232 emitted bytes compared with Lean |
| [Mixed relocation across ABIs](dyn-parity.md) with COPY, TLS, callback arrays and binding histories | 21 linked pairs, including 18 IFUNC and IRELATIVE cases and 12 descriptor cases |
| [Live mixed groups](dyn-guest.md) in lazy, immediate and uncached modes | 54 glibc executions on 18 targets and 45 bare-metal executions on five targets, two shared with the glibc suite |
| [Additional graph execution](dyn-guest.md) using real guest code and measured load biases | 48 freestanding comparisons on eight targets and 30 cross-built glibc startup comparisons on five of those targets |
| [One process history](dyn-unified.md) with dynamic TLS, nested lifetime events and concurrent publication | Three load cycles with real module-ID reuse, two racing resolutions, an intervening cached call and 24 changed observations |
| [x86-64 instructions](dyn-machine.md) for resolvers, implementations and callbacks | 24 loads, 12 three-worker races, 96 callback observations, 120 calls and 96 controls |
| [glibc binding](dyn-glibc.md) with version selection, lookup hash, GSCOPE release and slot publication | 235 instruction encodings checked against the pinned loader and 32 native calls |
| [VM mapping and dynamic TLS allocation](dyn-kernel.md) including failure paths | 1,344 compiled Linux traces, 80,350 resident bytes, 288 compiled glibc allocation cases, 28 live allocations and 64 waiter schedules |
| [Production writer control flow and file publication](dyn-flow.md) | 36 MIR bodies, 17 distinguished changes, 115 native cases, six complete files and 263 live TLS accesses |

The portable mixed proofs use each ABI's word width, byte order,
relocation encodings, TLS offsets and jump representation. The x86-64
process proof adds shared heap ownership, per-thread data and
interleavings across callback, binding and unload operations. The
[physical package builder](../verification/DynUnifiedElf.lean) links
that proof to ELF symbols, relocation cells and PT_TLS bytes after the
[VM schedule](../verification/DynKernelGroup.lean) and startup relocation.

## One executable using several features

[The mixed fixture](../verification/dyn_mixed.py) links a freestanding
x86-64 ET_EXEC and one provider. All three imports use version MIXED.
The executable reads a 16-byte COPY object, accesses an eight-byte TLS
object via TPOFF64 and calls an IFUNC via its PLT. Its startup routine
walks the executable's init array. The constructor makes the first
call, main calls again, and the startup code invokes the glibc finalizer
provided in RDX. The fini callback records its execution before the
program reports the observations.

[DynMixed.lean](../verification/DynMixed.lean) models the initial stores,
constructor dispatch and later calls on one memory. `cached` ties the
selected IFUNC to the patch and the first result. `history` proves that
subsequent calls leave that result in place even if the resolver would
now return a different address. `preserved` proves that the patch leaves
the copied bytes, the TLS address and memory outside the three reserved
ranges intact. `immediate` and `uncached` cover the other two policies.

[The reader](../verification/DynMixedElf.lean) checks both directories,
versions, symbol tables, hashes, relocation records, PT_TLS template
and callback pointers. It checks the fixture's short resolver sequence
and the implementation's return immediate. The [replay](../verification/DynMixedReplay.lean)
takes the thread pointer and provider load bias from the live trace.
It compares all 18 fields, including the slot before and after each
call. It rejects one changed bit in each field. Two genuine traces from
LD_BIND_NOW and LD_BIND_NOT fail the default policy check and pass
under their corresponding policies. That fixture uses an assembly harness for the calling convention and
execution. The [instruction-level comparison](dyn-machine.md) exercises
the verified decoder and step relation on separate Bald binaries.

## Cross-architecture execution

The ordinary ELF64 group path accepts x86-64, AArch64, RISC-V 64,
LoongArch64 and PowerPC64 ELFv2 little-endian inputs. It admits ET_EXEC
roots at zero bias and ET_DYN roots, including PIE. `header_sound`
connects the decoded machine, file type, width and byte order to the
supported ABI. `same_machine` rules out foreign libraries and executable
dependencies. For PPC64 ELFv2 the external address is the global entry
and the high local-entry bits of st_other do not change visibility.

[The cross test](../verification/dyn_cross.py) builds four non-x86
versioned PIEs and four DSOs using Clang and the actual Bald linker.
Each program calls a provider function through its PLT, reads a
versioned datum, and exposes pointers to V1, default V2, a local word
and V2 plus an addend. [Lean](../verification/DynCrossReplay.lean)
checks all four plans and rejects the twelve cross-machine pairings.
With QEMU and target glibc, it compares all 16 relocated slots at the
actual load biases. The emulators run the guest instructions. This is
evidence about those binaries, separate from the general word proofs.

## Reproduction

Run from the checkout with Lean 4.36.0, the pinned Rust toolchain, GNU
binutils and Python 3 on glibc Linux x86-64. The recorded tests used
glibc 2.41, including its x86-64 marked PLT semantics. The cross fixture requires
a Clang build containing all four targets. Set CLANG to its absolute
path if needed. The script prefers clang-23, then clang-22, when available.

```sh
scripts/check-relr-proof.sh --dynamic
```

That command includes the 21-target image matrix and the four cross
links. For the additional live guest runs, point BALD_CROSS_SYSROOTS
at a directory containing bin/qemu-{aarch64,riscv64,loongarch64,ppc64le}
and the aarch64-linux-gnu, riscv64-linux-gnu, loongarch64-linux-gnu and
powerpc64le-linux-gnu subdirectories with their glibc loaders in lib.
Debian's qemu-user and libc6-{arm64,riscv64,loong64,ppc64el}-cross
packages supply this layout under usr. The suite fails if the variable
is set and a required guest run fails.

```sh
BALD_CROSS_SYSROOTS=/path/to/usr scripts/check-relr-proof.sh --dynamic
```

For the twelve-target QEMU matrix, the host x86-64 comparison and
the special PLT guest programs, set BALD_PORTABLE_SYSROOTS too. See
[the portable setup](dyn-portable.md) for packages. The special image
checks require llvm-mc with the PowerPC and SPARC backends. Use LLVM_MC
to override the binary. With neither sysroot variable the suite still
checks the linked images for all 21 targets and runs the native tests.

```sh
CLANG=/path/to/clang LLVM_MC=/path/to/llvm-mc \
BALD_CROSS_SYSROOTS=/path/to/usr BALD_PORTABLE_SYSROOTS=/path/to/usr \
scripts/check-relr-proof.sh --dynamic
```

The freestanding lifecycle, mixed and runtime fixtures call the loader's
finalizer without linking libc. On glibc 2.39 that triggers an assertion
in `_dl_fini`, with the files of GNU ld and LLD as well, so there the
fixtures skip their checks. Set `BALD_FREESTANDING_LOADER` to the absolute path of the
[Debian glibc 2.41 loader](dyn-glibc.md) to run these fixtures with it.
CI extracts the loader into a temporary directory and verifies its digest.
This setting leaves the Python process and its system loader unchanged.

For the full comparison also supply the [guest programs and five cross-built
loaders](dyn-guest.md), the [pinned glibc loader](dyn-glibc.md) and the
[three upstream C source files](dyn-kernel.md). Use the environment
variables below, with the file names adjusted for your installation.
The script reports unset optional inputs. With all inputs supplied, a
missing loader, wrong source digest or failed guest check fails the run.

```sh
export CLANG=/path/to/clang LLVM_MC=/path/to/llvm-mc
export BALD_CROSS_SYSROOTS=/path/to/usr BALD_PORTABLE_SYSROOTS=/path/to/usr
export BALD_GUEST_SYSROOTS="$BALD_PORTABLE_SYSROOTS"
export BALD_GUEST_RTLD=/path/to/loaders
export BALD_GLIBC_LOADER=/lib64/ld-linux-x86-64.so.2
export BALD_LINUX_BINFMT=/path/to/binfmt_elf.c
export BALD_GLIBC_TLS_SOURCE=/path/to/dl-tls.c
export BALD_GLIBC_WAIT_SOURCE=/path/to/dl-thread_gscope_wait.c
scripts/check-relr-proof.sh --images
```

The full command also runs the static linker image suite. Use
`--dynamic` for just the dynamic proof chain and comparisons.

The [module builder](../scripts/compile-lean.py) runs up to three Lean
processes and prioritizes long chains of local imports. Keep one local
import per line so it can schedule prerequisites. Within each axiom
audit, Lean's collector shares its visited set across theorems in the
same environment. Each audit starts fresh and checks the same allowlist.

On four local CPUs with Lean 4.12.0, compiling all 347 modules took 159
seconds, down from 350. Scheduling alone took 220 seconds in a separate
run. All 347 compiled files matched byte for byte. The full scan still
covered 7,888 theorem declarations in 197 modules. Both audits rejected
a test theorem that depended indirectly on an unapproved axiom.

An earlier version prepared the replacement MIR and checked the
dispatch, transaction, partial-write and rollback translations while
Lean built the imports. On four local CPUs this reduced the opening
phase from 262 to 252 seconds. All 350 Lean modules and 17 MIR files
matched byte for byte. A fourth Lean worker saved less than two seconds
in a separate repeat and used more CPU time.

The [proof script](../scripts/check-relr-proof.sh) now builds the
no-default-features ELF linker needed by the writer probes at the start
of the MIR checks. A [compiler wrapper](../scripts/emit-proof-mir.sh)
asks rustc for MIR alongside the usual workspace libraries. Only the
dispatch, transaction, replacement, loader and region probes still
need these outputs. Passing their package names to the wrapper reduced
a clean build from 982 MIR files (159.6 MB) to 14 (3.35 MB). All 14
matched byte for byte. The Rust build times were similar. The wrapper skips
feature-specific builds and writes to a new temporary directory for
each run. Host and target copies have separate filenames. The
[reader](../verification/proof_mir.py) uses a single matching file.
With no match (including warm Cargo hits), multiple matches or an
existing compiler wrapper, it invokes Cargo for that package. Probes
using modified sources or their own Cargo artifact lists still compile
independently.

On four local logical CPUs, 89 MIR files from the ELF build matched
individual `cargo rustc` outputs byte for byte. The run from starting
the proof compilers through the cache wire tests took 433.8 seconds
with separate invocations and 322.5 with shared MIR. Both started with
empty Cargo target directories and produced the same 115 sorted result
lines after removing test times. All 376 Lean modules, the 20 top-level
MIR files and the three publication traces matched byte for byte.
These measurements exclude the subsequent image fixtures.

In an earlier version the dynamic checks, link projections, codec
examples and RELR projections read the completed inputs in
parallel. Each group has its own outputs. The script checks every
background exit status before the publication tests. In a separate
warm comparison the checks from compiler completion through the
cache wire tests took 72.3 seconds serially and 36.5 in parallel,
with 110 matching result lines. With both changes, the clean run through
the cache wire tests took 284.8 seconds. Its 115 result lines, modules,
top-level MIR files and publication traces matched the original run.
The comparisons used the same updated source and MIR checks in all
three builds.

The Rust publication and cache tests can now run while Lean finishes
building the modules. The codec group reads the completed publication
traces and runs the examples alongside the native probes. With the
same compiler settings and MIR selection, four local CPUs took 363.3
seconds with the old schedule and 342.8 with the new one, from a clean
build through the last pre-image checks. All 76 sorted results, 400
Lean modules, 12 top-level MIR files and three publication traces
matched. In warm runs of just the checks after compilation, moving the
replays into the codec group saved 5.5 and 5.0 seconds.

Concurrent runs of the proof script can share a checkout. With explicit
MIR and link filenames, rustc still wrote intermediate object files to
the working directory. Parallel comparisons lost objects while archiving
the COMDAT, binding and RELR encoder mutations. The probes that emit MIR
and link together now set `--out-dir` to their private work directory.
Four concurrent copies of each affected check passed with matching
results after this change.

For `--dynamic` and `--images`, the same Lean pass emits C for 34 dynamic
replays and their local imports. The full `--images` run adds five image
and link replays. The builder compiles each shared object file once with
`leanc`, then uses the same three workers to check each entry point
with `nm` and link independent executables. Without a local `main`,
`leanc` can link Lake's entry point and return success without checking
any images. [Standalone replays](../verification/lean_replay.py) still
use `lean --run` when the script has not supplied its temporary binaries.

The script finishes the LTO fixtures before rebuilding the production
linker without default features. It saves Cargo's artifact messages for
that build in the temporary proof directory. [Probes](../verification/link_probe.py)
reuse those paths for the same build. Probes with their own target or
feature selection supply their own artifact messages. The runtime,
thread and full-link fixtures read the executable in private directories.
The [reference linker](dyn-shard.md) rebuilds the substituted crate
and all its callers in a private directory. Its MIR and table probes
still use a separate Cargo target directory.
The script waits for each background group by PID so a failed replay
fails the job even when the foreground checks pass.

After the LTO checks and the production rebuild, the full image run
starts the static link histories and RELR corpora alongside the dynamic
fixtures. Both groups read the same production linker and artifact list.
The static group waits for its own children on early exit before the
outer script can remove the inputs.

On two sets of four local CPUs the image stage went from 249.7 to 229.0
seconds and from 226.9 to 205.9 seconds. Both pairs passed. All 200 sorted
results matched in the second pair. In the first pair one of 197 short
cache writes took a different permitted retry path. All 197 retries
produced the expected bytes and a subsequent null hit. Running only the
corpora alongside the dynamic checks took 224.9 seconds versus 221.6
seconds in sequence.

In a four-CPU local comparison, building the proof modules took 144.2
seconds before and 147.7 seconds with the five executables. All 351
existing `.olean` files matched byte for byte. The final image and link
checks after `check_dynamic_images` took 117.8 seconds before, 85.3 with
the executables and 79.8 with artifact reuse as well. Both endpoints
reported the same 113 result lines after sorting. A separate sequential
run of 16 dynamic checks on matched CPU groups took 84.9 seconds before
and 70.4 seconds with artifact reuse. An earlier trial on different CPU
types gave the opposite ordering. These timings exclude the hosted queue
and runner setup.

On `07a7fcbb31`, adding the 14 dynamic executables increased the local
four-CPU proof build from 147.7 to 160.9 seconds. The 35 checks from
the start of the reference linker build through both background waits
took 246.4 seconds interpreted and 165.2 seconds native. Both runs built
the reference linker from scratch and produced the same 55 sorted result
lines. Together those two phases saved 68 seconds. Other stages of the
workflow were outside this measurement.

With native replays, the link group finished early enough to take the
script, region, scan and variant checks after the MIR register probe.
In two local four-CPU trials this reduced the 35-check group from 185.9
to 166.9 seconds and from 156.5 to 151.7 seconds. The repeat swapped
CPU assignments and reused the main Cargo build directories. Each run
built a fresh reference linker and returned the same 55 result lines.
The group still waits for both background processes and checks their
exit statuses.

On `7419adef88` the private reference build cut the same 35 checks
from 160.1 to 105.9 seconds on four local logical CPUs. Repeating with
warm production builds took 157.4 seconds with the full Cargo reference
and 97.5 seconds with the private build. Moving export, restart and
variant checks into the reference group took 106.1 seconds in the first
comparison, so the three groups kept their original assignments.

Compiling the MIR, placement, merge, order and backend replays reduced
a warm run with the private build from 99.5 to 86.6 seconds. The paired
proof builds took 177.4 and 179.7 seconds with serial linking. All 370
existing Lean modules and 19 existing executables matched byte for byte.
Adding export, restart and region saved only another 3.5 seconds in
the checks and required more native imports. All runs returned the same
55 sorted result lines. In the larger trial, linking all 27 executables
in three workers took 1.7 seconds twice, compared with 4.6 and 4.4
seconds serially. Every executable matched byte for byte.

Compiling another 12 replays, including the runtime, machine, glibc
and COPY checks, took the four-CPU proof build from 185.6 to 192.0
seconds. All 376 existing modules and 24 executables matched byte for
byte. The full dynamic image stage, including the LTO and reference
linker builds, fell from 168.1 to 138.4 seconds. Both runs returned
the same 90 sorted result lines.

The runtime group now runs the portable check after the machine check.
The thread group runs parity after DTV. Both probes use the production
build's artifact list and private fixtures. In two comparisons of 30
checks with the new executables, moving those two probes reduced elapsed
time from 46.3 to 37.2 seconds and from 48.7 to 39.3 seconds. The repeat
swapped CPU assignments. Both groups still propagate failures through
their original waits.

Repeating the full dynamic image stage with warm Cargo builds and
swapped CPU assignments took 156.4 seconds on the original version and
123.3 with both changes. All 90 results matched again. These local
timings exclude optional external fixtures and runner setup.

On four local CPUs the 24 checks from the native loader through DTV took
101 and 141 seconds in sequence versus 50 and 60 seconds in three
groups. The next 35 checks, including the reference build, took 500
seconds in sequence and 301 seconds with the reference build and two
archive replays running alongside the other probes. The command lists
and reported results matched in each comparison. Timings exclude the
optional external inputs.

After the command replay was added, the 35 checks took 391 seconds
on four local CPUs. Running the publication and GC checks after the
reference build and the input and MIR checks after the archive replays
reduced that to 316 seconds. With the [two readers](dyn-proof.md)
also running concurrently, the group took 231 seconds. All three runs
reported the same 55 result lines. These are local elapsed times on a
shared machine, so load can affect the comparison.

## Reading the result

The [audit](../verification/DynCheck.lean) checks transitive axiom
dependencies for the listed theorems.
[The additional scan](../verification/DynAuditAll.lean) checks every theorem
declaration in the imported Dyn and RelrDynamic modules, including private
and generated lemmas. The allowed dependencies are `propext`,
`Classical.choice` and `Quot.sound`. A successful Lean check proves
each statement for every input satisfying its hypotheses. The C source
projections have their own equivalence and axiom checks. The native
and simulated runs test the correspondence between those statements
and particular executables, toolchains, inputs and schedules.

All 21 targets have mixed execution evidence. Eighteen run glibc,
including five cross-built startup interpreters. LoongArch32 and
big-endian RISC-V 32 and 64 use freestanding loaders because glibc 2.41
lacks those ABIs. The deepest combination of lifetime, allocation,
concurrency and instruction proofs is x86-64 specific. Three targets
use ordinary function binding where the tested ABI has no IFUNC support.

The compiler, MIR and C translation, ISA semantics and simulators remain
trusted. The upstream layout and placement inputs, behavior of unmodeled
calls, lookup paths outside the checked glibc fragments, malloc, kernel VM
primitives and scheduling still have explicit contracts. These limits
matter for any claim about a new executable or a different loader build.
