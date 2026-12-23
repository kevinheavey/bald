# Roadmap for Bald's test-time Rust validator

The Rust validator is being [replaced by the Lean checkers](lean-linker-roadmap.md#streams-66-to-74-replace-the-rust-validators).
Plan new checks there. This document records what the Rust side covers.

**Goal.** Given the intended link, the actual input bytes and a successful
output, independently check what the linker promised to the program and
its loader. Do this for real applications after both clean builds and edits.
Ultimately a developer should be able to replay a captured Clang or Cargo
link, find out exactly which claims were checked, and trace a wrong call
back to the input reference and the provider it should have used.

The validator now checks complete native links on Linux x86-64, including
Bald linking itself. Each profile still has limits. Use the
[current contract](../crates/bald-validate/README.md) to choose a profile
and the evidence below to see which applications have actually passed.

[Next Linux milestones](#next-linux-milestones) · [Link requirements](#contract-for-every-milestone) ·
[Work queue](#work-queue) · [Other targets](#7-other-architectures-and-formats) ·
[Reporting](#reporting-and-decisions)

## What counts as progress

A unit of progress is a **named link or edit history with an explicit
claim**. A field proof, a parser, a successful run of the program or a
comparison with another linker can support that claim. None alone closes it.

| Milestone | What must pass | Status |
| --- | --- | --- |
| 0. Static ELF pilot | Compiler fixture, code-only edits, ordinary GNU archives and the historical weak-caller regression | Demonstrated within the [pilot limits](translation-validation-pilot.md) |
| 1. Active libraries | Two cold GNU links using installed zlib and Brotli, including their original merged constants | Demonstrated on both probes, including damage controls |
| 2. Structural incremental ELF | The 14 GNU library images, the mixed code/data moved-function histories and recovery after edits | All 14, the mixed moves and GNU publication cases pass. See limits below |
| 3. Complete static programs | A musl C executable built by the compiler driver, then a multi-file C++ program with templates, constructors and unwinding | Static musl and glibc programs pass. A three-file static G++ program throws, unwinds, runs cleanup and catches the exception |
| 4. Dynamic ELF | A PIE and its own shared library, then ordinary GCC and Clang programs linked against the system runtime | Hosted GCC and Clang executables, versioned providers and glibc client edits pass in the profiles below |
| 5. Real toolchains | Cargo rebuilds, a Rust CLI, a C++ application and a self-hosted Bald link, including incremental dynamic edits | Cargo workspace, ripgrep dev and release, Ninja with two compilers and the native Bald self-link pass. See the separate edit results below |
| 6. Application corpus | Replay and validate the seven Linux application links below, with the original settings | [Six of seven original links verified](#original-mold-workload-results), each with a rejected stale input. Clang debug inputs checked, replay pending |
| 7. Other targets and formats | Independent per-target application and edit-history results | AArch64, RV64, i386 and ARM/Thumb freestanding checks pass under QEMU. Wasm32 and memory64 check a zlib function with edits. See the target matrix |

Milestone numbers give the preferred delivery order. Some work can
proceed in parallel. Start dynamic binding on small libraries as
soon as reliable input capture exists. Grow the static and incremental
profiles in parallel. Bring in a second ABI once the first application
checks can be reproduced without importing linker internals.

### Linux x86-64 V1 exit criteria

**Local acceptance passed on 13 December 2026.** The final native self-link,
all 24 native links in the `bald-elf` build, both structural self-link
histories, Cargo workspace edits and C application crash recovery all
passed with their controls. See [toolchain results](#v1-build-evidence)
and [application results](#6-application-corpus-and-continuous-use).
Large self-link measurements remain local. The deep workflow runs the
smaller structural histories and fresh native link checks.

V1 covers the supported Linux x86-64 profiles in the
[validator contract](../crates/bald-validate/README.md). Use rebuildable
programs to check both the successful links and what happens after edits.

* **Self-hosting.** Check Bald's final native link and every native link
  in a fresh `bald-elf` build. Pair the sealed links with Cargo's published
  outputs. Require contradictions for entry instruction and relocation
  changes in executables and metadata, count and pointer changes in macros.
* **Incremental links.** Validate every publication in the named histories.
  Include actual function addition and removal by replacement, dependency
  changes, full fallback, no-ops, interruption, recovery and a further
  edit. Record the route per step. A full fallback never satisfies a
  requested replacement. Keep evidence for the large self-link separate
  from the smaller Rust CLI and C application histories.
* **Incorrect outputs.** Check stale predecessors and coordinated changes
  to both an incorrect field and its supporting metadata. Include
  alternative valid layouts. A malformed capture, missing evidence or
  unsupported outcome does not satisfy a contradiction test.
* **Independence and repeatability.** Check dependencies in both
  directions, test replay without the build tree and run bounded checks
  in PRs. Run compiler-driven histories in deep validation. Document
  exclusions and keep the validator out of production links.

**Separate scalability milestone.** All seven [original Mold workloads](#original-mold-workload-results)
have pinned inventories (C2). Six passed replay and the stale-input control
(C3). Finish Clang debug and measure repeated validator costs on the intended
machines before setting budgets (C5). The benchmark's 21 linker timing rows
cannot establish validator costs.

### Baseline to protect

At `3d4ccc998a`, the static survey checked 430 images including all 32
variants of one 33-object program. Four edit histories and three generated
histories also passed. The validator rejected the actual stale call emitted
by the parent of `3cfb355188`, even though the symbol table described the
new address. The [pilot report](translation-validation-pilot.md) records
the mutations, conditions and limits. These numbers measure their own
fixtures. They give no estimate of the fraction of customer links covered.

Keep the [Linux deep validation job](../.github/workflows/deep-validation.yml)
green. Use the [reproduction commands](../crates/bald-validate/README.md#checks)
before and after changing a rule. The pilot's three bounded proofs covered small predicates. Image validation only covers the declared properties
of the individual invocation.

## Contract for every milestone

1. **Freeze the question before reading the answer.** Record the target,
   driver personality, ordered operands, flags, working directory, search
   paths, sysroot, response files, environment that affects resolution,
   input digests and requested outputs. Use immutable snapshots. Identify
   repeated files by occurrence, members by archive occurrence and offset,
   and sections, symbols and references by input indices.
2. **Derive the obligations from the inputs.** Account for selection,
   binding, live ranges, discarded ranges and their justification, generated
   ranges, loader-visible metadata, unchanged bytes and rewritten fields.
   Keep the entry, permissions, zero fill, alignment, aliasing and overflow
   rules explicit. Track identities and intervals. Two equal counts can
   conceal one omission and one duplicate.
3. **Check the answer where the linker has freedom.** Section placement,
   string packing, thunk placement and folding can have several legal
   answers. Validate the observed choice. Use existing symbols and maps
   first. If necessary request a small test-only list of proposed ranges,
   representatives or transformations. Check every row against independent
   requirements. Missing evidence never authorizes a discard. If no simple
   independent check exists, narrow the claim and report the gap.
4. **Separate verdicts.** A complete pass covers every obligation of the
   declared profile. A contradiction points to an observed violation.
   Unsupported means a rule or input is outside the profile. A crash,
   timeout, missing fixture or incomplete scan is a failed run. An exploratory
   check of one property of a larger link can be useful. Label it by property
   and never count it as a complete link. Keep the existing CLI exit contract.
5. **Supply evidence that a weaker checker would miss.** Require a positive
   example, a legal alternative where applicable, a specific wrong output
   rejected for the right reason and an unsupported neighbor. Mutate the
   checker itself for major rules. For a history require every intermediate
   image and the expected route. Record a fresh-link comparison and execution
   when feasible. They complement the Rust verdict.

Keep the validator in safe Rust and out of the shipping dependency graph.
The harness may capture inputs, generate programs, compare linkers and run
the resulting programs. The Rust verdict must work without running an image,
consulting a cache, invoking a second linker or calling Bald's resolver,
layout, relaxation or relocation code. Prefer a short rule for a restricted
case to a second optimizing implementation.

## Work queue

The IDs below are stable. All new rows start open. Dependencies describe
what is needed to close a row. A small experiment can start earlier.
To mark a row complete, link its test, command, toolchain, negative
control and passing revision here. Split rows as needed and keep the
parent open until all its promised cases pass. Count applications and
histories separately from work items.

### 1. Active libraries and trustworthy capture

The [library driver](../scripts/verify-static-gc-libraries.py) is the
starting point. In a local cold probe using GCC 14.2, the driver's entry
and C probes, GNU personality, `--no-incremental`, `-static`, `--gc-sections`,
`--build-id=none` and `-e _start`, both links first hit `.rodata.probe.str1.1`.
Changing only the probe compilation to add `-fno-merge-constants` exposed
`.note.gnu.property` in zlib and `.data.rel.ro.local` in Brotli. GNU ld
traced `adler32.o` and `transform.c.o`, respectively. That trace is useful
for diagnosis. The checker must independently determine membership. The
simplified builds cannot close the original cases.

| ID | Depends on | Deliverable and decisive check |
| --- | --- | --- |
| A1 | Pilot | Make both cold probes reproducible beside the existing survey. Record archive hashes and compiler version. Inventory all observable input and output features, including those after the first rejection. Preserve the normal fail-closed verdict. |
| A2 | Pilot | Add a small, versioned list of required and survey cases to the existing driver. Capture invocation, input identities and outputs before another edit can overwrite them. Replay after moving the directory. Reject a missing archive member or a stale input digest. |
| A3 | A1 | Check byte strings in `SHF_MERGE + SHF_STRINGS` sections. Start with one-byte characters, exact duplicates, suffix sharing, interior references and addends. Require the exact bytes through the terminator, legal alignment, coverage and correct redirected references. Reject a pointer to a different valid string. |
| A4 | A1 | Derive the admitted GNU property note result from selected objects, including the conditions for omission. Check padding, feature combinations and emitted segment agreement. Reject a spurious feature bit. Unknown property kinds stay unsupported. |
| A5 | A1 | Admit ordinary read-only relocated data. Check contents, relocated pointers, load permissions, mixed read-only and unwind loads, and any requested RELRO extent. Reject a correct pointer in the wrong protected range. |
| A6 | A1 | Resolve any remaining observed blockers individually, including visibility, section alignment, multiple functions in one contribution and frame coverage. Preserve real flags. Document new unsupported neighbors. |
| A7 | A2–A6 | Require both cold links with active members. For each, change an observable referenced byte or field while keeping the shape valid. Require a contradiction. Keep the same programs linked by GNU ld as a semantics cross-check. |

**A1–A7 evidence.** The cold command, capture and replay steps and counts
are in the [library checks](../crates/bald-validate/README.md#active-library-checks).
At `e60f6550d4` the strict survey required all 16 cases. GCC 14.2 on
x86-64 Debian 13 passed with the installed libraries and with Ubuntu 24.04
base and updated archives supplied separately. Each cold image failed for
a changed member byte and a redirected call. The replay also rejected a
changed retired table byte. The original C sources and merging options
were preserved. Archive digests are recorded per run. These results cover
the tested calls, objects and execution modes, not the complete library APIs.

* [Capture tests](../scripts/test_validator_library_survey.py) cover missing
  members, digests, history, case sets and regressions.
* [Property](../crates/bald-validate-elf/tests/properties.rs) and
  [mapping](../crates/bald-validate-elf/tests/mapping.rs) controls at
  `1dee7fbff1` check feature reduction and RELRO pages.
* [Pool tests](../crates/bald-validate-merge/tests/pool.rs) and
  [field checks](../crates/bald-validate/tests/merge.rs) at `9c4b71eed7`
  include a pointer into another valid string and Ubuntu's fixed-width
  constant layout.

### 2. Incremental links including mixed data

| ID | Depends on | Deliverable and decisive check |
| --- | --- | --- |
| I1 | A2, A5 | Extend the [move and preemption histories](../scripts/verify-static-relink-closure.py) to the validator. Cover one and twelve callers, both orders, compiled and assembled callers, pointers, initialized data and BSS. Reject a stale pointer in an unchanged caller after the target moves. |
| I2 | I1 | Check ownership of old and new ranges, reserved capacity, alignment, holes, retired bodies, symbols and unwind entries. Exercise grow, shrink, swap, remove, restore and a second edit that reuses space. Reject overlapping proposals and a stale frame entry for a removed range. |
| I3 | A7, I2 | Require all 14 original GNU library images, including both active and retired phases. Cover rebuilt archives and same-size member replacements. Check restored code even when an old address is reused. Keep the other driver measurements separate. |
| I4 | I1 | Replay null, in-place patch, re-placement, refusal, full fallback and retry. Interrupt publication in the existing test harness, restart, then edit again. Validate every successfully published image from that step's immutable inputs. A required patch that falls back remains open. |
| I5 | I2, I4 | Extend [generated histories](../crates/bald-test-support-fuzz/examples/fuzz-incremental/main.rs) one edit class at a time. Persist minimal seeds for failures. Re-run a sequence in a new process and with different worker counts. Reject old images after changes that must be observable. |

**I1–I4 evidence.** The [mixed test](../crates/bald-validate/tests/mixed.rs)
at `9c4b71eed7` validates eight stages and seven replacements. It rejects
overlap, stale fields, stale unwind lookup, changed retired bytes and a
bad first stage. At `e60f6550d4` the caller driver checked 37 images and
14 stale pointer controls. The [publication runs](../crates/bald-validate/README.md#gnu-publication-checks)
covered 52 successful links and both images left after a deliberate abort
with test hooks enabled. Six stale same-address images failed. The
ordinary run covers 47 links without hooks. These are GNU profile results
on an executable tmpfs using x86-64 Bald and GNU binutils 2.44.
The separate ordered-archive live-loser case still takes the full route
where its harness demands re-placement. The [companion](../scripts/validator-corpus.md#check-removal-of-a-live-weak-alias)
requires that guarded fallback with anonymous assembly and re-placement
with the same entry given a file identity. Both drivers pass 12 images
in total and reject six controls. This leaves the original route assertion open.

**I5 at `15f5ad14c3`.** Nine saved generated histories ran with one and
four workers. Of 62 images, 20 were full links, 34 were replacements,
six were patches and two were no-ops. Forty previous images contradicted
the edit. Four remained valid after a no-op or a change to discarded code.

Cache integrity, publication atomicity, performance and deterministic
output remain separate tests. A checker that never reads the cache cannot
attest to its internal state. Use [fixed-layout evidence](fixed-layout-elf-relinks.md)
and [archive and GC histories](static-archive-gc.md) for those claims.

### 3. From direct objects to normal static programs

**S1/S2 progress at `f5761a4416`.** [GCC 14.2](../crates/bald-validate/tests/invocation.rs)
invokes Bald via a GNU driver. Replacing the result with a lower-priority
library's code fails. [Archive tests](../crates/bald-validate/tests/extraction.rs)
exercise both Bald personalities, backward lookup, groups, rescans, whole
and thin archives and a changed external member. The restricted profile
excludes unmodeled GNU interleaving and ambiguous reordered providers.
**S1–S6 evidence through `16eac8fa16`.** [Two compiler-driven musl
tests](../crates/bald-validate/tests/musl.rs) build and run static C with
the real CRT, compiler runtime, libc and default GCC plugin arguments.
Replay checks frozen inputs after compiler cleanup. The call to `puts`
or `printf` is redirected to a different live function as a control.
Both cases passed with GCC 14.2 against Debian musl 1.2.5 and Ubuntu
musl 1.2.4 development files. The latter used the same Debian host.
Forking and incremental mode are disabled for these full links.

[Static exception tests](../crates/bald-validate/tests/exceptions.rs)
check the personality, code ranges, cleanup and catch tables including
indirect type references. Their freestanding runtime exercises a normal
return. [Compiler-driven tests](../crates/bald-validate/tests/static_cpp.rs)
also exercise actual unwinding.

**S7 executable results.** Both musl examples above verify. The
[glibc suite](../crates/bald-validate/tests/glibc.rs) adds a plain
executable, a section-collected one and a heap/TLS program. A frozen
GCC 14.2 static link selected 436 objects and checked 857 contributions,
10,352 fields, 1,084 unwind records and 22 IFUNC resolver writes.
The three-translation-unit static G++ program uses templates, a constructor,
a cleanup during unwinding, a typed catch and a catch-all. It passes
with 1,253 contributions and 1,255 unwind records. Corruptions change
the template body, startup slot, personality, type information and
exception metadata. These are compiler/SDK-specific results. Additional
script syntax and alternate runtime layouts still require evidence.


| ID | Depends on | Deliverable and decisive check |
| --- | --- | --- |
| S1 | A2 | Capture a real compiler invocation. Expand supported response files and check library search, sysroot, `-L`, `-l`, mode switches, scoped options and driver identity. Record missing earlier candidates as well as the chosen file. A trace of opened files cannot prove search precedence. |
| S2 | S1 | Add default LLD-style extraction and Bald's GNU backward-demand extension separately. Then groups, rescans, whole archives, thin members and repeated inputs. Require a fixture where GNU and LLD have different winners. Reject a later eligible member chosen too early. |
| S3 | S1 | Extend binding for common and absolute definitions, aliases, weak and hidden names, explicit roots, wrapping and linker-defined boundaries. Add COMDAT and associated sections before GC. Reject a data reference to a losing group even if its function has identical bytes. |
| S4 | S3 | Check startup files, preinit/init/fini arrays, priorities, retained hooks, start/stop roots, orphan sections and stack policy. Compare constructor order with an independently specified trace. Reject a lost constructor and a reversed equal-sized pair. |
| S5 | A5, S3 | Cover remaining observed x86-64 fields, GOT entries and permitted instruction relaxations. Check the original instruction, valid rewrite, binding, range, final effective address and bytes outside the rewrite. Reject a plausible rewrite to the wrong symbol. |
| S6 | S1, S4 | Admit the exact script subset needed by the selected runtime, including input lists, `GROUP`, `AS_NEEDED`, `KEEP`, alignment, symbol assignments and requested virtual/load addresses as encountered. Reject an unaccounted assignment. Keep general script execution out of scope. |
| S7 | A7, S2–S6 | Validate an unmodified compiler-driven musl executable from startup through libc, including only the TLS and runtime rules it actually needs from D5. Then add multi-file C++ templates, static initialization, exception tables, personalities and cleanup landing pads. Reject a stale exception range. Close C and C++ separately. |

Use the [CLI interaction cases](elf-command-line-interactions.md),
[response replay](response-replay-verification.md) and
[semantic generators](../crates/bald-test-support-fuzz/examples) to find
cases. Admit each option's semantics explicitly. A second general CLI
parser would add a large untested dependency.

### 4. Dynamic ELF and the loader boundary

**D1 evidence at `9c4b71eed7`.** The [two-base test](../crates/bald-validate/tests/pie.rs)
and [loader controls](../crates/bald-validate-pie/tests/loader.rs) passed
with Bald and GNU ld 2.44. The imported symbol set must be empty.
Tests include mixed RELA/RELR, changed addends and duplicated or missing
sites. Two bounded checks cover bias arithmetic and bitmap expansion.


**D2–D5 evidence through `c05aa34c78`.** [The client tests](../crates/bald-validate/tests/client.rs)
check each provider from its inputs before checking the client. Two
provider orders exercise version lookup, weak references, as-needed
selection, lazy and eager binding, interposition and symbolic binding.
A TLS case deliberately puts two definitions at the same offset in
different modules. System DSOs, arbitrary search scopes and a dynamically
linked CRT are outside this result.

**D6 hosted executables.** The [compiler-driver suite](../crates/bald-validate/tests/hosted_dynamic.rs)
first checked six links of a libc caller. GCC used the GNU driver and
Clang used GNU and LLD, each with PIE and fixed addressing. Additional
cases cover startup priorities, boundaries, local and imported GOT slots,
eager binding, executable TLS and the glibc packed-relocation ABI marker.
A mutation changing a pointer and its RELATIVE addend together fails against
the original field. Frozen system libraries are trusted inputs. The checker
reconstructs the ordered lookup scope and verifies the interface used by
the executable. [Constructed providers](../crates/bald-validate/tests/client.rs)
have a separate check from their own objects. The [shared library tests](../crates/bald-validate/tests/hosted_shared.rs)
also check the compilation of real providers and two clients. Additional
[provider edits](../crates/bald-validate/tests/hosted_service.rs) cover
changing required versions and SONAMEs, unchanged clients after a change
to the provider body, and TLS imports with the same offset in two modules.
Swapping the module identities is an error even at equal offsets.
Wider symbol lookup and arbitrary runtime search paths remain open.

**D7 histories.** [The hand-written cases](../crates/bald-validate/tests/dynamic_history.rs)
exercise fixed slots, lazy/eager binding and RELA/RELR together with real
imports. [Generated cases](../crates/bald-test-support-fuzz/examples/fuzz-incremental-dynamic/validation.rs)
check the incremental and fresh results independently at each selected stage.
A stale image can remain correct after a change with no observable effect.
A smaller active unwind search table may require previously validated bytes
to account for retired rows. At `4a18f3c4b2`, 27 saved histories
covered 137 stages, 274 fresh and incremental validations and 107
required stale rejections. Three old images remained legal. At
`86f01a8115`, the extended set includes regular and thin archive edits,
32 histories and 165 stages. Continue expanding generated
coverage separately from the compiler-driven client histories.

**Compiler-driven D7.** [minigzip](../scripts/verify-validator-minigzip.py)
uses GCC 14 and Clang 18. Each builds the CLI and its actual zlib archive.
Each compiler runs seven stages twice. Adding a command together with a
binding change requires full fallback. Keeping the original binding policy
instead requires an incremental replacement with a new import. All 28
images passed. The 22 contradictions cover four damaged initial objects,
16 stale executables and two damaged intervening captures. Omitting needed
history is separately classified as unsupported. A check of all seven
stages with Clang needs evidence from an intermediate replacement to
account for a retired string that did not exist in the initial image.

**Two production corrections.** TLS resizing exposed overlapping initialized
data and stale section alignment. The linker fixes are `204637fdff` and
`615b1e9e73`. The dynamic fuzz harness now checks overlap, section
alignment and TLS layout without blanket exceptions for these failures.

**State the loader assumptions.** For a shared object, check the contract
it publishes to a future loader. For a program with a frozen dependency
set, additionally check the permitted providers under the declared search
scope and load model. A preemptible reference may have to remain symbolic.
Check the obligation to resolve it at runtime. Never report the value
returned by an arbitrary resolver, preload or future plugin as proved.

| ID | Depends on | Deliverable and decisive check |
| --- | --- | --- |
| D1 | A2, A5 | Start with a PIE with no external imports. Check position-independent address equations, load bias, relative relocations and packed RELR by independently expanding every site. Exercise two legal load bases. Reject one missing or duplicated site. |
| D2 | S1, S3 | Build a tiny shared object and a client. Derive exports, visibility, default and non-default versions, dynamic strings, symbol rows and GNU/SysV lookup results. Reject a name whose symbol exists but cannot be found through the loader's hash table. |
| D3 | D2 | Check dependency order, SONAME, interpreter, search metadata, `--as-needed`, weak imports, interposition and symbolic binding. Use two libraries with the same spelling and different versions. Reject the wrong version or a dropped required dependency. |
| D4 | D1–D3, S5 | Follow calls and address-taking through PLT, GOT and dynamic relocations. Cover lazy and eager binding, RELRO, protected visibility, canonical function addresses and copy relocations. Reject a correctly formed stub paired with another import's slot. |
| D5 | A2, S5 | Start with static TLS layout, module alignment, initialized and zero-fill extents. Then check each TLS model, descriptor and allowed relaxation with D4. Reject a correct offset in the wrong module. Check IFUNC/IRELATIVE resolver identity and ordering separately. |
| D6 | D1–D5, S4, S6 | Require an ordinary GCC and Clang PIE, a non-PIE executable and a shared library with two clients. Include system startup files, versioned libc calls, initialization and teardown. Validate each produced artifact, then run loader probes as independent evidence. |
| D7 | D6, I4 | Run [incremental dynamic histories](../crates/bald-test-support-fuzz/examples/fuzz-incremental-dynamic). Change an import, TLS size, dependency order, function pointer and symbol version. Require a stale GOT entry, hash row and packed relocation to be detected separately. |

Reuse [relocation packing cases](../scripts/verify-elf-relocation-packing.py),
[GNU lookup evidence](kani-gnu-lookup.md) and the existing dynamic, version
and TLS generators. The validator must read the serialized tables that a
loader sees. A correct intermediate table in a production proof cannot
establish that those bytes reached the image.

### 5. Real toolchains and transformations

**T1–T3 and T7 evidence.** The [Cargo test](../crates/bald-validate/tests/rust.rs)
uses a real Rust dependency archive. Changing the pulled function or the
unwind index fails. The [folding tests](../crates/bald-validate/tests/icf.rs)
check proposed classes including cycles without searching for folds.
Partial-link and retained-relocation profiles are documented in the
[validator contract](../crates/bald-validate/README.md#relocatable-and-retained-records).
A [fast build ID collision](../crates/bald-validate-build-id/README.md)
shows why matching an identifier cannot replace checking the live bytes.

**T6 and T7.** [Full and ThinLTO cases](../crates/bald-validate-lto)
check the native plugin boundary and prevailing definitions, including
regular and thin archives. Changing
an import and replaying the old native result is a separate control.
Compiler optimization and code generation remain trusted. The
[split debug campaign](../crates/bald-validate-debug) checks two-unit
GCC and Clang programs, including companion identity, CRC, DWARF fields
and function ranges. An ordinary native check still excludes these bytes.

**T4 and T5 checkpoints.** The three-file G++ case passes with PIC
imports and with ordinary PIE typeinfo COPY relocations. The
[virtual dispatch case](../crates/bald-validate/tests/hosted_vtables.rs)
adds RTTI and writable and protected pointer tables. A frozen Rust
standard-library executable passed with 1,266 contributions, 5,876 fields
and 535 unwind records. A workspace `bald-lto-build` replay passed
with 7,362 contributions, 22,050 fields and 4,209 unwind records.
These counts exclude debug metadata. See the [Cargo capture procedure](../scripts/validator-corpus.md).
The [16-target workspace](../scripts/verify-validator-cargo-workspace.py)
passed all 50 final links across clean, leaf and shared-library rebuilds.
All 34 stale outputs with updated manifest pins contradicted the newer inputs.
The default Cargo dev and release profiles of ripgrep 14.1.1 passed from
frozen commands with 172,490 and 89,040 relocation fields respectively.
Non-allocated DWARF payloads remain outside the claim.

The [ripgrep edit campaign](../scripts/verify-validator-ripgrep.py) checked
**22 Cargo links and 14 incremental publications** across the same two
profiles. Each build included six build scripts. Dev patched the diagnostic
and its reversal in place and replaced the dependency on both transitions.
All four release edits fell back to verified full links. Directory searches
distinguished the two file size limits in both histories. Both reversals
reproduced their earlier Cargo executables exactly. All 64 negative controls
contradicted the proposed links, including four substitutions of the old
`grep_cli` archive with the current executable and other inputs held fixed.

Two [constant pool regressions](../crates/bald-validate-merge/tests/pool.rs)
came from the dev binary and the release Serde build script. One gap can
contain several adjacent copies of a zero at different alignments. A zero
starting a group can have padding on both sides. The checker requires the
entire observed group order and verifies each gap before using those slots.
It never reads a pointer to decide which zero the pointer should reach.

[Ninja 1.12.1](../scripts/verify-validator-ninja.py) passed with its
usual C++ objects, archive and system dependencies. G++ checked 256
contributions, 5,109 relocation fields, 542 unwind records and 254
dynamic fields. Clang++ checked 273, 4,934, 467 and 255 respectively.
The two builds exclude non-allocated DWARF. Both rejected changed code,
a changed string and swapped switch entries. A G++ control also rejected
a false version suffix on a regular symbol with the build ID fixed.
Ten further incremental images passed, including a help edit, a version
change inside the archive and no-op restarts. G++ took a full fallback
on the first edit due to the inspection byte limit. The other three edits
took the replacement path. All four stale-image controls failed as required.
The same Clang++ inputs also passed through Bald's LLD personality.
The separate Clang++ `ninja_test` link with GoogleTest 1.16.0 checked
3,105 contributions, 77,557 fields, 3,131 unwind records and 4,628
dynamic fields. It rejected a changed typeinfo reference. The program
passed 381 tests, excluding the SubprocessTest suite.

The local T5 cold build produced two byte-identical Bald executables
of 531,494,032 bytes and executed a probe with each. The independent
replay selected 5,131 objects and verified 1,249,279 contributions,
3,876,903 relocation fields, 175,208,867 bytes, 913,119 unwind records
and 174,430 dynamic fields. It excluded 87 non-allocated input DWARF
sections (4,104,335 bytes). One optimized run took 104 seconds and
3,550,328 KiB peak RSS on a shared machine. Re-pin after changing the
first instruction of the input defining Rust `main`, keeping the output
and build ID untouched. The checker rejected the stale byte in input 5,
section 124.

**Incremental T5.** The [Cargo edit harness](../scripts/verify-validator-cargo-edits.py)
keeps the original runtime and SDK, regenerates the binary crate into a
single object and first reproduces the edited dependency's native members.
The startup, no-op, leaf replacement, dependency replacement and restart
images passed. The two edits changed the package and Binutils versions
printed by the resulting linkers. Each also linked a program returning
42. The constrained storage run changed inode timestamps while sharing
frozen input blobs. At restart the linker exhausted its inspection budget
and did a full link. That run exercises fallback.

A second run reserved links to the stable input blobs before the initial
publication. With the same prepared objects and driver, the cold image
and first no-op matched the earlier output. The leaf edit patched in
place, the dependency was re-placed and a new process took the no-op
route with an identical 757,727,144-byte image and identical manifest.
The local run reused previously sealed identical blobs to fit temporary
storage. After running out of space while storing the restart, it repeated
that no-op with the dependency capture as the source for shared blobs.
The Rust checker verified the original link and all five publications.
Both stale images failed, including the dependency edit with a missing
49-byte atom. These are two observed histories, not a claim that every
restart follows the same route.

The small `bald-lto-build` experiment with `--grow-leaf` expanded an
ordinary read-only version string from 21 to 53 bytes. The replacement
passed with the checked original slot, followed by a full dependency
fallback and a no-op restart. Both stale controls failed.

The add and remove histories now check the change in live function slots
and in unwind search rows (4,208 to 4,209 and back, in separate runs).
Both edits took replacement. Both histories reached the no-op restart
after a dependency fallback and rejected the two stale outputs per history.
The original full Bald experiments placed the live image on OverlayFS.
The linker declined in-place replacement there. During removal all six
images validated and both stale images failed. The two full fallbacks
left the replacement requirement open.

The [history driver](../scripts/validator-corpus.md#exercise-incremental-final-links-from-a-cargo-capture)
can now place the live output and cache on a different filesystem with
`--output-dir`. On tmpfs, adding a function to Bald itself took replacement
and grew the live unwind table from 913,119 to 913,120 rows. Removing it
in a separate history reduced the count by one. The function edits
checked 3,876,901 and 3,876,900 relocation fields respectively. Both
subsequent dependency edits took replacement too. Frozen replay passed
all six stages per history, including both final no-op restarts. Replaying
the stale function and dependency images failed in each direction.

The leaf check covered 1,249,269 contributions, 3,876,900 fields,
175,208,440 bytes, 913,119 unwind records and 174,428 dynamic fields
in 73 seconds. Checking the dependency edit and its initial link took
105 seconds and 6,088,076 KiB peak RSS in one local run. With shared
immutable inputs and only the needed baseline retained, one run of the
same pair took 79 seconds and 3,815,292 KiB. Streaming the prior
image and retaining validated object ranges brought peak RSS to
3,270,340 KiB in another run. These are individual observations on a
shared host. Both counts exclude the same non-allocated DWARF as the cold build. Replaying the preceding
executables against the new inputs failed at the leaf version byte and
the missing current string placement, respectively. This covers
the final native link. Keep the existing release self-host comparison.

#### V1 build evidence

A separate [fresh build](../scripts/verify-validator-cargo-build.py) of
`bald-lto-build` paired 12 build scripts and the CLI itself with their
sealed links. All 13 executable links passed and all 26 changes to entry
instructions and entry references were rejected. The Cargo driver and
rustc remain trusted.

A fresh development build of `bald-elf` linked by Bald passed **24 of 24
native links**. The application covered 2,443,611 relocation fields and
559,698 unwind records. All 22 build scripts passed. The checker rejected
46 changes to entry instructions and references across these executables.

The remaining link was the `bytemuck_derive` proc-macro library. Its 33,239
relocation fields, 6,074 unwind records and 2,077 dynamic fields passed.
Replays with a changed metadata byte, declaration count or pointer addend
each contradicted the unchanged library. A [compiler test](../crates/bald-validate/tests/proc_macro.rs)
also checks actual macro expansion and rejects changes to the output
metadata, both exported addresses and local TLS pairs, including an
exchange of two valid offsets. A separate capture of `serde_derive` 1.0.229
passed 50,038 relocation fields, 7,961 unwind records and 2,557 dynamic
fields. All three stale-object controls failed as expected on that library.

The [joint Cargo build](../scripts/verify-validator-cargo-graph.py)
checked three binaries, the snapshot example, 16 build scripts and both
derive libraries in one build. Cargo invoked no linker on the unchanged
build or restart. A CLI-only edit caused one link. The shared capture
library edit rebuilt four archives and caused exactly two links. Both
consumers used the same new archive digest.

Changing the diagnostic emitted by a private copy of `serde_derive`
and then restoring it caused four native links each time. Cargo rebuilt
the macro, six libraries and all three consumers. The other 18 native
artifacts stayed cached. The plan and manifest readers reported the
expected type in each build. Restoring the macro recovered the pre-edit
digests of every Cargo image and archive. Compiler code generation
and the macro's semantics remain trusted.

All **33 Cargo links** and **23 ordinary incremental publications** passed.
The CLI-only change used replacement. On both macro transitions
`bald-bench` patched in place, `link_snapshot` used replacement and
both `bald-validate` and `serde_derive` fell back to checked full links.
The checker rejected 76 individual object mutations, 22 stale images,
eight stale archives, four stale codegen units and two stale compiler
metadata objects.

The [interruption replay](../scripts/verify-validator-cargo-graph.py)
added **ten publications** from the same captures. With the CLI updated
and `link_snapshot` still using the old dependency, both programs gave
the expected diagnostic for their own version. The second link aborted
after writing the new image and before committing its cache. The checker
verified that image before the next linker process started. Recovery
required a full link with identical inputs, then a null link. Undoing the
archive edit required a replacement for `link_snapshot`. Both consumers
then restarted unchanged. This exercises the linker under interruption
with Cargo inputs. It does not test interruption of Cargo's scheduler.

Five of the incremental publications belong to the derive itself.
A fresh rustc loaded each checked library with its matching captured
`serde` archive. The expansion described a `struct Probe` before the
edit, a `record Probe` after it and a `struct Probe` after restoration.
Changing both the Rust code and metadata still needs full relinking in
this example. The separate [Rust dependency test](../crates/bald-validate/tests/proc_macro.rs)
required an in-place patch and checked the changed expansion in rustc.

The [shared provider history](../crates/bald-validate/tests/hosted_shared.rs)
kept the client executable fixed through a null link, data patch and
function replacement. The final dynamic export still named its original
entry. The validator checked the jump from the prior slot to the current
body, the reserved unwind space and the interposable call. Mutations to
the jump, trap padding, symbol value, size, unwind padding or body each
contradicted the same checked history. This case requires a single strong
function per moved section and an export extent within the original text
section.

The larger growth case exposed a linker bug on GCC 14.2. Bald moved
`plus` to a 54-byte body at `0x6a000` but advertised 54 bytes at
`0x11140`, only 41 bytes before the end of `.text`. The smaller edit
already overlapped the next symbol without crossing the section boundary.
The [symbol writer](../crates/bald-elf-replace-symtab/src/definition.rs)
now sizes the dynamic entry using the target's forwarding jump and leaves
the implementation size in the ordinary symbol table. The x86-64 validator
requires exactly five bytes for the decoded near jump. Both growth cases
reject substituting the body size. On the larger case, glibc's `dladdr1`
reported the corrected size at the same address and calls returned the
same values. Only the dynamic size field and build ID changed.

A second GCC provider history used one unchanged executable through
three growth edits of two exported functions, a shrink, removal and
restoration of a third export, and a null link. The client called both
moved functions and used `dlsym` for the optional one. The validator
rejected jumps to a retired body or another function, a skipped move,
stale instructions and damage to unused loader and unwind storage.
Retired code needs the last checked extension bounds. Retired tables
and search rows need their last verified bytes, which may differ from
the cold ones after a function moves.

The [two-object history](../crates/bald-validate/tests/hosted_publication.rs)
followed simultaneous moves through a consumer rebuild. Renaming two
exports relocated four loader tables. Removing both exports afterward
left old symbol, GNU hash and version rows beyond the new live ends.
These bytes matched the last verified publication. Mutating any of
the three suffixes failed validation. A separate run aborted when
removing the two exports first moved the tables. The interrupted
image passed validation and ran under the existing client before the
full recovery link, unchanged restart and restoration.

With two named GNU version nodes, both growth steps used replacement.
Bald declined replacement for removal and restoration. Both full links
were checked with the same script and original client. The validator
rejected a different assignment of the same names, a hidden default
export, a wrong version marker, a corrupted definition hash and a libc
import that borrowed a local definition index.

The Cargo build exposed another constant-pool ambiguity in the validator
itself. A short `.plt` constant and the longer `.plt.got` could both
reach the same aligned neighbour. The shorter spelling left nonzero
bytes in the proposed padding. The [pool checker](../crates/bald-validate-pool/src/lib.rs)
now checks both gaps before accepting an ordered witness. The preserved
link verified 52,306 contributions and 160,841 relocation fields.

A stale `struct Record` constant began with the complete bytes of a
shorter, unrelated input. Consuming that prefix left the checker unable
to identify the rest of the read-only extension. The [replacement
regression](../crates/bald-validate/tests/hosted_replacement.rs) exercises
a unique local reference followed by a check of every byte, including
one the program never reads. The [pool regression](../crates/bald-validate-merge/tests/pool.rs)
covers a separate issue observed in these builds, where one zero
constant satisfies several alignments before a second copy is required.

An earlier executable-only campaign first passed 22 of 23 links.
An anonymous eight-byte zero in `bald-args-spelling` looked like padding.
The [pool check](../crates/bald-validate-pool/src/lib.rs) now verifies
the ordering of independently located atoms and every alignment gap
before placing that zero. It never reads a reference to infer its target.
The [regression](../crates/bald-validate/tests/merge.rs) changes either
pointer or both together to point to the same aligned padding. Each fails.

| ID | Depends on | Deliverable and decisive check |
| --- | --- | --- |
| T1 | S2–S5 | Admit ordinary Rust rlibs, C++ groups and associated metadata. Check prevailing definitions, boundary symbols, exception and unwind references. Prevent a discarded group's data from providing a live pointer. |
| T2 | S3, S5 | Check identical code folding using proposed equivalence classes. Compare bytes outside fields and recursively check the targets of fields within each class. Enforce address-significance restrictions in safe mode. Reject one pair differing only in a referenced constant. No requirement to fold every possible pair. |
| T3 | S1, S3 | Validate relocatable `-r` output and retained relocations. Match symbol and section identities after renumbering and relocation offsets after concatenation. Validate a second final link too. Reject a wrong addend hidden by a zero initial field. |
| T4 | D6, T1 | Validate ordinary, unmodified C++, Rust and Cargo outputs including startup, live exception metadata, panic/unwind paths and default dependency search. Start with one Cargo binary, then the [workspace rebuild](../scripts/bench-cargo-workspace.py), then ripgrep debug and release. |
| T5 | T4, I4, D7 | Capture a complete link of Bald using Bald. Validate the final executable from its actual inputs, then a leaf edit and a shared dependency edit. Keep the existing [self-host comparison](../scripts/selfhost.sh). Record separately which intermediate links were checked. |
| T6 | A2, T1 | Split LTO at the native object boundary. Check plugin input and prevailing-symbol decisions, capture emitted objects, then validate the native link. Run full and ThinLTO separately, including a changed import. A native pass never attests to IR optimization or code generation. |
| T7 | A2, S4 | Check requested build IDs, split debug references, maps and debug ranges against final placements. Track debug completeness separately. A stripped or sectionless link needs sufficient independent placement evidence and its own explicit coverage claim. |

Only require a transformation for an application when its command or
inputs exercise it. For example, a non-LTO build can close T4 while T6
stays open. A different build with LTO enabled needs a separate result.
Use the [LTO contract](LTO.md) and [thin-index cases](../scripts/verify-thin-index-selection.py)
to define the trusted compiler boundary.

### 6. Application corpus and continuous use

| ID | Depends on | Deliverable and decisive check |
| --- | --- | --- |
| C1 | A2, S1 | Import a pinned final link using the existing [compiler capture](../scripts/capture-linker-invocation.py) and [captured applications](../scripts/bench-captured-apps.py) tools. Check the original invocation and inputs survive replay. A missing SDK, response file or thin member is a blocked case. |
| C2 | C1 | Run an inventory across the [seven Linux applications](BENCHMARKS.md#large-c-corpus). Group blockers by number of distinct applications affected, then by silent-error risk. Keep multi-feature failures visible. Store only manifests, summaries and reduced fixtures in Git. |
| C3 | C2, required D/T rows | Require one release application end to end, starting with Clang. Add its debug build, then each remaining workload below. Retain the original features. Removing an option creates a diagnostic variant and leaves the original open. |
| C4 | C1, D7 | For a rebuildable application, replay no-op, leaf, dependency and structural edits through the compiler driver. Capture a restart and fallback. Require every successful image in the declared sequence, including the one following fallback. Frozen final-link captures alone cannot close this. |
| C5 | C1, A2 | Measure validator wall time, peak memory and bytes examined on small and large cases. Set per-job budgets from repeated runs before making large jobs required. Stream tables or use checked file-backed ranges where needed. Keep validation outside timed linker runs. |

**C1, C4 and C5 local evidence.** The three [repository floor programs](../scripts/verify-validator-floors.py)
ran under two musl SDKs with GCC 14.2. Six cold images and 42 incremental
images passed. The history includes restart, real leaf and dependency
edits, changed-command fallback and the next publication. It rejects 24
stale images and 12 incorrect layout invocations in addition to the 18
cold controls. Five release runs per incremental stage gave a median of
stage medians of 14.24 ms and a maximum RSS of 11,304 KiB on one shared
machine. Measure again on intended runners before setting budgets.

The [archive histories](../scripts/verify-validator-archive-edits.py)
checked 24 GCC and Clang publications with duplicate member names, changes
to which definition wins, removal and transitive extraction. All twelve
stale images failed. The [hosted TLS histories](../scripts/verify-validator-hosted-tls.py)
check the active provider, moved template, previous storage, GOT reservations
and restarts. With commit interruption enabled, both compiler histories
passed all 38 publications, including two interrupted images, two full
recoveries and two no-op restarts. They rejected 28 stale or damaged
images. Each also rejected a skipped predecessor and reported missing
history as unsupported. The interrupted shrink exposed a checker error
when retired TLS storage immediately precedes an eagerly bound GOT.
The mapping check now accounts for that independently checked suffix.

The [minigzip interruption test](../scripts/verify-validator-minigzip.py)
passed 48 publications across two compilers and two binding profiles.
Each of the four histories checked the interrupted image, full recovery,
restart, another archive replacement and final restart. They rejected 38
damaged or stale cases. A separate deliberately incomplete history was
unsupported. Static replacement now checks retired unwind rows against
the last verified image. Substituting another valid row had previously
passed. The [mixed history](../crates/bald-validate/tests/mixed.rs)
now rejects that substitution.

[Smoke CI](../.github/workflows/validator-smoke.yml) checks the Cargo
dependency graph and compiled source paths. It includes 256 permutations
of two versioned imports, checking legal layouts and incorrect targets.
A separate test compares glibc lookup of version names with SysV hashes
zero and one. It checks both version orders and binding modes, and rejects
a coordinated change of name and hash. Replay also rejects an omitted
digest or contradictory observations of equivalent paths.
The [deep job](../.github/workflows/deep-validation.yml) exercises the
16-target Cargo workspace, fresh executable builds, both Rust CLI function
edits, compiler-driven Linux links, archive edits and recovery.

#### Original Mold workload results

On 15 December 2026, Bald linked six of the seven original Linux x86-64
workloads. The [hosted validator](../crates/bald-validate/README.md#hosted-executables)
verified all six sealed images. For each image it rejected a separately
pinned startup object with one altered instruction byte, reporting an
unrelocated byte mismatch at offset zero. These checks cover the runtime
image. They exclude non-allocated DWARF contents and do not exercise edits.

| Workload | Pinned files | Replay | Stale input | Contributions | Relocation fields | Unwind records | Dynamic fields |
| --- | ---: | --- | --- | ---: | ---: | ---: | ---: |
| Clang debug | 219 | Verified | Rejected | 771,238 | 6,240,099 | 1,202,001 | 375,777 |
| Clang release | 219 | Verified | Rejected | 232,073 | 3,057,047 | 165,289 | 261,536 |
| ClickHouse release | 1,092 | Verified | Rejected | 1,619,607 | 11,804,803 | 718,243 | 1,171,665 |
| Firefox debug | 2,652 | Verified | Rejected | 2,176,510 | 11,291,696 | 1,849,072 | 630,056 |
| Firefox release | 2,648 | Verified | Rejected | 469,210 | 3,831,834 | 324,036 | 487,186 |
| Godot release | 151 | Verified | Rejected | 172,470 | 3,858,784 | 177,743 | 306,938 |
| Chrome x86-64 release | 45,308 | Verified | Rejected | 1,497,598 | 16,035,563 | 776,816 | 1,052,415 |

All seven input sets, including the original response files, matched the
[SHA-256 manifest](../scripts/corpora/mold-readme.json.gz) for the
[Zenodo archive](https://zenodo.org/records/21882261). Clang debug's
response file names 18.1 GiB of inputs on a host with 16 GiB of RAM.
The originals and their sealed copies alone exceed the 32 GiB filesystem.
Only the streaming input check completed for this workload.

The runs used the changes on top of `23ad3c4a3c` that landed in
`29ed7b64c1`. The release validator's SHA-256 was
`e4336f7b4094fa7764926337f505c5064b3eebacae98b134e2df3d074166bcfb`.
We combined individual [corpus harness](../scripts/validator-corpus.md#link-and-validate-the-seven-benchmark-workloads)
runs with `--runs 0 --timeout 1800`. To finish the remaining case on a
larger host, build the release tools and run from the repository root.

```sh
python3 scripts/validator-corpus.py --workload clang-debug --archive bench.tar.gz \
    --linker target/release/bald-elf --snapshot target/release/examples/link_snapshot \
    --validator target/release/bald-validate --runs 0 --timeout 1800 --json clang-debug.json
```

On 18 December 2026 the remaining case ran on a Ryzen 9 7950X3D host with
125 GiB of RAM, from the extracted corpus (`--inputs`). It first stopped at
three validator gaps, each closed with a regression test:

- **Reordered lazy members with overlapping providers.** Weak copies of a
  `std::pair` constructor in several `libclangCodeGen.a` members, outside
  one shared COMDAT signature, were refused. Bald loads a batch in input
  order, and that order also decides between copies only load order
  decides ([output-order policy](output-order-policy.md)); the
  [archive policy](../crates/bald-validate-archive/src/policy.rs) now
  places the batch so, and later checks verify the winner.
- **GNU unique objects shadowing a DSO.** GCC emits C++ static data
  members such as `std::numeric_limits<double>::max_digits10` as
  `STB_GNU_UNIQUE`, and `libstdc++.so` defines them too. The archive model
  now counts such a definition as a regular winner, and the export check
  accepts it shadowing the DSO's object, keeping its binding.
- **`.bss` placement with equal extents.** LLD-mode Bald places each file's
  contributions as one chunk at its strongest alignment. The model
  preferred ordinary placement whenever its extent fit, and here both came
  to the same extent (`UniformityAnalysis.cpp.o` has a 32-byte-aligned
  COMDAT `.bss`), so an exported `.bss` symbol appeared 8 bytes off. Where
  both fit, the [placement model](../crates/bald-validate-placement/src/ordinary.rs)
  now takes the chunked layout.

The replay then verified the sealed image and rejected the stale startup
object.

The same day, ClickHouse release and Firefox debug no longer verified,
although Bald's images still passed the validator from `29ed7b64c1`. The
DWARF field check added on 16 December (`c247a25900`) had three gaps,
each now covered by a regression test:

- An output debug section whose inputs are all empty (`.debug_pubnames`
  from Firefox's libjpeg assembly) is kept by LLD and Bald; GNU ld drops it.
- DWARF fields into merged strings (`.rodata.str1.1` section symbol plus
  offset, from `.debug_addr` and `.debug_info`) had no placement. The
  string pool now resolves them with the ordinary references, and a field
  naming a string section that collection dropped expects the tombstone.
- A name with no regular definition (`FT_Done_Size`, from a template
  argument whose only code use did not survive) is 0 outside allocated
  sections, as LLD and GNU ld write it, unless an executable imports it
  and could give it a canonical PLT.

Repeated wall time and peak RSS measurements remain open for all seven.
Use the [corpus workflow](../.github/workflows/validator-corpus.yml) on a
provisioned runner before setting scheduling budgets.

## 7. Other architectures and formats

A target is a separate project with its own baseline. Reuse checked ranges,
diagnostics, replay conventions and evidence standards where they actually
fit. Introduce a shared abstraction only after two implementations need it.
Keep each format’s native identities and loading model.

For each row, first freeze a direct-object link and a reference toolchain,
then add selection, binding, placement and field checks together. Graduate
to a compiled application, a deliberately wrong output and an edit history
where incremental mode exists. Record the exact target, ABI, driver and
output kind. A port of the reader alone earns no application coverage.

| ID | First target and expansion | What the validator must independently establish |
| --- | --- | --- |
| X1 | AArch64 ELF after the x86-64 static program gate | Decode paired page and low-address fields, range-extension veneers, instruction transformations and branch-protection notes. Reject a valid veneer to the wrong symbol. Run a compiled program under a native or emulated runtime. |
| X2 | RISC-V ELF, then i386 and ARM | Check HI/LO identity, relaxation and alignment after size changes. On 32-bit targets cover implicit addends, address width and ARM/Thumb state. Require boundary cases at both sides of each supported range. |
| X3 | Remaining [ELF targets](compatibility.md) individually | Track LoongArch, PowerPC 32/64 and ABI variants, s390x, m68k, SPARC V9, SuperH and supported endianness separately. Use the [cross-ELF corpus](../scripts/generate-cross-elf-corpus.py). Prioritize by captures and observed failures. |
| W1 | Wasm32 static module, then memory64 and supported shared forms | Check function, type, table and global index remapping, section GC, element/data initialization, imports, exports and LEB rewrites. Reject a type-correct call to the wrong function. Advance to a [captured application](../scripts/wasm_capture_applications.py). |
| M1 | Mach-O arm64 executable and dylib, then x86-64 | Check archive loading, coalescing, dead stripping, branch islands, load commands, symbol ordinals, chained fixups, compact unwind and requested signatures. Reject a correctly encoded bind to the wrong dylib. Use [macOS captures](../scripts/bench-macho-captures.py). |
| P1 | PE/COFF x86-64 EXE and DLL, then ARM64 and i386 | Check COMDAT selection, section ordering, imports, exports, base relocations, unwind and TLS directories. Reject a wrong IAT slot after rebasing. Validate PDB identity and ranges separately. Use [Windows application edits](../scripts/bench-incremental-windows-apps.py). |

**X1 evidence.** The [AArch64 profile](../crates/bald-validate-aarch64)
uses Clang and both Bald and LLD. Freestanding links check branch
protection, address pairs, long branches via veneers and relaxation.
The edit series has seven executable stages, including two patches,
one no-op and three full fallbacks after the initial link. QEMU verifies
the expected return values separately. This does not cover a hosted
AArch64 runtime or untested targets.

**X2 evidence.** The [RV64 profile](../crates/bald-validate-riscv64)
checks relaxed and unrelaxed direct links, paired references, alignment,
compressed and ordinary branches across shortened calls, and edits with
reserved slots. The [ELF32 profile](../crates/bald-validate-elf32)
checks implicit addends in i386 assembly and compiler output and eight
combinations of ARM and Thumb code across the entry, bridge and C body.
QEMU ran the outputs from Bald and LLD. The ARM cases cover simple
CANTUNWIND records only. Each 32-bit target also has a six-publication
edit history covering changed inputs, a no-op and full fallbacks.
Only i386 demonstrated in-place data patches in this pair. These profiles
exclude dynamic loading.

The [ELF32 zlib probe](../scripts/verify-validator-elf32.py) checks
12 three-object links across i386 and ARMv7, Bald and LLD and three
wrapper variants. All 108 checksums matched Python under QEMU. Switching
from `adler32` to `adler32_z` kept the results unchanged. All four stale
calls still failed validation. The ARM input has consecutive functions
and explicit CANTUNWIND records. The terminal entry used to point inside
the last contribution even though the checksum code ran correctly.
[The LLD-mode correction](https://github.com/kevinheavey/bald/commit/56d4c2d37a)
places it at the end of text. Keep the short-index control to detect a
recurrence.

**W1 evidence.** The [Wasm validator](../crates/bald-validate-wasm)
checks unstripped static direct calls, signatures, GC, function identity,
exports, integer bodies, stack and memory layout and incremental slots.
A type-correct call to the wrong function still ran under Node. It
returned 19 instead of 42 and failed the relocation check. The wide
case crosses index 127, swaps names with calls, and accepts an equivalent
reordering when the bodies move too. A disconnected recursive pair
tests both retention and removal. The [Adler-32 harness](../scripts/verify-validator-wasm.py)
uses four cold links and five incremental stages for each of wasm32 and
memory64. Calling `adler32_z` directly preserves all nine checksums
but the previous image has an extra live function. This is a real
zlib routine with a wrapper.

The [array cases](../crates/bald-validate-wasm/tests/array/mod.rs)
check the sole live wasm32 byte array from a separate object. The
relocation and active segment must independently point to the ABI base.
Changing both together would let the code read the correct data at a
wrong address. The checker rejects that image, a changed unused tail
byte and a shortened signed LEB disguised by a no-op. A separate local
Adler-32 probe linked this form across Bald, incremental Bald and LLD
with GC enabled and disabled. Full application captures, general data
initialization, indirect calls and shared modules remain open.

**P1 evidence.** The [Windows x64 profile](../crates/bald-validate-pe)
checks direct COFF objects, COMDATs, both import-library indexes, named
imports and exports, TLS, unwind and base relocations. It applies the
image's fixups and rechecks all fields at another base. In the
[zlib campaign](../scripts/verify-validator-pe.py), LLD, fresh Bald and
incremental Bald each published five DLL/EXE pairs. All 30 images passed
and all 15 pairs ran under Wine. The checks rejected 75 negative controls
and 15 stale images, including swapped calls with identical checksums.
The incremental history used five patch links and three no-ops across
both images.

The [PDB check](../crates/bald-validate-pe/src/pdb.rs) passed the same
15 EXE publications with CodeView enabled. It checks RSDS and DBI
identity, PE section headers, section maps and attribution of direct
object ranges and CRCs. All 36 PDB controls failed as required, including
six stale files carrying the current GUID and ages. Debug symbols, types
and lines remain open.

The [Windows application campaign](../scripts/verify-validator-pe-app.py)
uses C and C++ inputs, four static archives, zlib, MSVCRT and Kernel32.
On Linux with each of LLVM 18 and 19, 24 EXE/PDB pairs passed across
LLD, fresh Bald and incremental Bald. Wine passed 117 execution checks
per toolchain. Each campaign rejected 15 stale images and 18 controls,
including consistently wrong archive indexes and swapped CRT thunk
destinations. Three edits to a dormant member correctly preserved validity.
Removing compression leaves six live members and, only on the patch
route, three verified retained ones. The incremental sequence includes
four patches, two full relinks and a no-op after the initial link.

The [native Windows job](../.github/workflows/validator-windows.yml)
runs both the explicit gzip campaign and a compiler-driven variant.
Clang in clang-cl mode supplies three direct objects and six default
libraries via directives. Eleven extracted members include MinGW-w64's
compiled cinitexe.o, fixture startup code and a COFF weak alias.
The checker follows both that alias and a directive fallback, including
a strong override, and checks the order of two C++ constructors before
and after rebasing. MSVCRT runs the SDK arrays. The additional history
requires 24 accepted EXE/PDB pairs, 18 stale rejections, 16 targeted
controls and 120 executions. The incremental run has six full links,
one patch and one no-op. The checker trusts the supplied resolution of
library basenames to files. The complete Microsoft startup libraries
and arbitrary compiler driver search paths remain open.

Fresh optimized driver links cover `/opt:ref` with and without `/opt:icf`.
The checker tracks associative unwind data, references through cycles,
the live thunk subset and exact folding of relocation-free leaf code and
unwind records. On LLD it additionally checks the narrow string pool,
including the shared empty suffix. Four six-step histories require
24 EXE/PDB pairs, 16 stale rejections, four accepted dormant edits,
eight negative controls and 120 executions. The ICF edit that leaves
both surviving bodies unchanged must fail on the stale call to middle.
The [bounded reachability test](../crates/bald-validate-coff/tests/reachability.rs)
compares every three-node dependency graph and entry root subset against
paths of length at most three.

Next expand to general ICF with relocations, C++ exception handling
and larger application captures. ARM64 and i386 remain separate targets.

Start a second format only after A2 and the first end-to-end ELF
application, unless a concrete regression warrants pulling one forward.
Use [Mach-O and Wasm histories](../crates/bald-test-support-fuzz/examples/fuzz-incremental-foreign)
and the [PE relink generator](../crates/bald-test-support-fuzz/examples/fuzz-pe-relink-behavior)
as independent comparisons during those ports.

## How to run the project

Keep this file as the work queue and the validator README as the usage
contract. Update both when the accepted set changes. Keep the
[compatibility reference](compatibility.md) as the list of linker features
to compare against. A feature outside the validator stays visible even
when Bald implements it. Review new linker features for additional proof
obligations or explicit unsupported outcomes.

### Assurance work that follows every extension

| ID | Ongoing requirement | Evidence to keep |
| --- | --- | --- |
| Q1 | Reader and inventory integrity | Compare raw indices, names and counts with binutils or LLVM tools. Fuzz truncation, cross-table indices, integer limits, duplicate rows and adversarial sizes. Assert no panic, runaway allocation or accidental pass. |
| Q2 | Independent semantic checks | Use Kani on executable predicates with independent arithmetic, exhaustive small graph or selection models where useful, and mutations of the actual checker. State bounds and assumptions alongside each result. Keep [production proofs](kani-roadmap.md) separate. |
| Q3 | Composition | Mutate both a wrong field and the metadata that appears to justify it. Omit, repeat, swap and replay placement rows. Require rejection for the intended reason and acceptance of a second valid layout. |
| Q4 | Failure triage | Reproduce with frozen inputs. Separate bad output, checker bug, unsupported semantics and capture error. Minimize to a checked-in reproducer. Preserve the failing revision and require the fixed revision to pass. |
| Q5 | CI and independence | Check Cargo dependencies in both directions. Run small positive and negative cases on relevant changes, full histories in deep validation, and pinned external captures on provisioned hosts. Missing prerequisites never produce a green coverage result. |

The [span classification](../crates/bald-validate-merge/src/prior.rs) is
[proved in Lean](../verification/aeneas/MergeSpan.lean) to separate live,
inactive and corrupt spans for sections of any length. It does not prove
which section owns a string. Separate fixed-register tests exhaust
the AArch64 ADR displacement, ARM and Thumb MOVW/MOVT immediates,
and RV64 J, B, CJ and CB displacements. The RV64 edit test checks
81 four-call schedules at 33 input boundaries. These finite domains
exclude arbitrary instructions, registers and layouts.

Keep [output consistency](../scripts/verify-output.py), [fresh-link comparisons](../scripts/verify-relink.py),
execution tests and performance measurements. A valid link can differ
from a reference byte-for-byte, and two linkers can share a mistake.
For failed links, use separate rejection tests for missing symbols,
duplicate definitions, range errors and unsupported flags. The successful
image validator cannot establish diagnostic quality or completeness of
rejection behavior.

### Reporting and decisions

* **One row per pinned case and step.** Record case ID, parent history,
  compiler and linker revisions, target, settings, input digest, expected
  route, observed route, promised properties, verdict, first failure,
  additional known blockers, counts and reproduction command. Keep raw
  artifacts outside Git. Separate reproducible fixtures from local probes.
* **Show the denominator.** Report complete passes, contradictions,
  unsupported cases, checker errors and unavailable cases for every
  named suite. Also report whole histories passed over attempted and
  scheduled. A history with one unchecked intermediate step cannot pass.
  Never combine field counts and application counts into one percentage.
* **Ratchet required coverage.** Once a pinned case passes with its negative
  control, require it. A regression to unsupported is a failure. Record
  additions, removals and changed toolchains explicitly. A replacement
  fixture starts a new series.
* **Review at each application gate.** Publish the smallest remaining
  blocker set, the next application each change would unlock, validator
  cost and the most recent wrong image caught. Reorder unstarted work
  from that evidence. Estimate the next gate from measured work after
  inventory, keeping distant formats as separate estimates.
* **Stop at the trust boundary.** If the only way forward is to repeat
  a complex optimizing search or trust the result being checked, write
  down the missing evidence and leave the claim open. Maintain a narrow
  differential or property test in the meantime.

## Next Linux milestones

**Proposed work after V1, 14 December 2026.** Start with one question.
Can an application keep using a library after two archive members change,
an export moves, and a rebuild is interrupted? Check the library, the
original executable and the rebuilt executable from their respective
inputs. Separately decide whether each executable can use the particular
library now installed. A correct old link can be incompatible with a
correct new library.

Use Linux x86-64 first. Keep the independent Rust checker off the link
path. Use the compiler harnesses to collect inputs and run programs.
For each row, keep a valid example, a narrowly damaged example that fails
for the intended reason, and a clear boundary for missing evidence.
Record the observed route. A clean fallback exercises recovery and
cannot establish that replacement worked.

**Evidence from the Linux campaign, 14–15 December 2026**

| Rows | What passed | Scope and route |
| --- | --- | --- |
| 1–4 | [Publication](../crates/bald-validate/tests/hosted_publication.rs) and [winner](../crates/bald-validate/tests/hosted_winner.rs) tests | Regular archive edits include replacements. The thin case uses same-size patches. Changing extraction and restoring the weak winner took full links. Removing the optional function uses dynamic lookup. A remaining dynamic relocation to a removed export triggered a full link. |
| 5–8 | [Two versions](../crates/bald-validate/tests/hosted_versions.rs), [script](../crates/bald-validate/tests/hosted_script.rs) and [provider order](../crates/bald-validate/tests/hosted_transitive.rs) | Direct isolated strong function aliases, exact names, earlier parents, selected local rules and a fixed transitive scope. The original and rebuilt clients keep their own link-time proofs. |
| 9–12 | Interrupted shrink, partial regrowth, second shrink, [TLS with exports](../crates/bald-validate/tests/hosted_tls.rs) and [ordered replay](../crates/bald-validate-application/README.md) | Two TLS replacements with a stable protected-data extent. Eight library images and two PIE clients, 16 version checks. An external digest binds order and roles. The recorder is trusted to observe every publication. |
| 13–15 | [Shared zlib](../scripts/verify-validator-shared-zlib.py), [C++ dispatch and exceptions](../crates/bald-validate/tests/hosted_cpp.rs) and [Ninja](../scripts/verify-validator-ninja.py) | Unmodified upstream zlib map and two provider replacements. Two virtual method moves. Ninja and its test program shared the edited archive. The Clang test run excludes SubprocessTest. |
| 16–17 | [Mixed native Cargo rebuild](../scripts/validator-corpus.md#follow-a-native-archive-through-two-cargo-binaries) and [release ripgrep](../scripts/verify-validator-ripgrep.py) | Seven Cargo links and eleven native-pair publications including interruption. Each of four release ripgrep edits exceeded the 1 MiB inspection limit and took a full link. |
| 18–19 | [ThinLTO minigzip](../scripts/verify-validator-thinlto.py) and [separate DWARF](../crates/bald-validate-debug/README.md) | The three IR modules provide the compression policy. Compiler transformations remain trusted. Two fresh split-debug links per compiler move a function to a different address and line. |
| 20 | Correlated mutations and alternative layouts | Wrong calls with consistent symbols, paired PLT and lookup changes, substituted vtable targets and old debug addresses with refreshed checksums are rejected. Keep adding such cases with each extension. |
| 21 | [Repeated history measurements](../scripts/validator-corpus.md#repeat-the-bald-self-link-on-a-dedicated-runner) | Both [full Bald histories](#full-bald-replay-on-shared-storage) passed on a shared host. Dedicated repetitions and scheduling budgets remain open. |
| 22–23 | [Six original Mold links and six stale-input controls](#original-mold-workload-results) | Clang release passed with the original `--export-dynamic` that blocked the [earlier stream](https://github.com/kevinheavey/bald/actions/runs/49316931601). Clang debug needs a larger host. |
| 24 | Smoke tests, [deep campaign](../.github/workflows/deep-validation.yml) and opt-in scale workflow | Deep validation records attempted and completed application histories, routes and reproduction commands. Scheduled runner results require a provisioned host. |

#### Full Bald replay on shared storage

On 14 December 2026 the [scale harness](../scripts/validator-corpus.md#repeat-the-bald-self-link-on-a-dedicated-runner)
at `fa6ff5d3bb` checked one addition and one removal with Rust 1.100.0
on Linux x86-64. Use the release command there with `--repetitions 1`,
`--scratch` on OverlayFS and `--output-scratch /dev/shm` on executable
tmpfs. The original 538,612,408-byte Cargo image passed with 3,923,481
relocation fields and 923,373 unwind records.

Both histories passed all five incremental publications. The function
and dependency edits each used replacement. Adding the function increased
the unwind count from 923,373 to 923,374 and removal reversed the change.
All four stale images failed. The first no-op and final restart each
reproduced the preceding manifest and image.

The first five timings are validation seconds per stage in one continuous
replay. Load time is summed separately across those stages. Peak RSS is
for the replay process. Retained storage includes the capture, snapshots,
live image and cache across both volumes.

| Edit | Cold | No-op | Function | Dependency | Restart | Load (s) | Peak RSS (GiB) | Retained (GiB) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Add | 32.2 | 20.3 | 19.7 | 22.8 | 21.3 | 24.0 | 3.85 | 4.87 |
| Remove | 22.3 | 22.5 | 19.5 | 19.6 | 19.5 | 11.3 | 3.85 | 4.87 |

These single trials on a shared host leave the dedicated-runner budget open.

#### Resident memory after dropping a Bald history

On 14 December 2026 I replayed one 575,314,496-byte incremental Bald
image twice in each fresh process with the release
[history profiler](../scripts/validator-corpus.md#profile-a-continuous-linux-replay)
built at `8b6fd64a14`. This isolates cold validation and a byte-identical
no-op. Reuse one sealed cold capture as both arguments with
`profile_history "$cold" "$pin" --after "$cold" "$pin"`.

All three configurations verified both links on Linux x86-64. Each row
is one trial on the shared host. RSS is in MiB. The last two readings
bracket dropping the history after releasing the input and image handles.
Time sums both validations and excludes loading.

| Allocator | Peak RSS | Before drop | After drop | Validation (s) |
| --- | ---: | ---: | ---: | ---: |
| glibc 2.41 defaults | 3,760.6 | 3,211.6 | 2,963.9 | 44.5 |
| glibc, fixed 128 KiB thresholds | 3,762.5 | 3,200.1 | 1,671.9 | 47.8 |
| jemalloc 5.3.0, immediate decay | 3,925.0 | 1,603.6 | 27.6 | 49.4 |

The second process used
`GLIBC_TUNABLES=glibc.malloc.mmap_threshold=131072:glibc.malloc.trim_threshold=131072`.
The third preloaded `libjemalloc.so.2` with
`MALLOC_CONF=dirty_decay_ms:0,muzzy_decay_ms:0,stats_print:true`.

A diagnostic exit hook in the default process read `mallinfo2()` after
the JSON report. It found 3,103,003,072 free arena bytes, 716,352 in use
and zero bytes in separate malloc mappings. Calling `malloc_trim(0)`
there reduced `VmRSS` from 3,035,124 to 10,956 KiB. Allocator retention
explains nearly all the final RSS in this trial.

The peak needs separate work. In another default replay a helper thread
sampled `mallinfo2().uordblks + hblkhd` about every 50 ms. The highest
sample was 3.64 GiB during cold validation and 3.65 GiB during the no-op.
The process peaked at 3.67 GiB RSS. The allocator counts include overhead
and sampling can miss short peaks. Both maxima came near the end of
validation.

A separate jemalloc heap profile pointed to the per-section trees in
`bald_validate_frames::inputs`. Even a single frame needed a whole tree
node. Sorting a vector sized for that section keeps the complete set
comparison for folded functions and the duplicate PC check.

I compared this change with `4bf8eb4f64` on the same cold capture and
no-op. Both runs used glibc defaults, the same sampling hook and release
builds with LTO disabled and 16 codegen units. Both verified. Peak RSS
fell from 3,761.0 to 3,114.7 MiB (17.2%). The largest sampled allocation total
fell from 3,730.0 to 3,101.3 MiB. This single pair measures the two-link replay
only. Repeat the five-stage trials before setting a budget.

### A. Identify what changed inside a library

Build on the [archive edits](../scripts/verify-validator-archive-edits.py)
and [two-object publications](../crates/bald-validate/tests/hosted_publication.rs).
The combined case changes the exported definitions of several selected
archive members in a hosted shared library.

| # | Work | Evidence needed to close it |
| --- | --- | --- |
| 1 | Identify regular archive members across rebuilds | Distinguish repeated archives and duplicate names. Grow the first member so the next offset changes. Establish each match from captured inputs or report ambiguity. Reject a swapped owner. |
| 2 | Follow external members of thin archives | Edit two backing objects and replay after removing the build tree. Catch a stale external object even when the archive file is unchanged. |
| 3 | Recompute the winning definitions | Add a reference that pulls a new member, switch a weak winner to a strong one, then undo it. Reject a call to the displaced body even when that body still exists. |
| 4 | Move code across archive members | Grow two functions twice, shrink one and remove the other. Check entry jumps, callers, address-taken pointers and unwind ranges. Reject a jump into the right archive but the wrong function. |

### B. Check upgrades from both clients' perspectives

Extend the [provider and client tests](../crates/bald-validate/tests/hosted_service.rs).
Keep the SONAME fixed for the first three steps. Preserve the original
client's link-time inputs when testing a proposed runtime replacement.

| # | Work | Evidence needed to close it |
| --- | --- | --- |
| 5 | Change only the version script | With identical objects, replace a required version. Validate the fresh library and rebuilt client, identify the old client's unsatisfied requirement and compare with glibc. |
| 6 | Preserve an old interface while changing the default | Introduce two versions of one hosted function. Prove which implementation each client requests. Reject a swapped default even when names and hashes agree. |
| 7 | Check realistic export controls | Start with exact globals and a final local wildcard. Then cover parent nodes exercised by a real script. Check public lookup, hidden helpers and version ancestry separately. |
| 8 | Follow transitive providers | Use an executable, a wrapper library and two competing providers in a frozen search scope. Change dependency order and retention. Reject a coherent call and lookup record that select an ineligible provider. |

### C. Check the whole update and recovery

The [existing publication test](../crates/bald-validate/tests/hosted_publication.rs)
already checks one interrupted table move. Now combine changes that
compete for space or cross a publication boundary.

| # | Work | Evidence needed to close it |
| --- | --- | --- |
| 9 | Interrupt a second resize | After moving the tables, shrink, partially regrow and shrink again. Interrupt each transition in separate runs. Check retired rows against the last verified bytes and reject a plausible older suffix. |
| 10 | Combine TLS and export changes | Move a TLS template in a library with a separate `.data.rel.ro` section while exports change. Check GOT ownership, protected pointers and initialization on two threads. Reject an equal offset in another module. |
| 11 | Replay an ordered application history | Extend the existing pinned Cargo history approach to libraries and clients. Cover a missing step, reordered steps, a failed validation and a full reset. Only accepted predecessors may supply evidence. |
| 12 | Run the combined upgrade | Build the library from two changing archive members. Move exports, rename an optional export, interrupt publication, recover, restart, edit again and rebuild the client. Check every published image, both clients' requirements and a rollback. |

**First milestone closes at 12.** Require both a compatible update and
a deliberate ABI break, each with the expected result for the original
client. Exercise a genuine replacement and a genuine full recovery. Keep
the provider and both client captures independently replayable. A loader
probe corroborates a prediction about the frozen libraries. It cannot
establish correctness for arbitrary runtime search paths or plugins.

### D. Make real builds drive the next extensions

| # | Work | Evidence needed to close it |
| --- | --- | --- |
| 13 | Build shared zlib and minigzip | Reuse the [pinned zlib source](../scripts/verify-validator-minigzip.py). Keep the upstream version map. Check the library and executable, rebuild after a library edit and verify compression round trips. Record any unsupported script construct before implementing it. |
| 14 | Exercise C++ across a library boundary | Move a virtual method and throw across the boundary. Verify vtables, RTTI, landing pads and unwind entries. Reject a pointer to a different, valid method. |
| 15 | Extend Ninja beyond its existing executable edits | Replay an archive change through both Ninja and its test executable. Verify the exact archive each consumed and reject a stale switch entry or typeinfo reference. |
| 16 | Exercise a mixed Cargo and native build | Have a build script rebuild a C archive used by two Rust binaries. Account for each native link and cached output. Interrupt between consumers, then verify the resumed build and reject a stale native member. |
| 17 | Explain release ripgrep fallbacks | Record the first decline for each existing release edit. If a supported release edit reaches replacement, prove the full history and undo. Keep genuine full links and any linker optimization work separately reported. |
| 18 | Check a real ThinLTO rebuild | Change a cross-unit import in an application. Bind the resolution transcript and emitted native objects to that build. Reject a stale transcript or mismatched native object. Compiler optimization remains trusted. |
| 19 | Pair debug information with edited code | Follow a moved function through a real split-debug build. Require the right companion, range and line mapping. Reject an old companion paired with a new image. Report native and debug verdicts separately. |
| 20 | Test the validator against plausible wrong answers | For each new history change a target and its supporting metadata together. Include a legal alternative layout. Reduce any silent acceptance to a small regression and run it in smoke CI. Start this work alongside each feature. |

### E. Establish scale and repeatability in parallel

| # | Work | Evidence needed to close it |
| --- | --- | --- |
| 21 | Repeat Bald's large self-link histories | On a dedicated runner repeat cold, function addition, removal, dependency and restart cases. Report time, peak RSS, scratch space and retained memory by stage. Set scheduling budgets from those runs. |
| 22 | Replay the original Clang release link | [Passed](#original-mold-workload-results). Keep the original flags, pinned inputs and stale startup control on repeat runs. |
| 23 | Finish the original application set | Run [Clang debug](#original-mold-workload-results) with enough RAM and scratch space for capture and replay. Require the same image check and stale-input rejection as the other six. |
| 24 | Keep passing histories passing | Add small regressions to smoke CI, compiler histories to deep validation and measured large runs to scheduled jobs. Report complete histories over attempted and planned, route changes, unsupported cases and the command to reproduce each failure. |

At each review, show the largest complete build, the longest fully
checked history, the last wrong image rejected and the next blocker
that affects multiple applications. Keep the [seven original workloads](#6-application-corpus-and-continuous-use)
separate from rebuildable projects. Neither depends on the other.
