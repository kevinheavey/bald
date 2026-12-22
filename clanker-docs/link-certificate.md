# What an incremental ELF link can certify

Suppose a caller still refers to a weak function. The function grows,
another object adds a strong definition, and the caller never changes.
A matching timestamp on the caller says nothing about where its call
and its saved function pointer should go.

[LinkObjects.from_commands](../verification/LinkInvocation.lean) checks
a finite history of static x86-64 ELF outputs against the **captured
command and its input files**. Each success needs one executable.
The checker reconstructs the source contributions, determines the winner
for each reference, recovers the placement, then derives the bytes of
a fresh link at that placement. For direct links, every live relocation
and ordinary byte in the reconstructed contributions must agree.
For a retained function entry, the checker additionally follows the jump
from that entry to the selected body. It can also check
rejected revisions by proving that the input violates the strict resolution
rules. [rejection_preserves](../verification/LinkInvocation.lean) ties both
complete snapshots to the last published executable, even across consecutive
failures. Replay starts with no previous file, so a rejection cannot be
the first event in the command manifest.

The [executable Lean linker](link-reference.md) also constructs a
fresh ELF file from the inputs for a static subset. It shares the
definition of correct live fields with this checker. The two files
can use different addresses and offsets.

The theorem quantifies over all histories accepted by this offline
checker. An [opt-in driver](link-driver.md) also checks each candidate
before publication. It retries with a fresh link if the incremental
attempt fails or produces an invalid candidate. If neither passes, the
previous public file remains intact. The default Rust command runs
without this gate.

The [combined production proof](link-pipeline.md) now connects a
successful normal Rust path to a checked snapshot under explicit call
and capture assumptions. **Default native failure can withdraw an image.**
In a [late failure test](link-transaction.md) outside the command grammar
below, three of five invocations removed the previous executable. The
opt-in driver isolates the public file from these producer effects.

## What the proof connects

| Stage | Result |
| --- | --- |
| [Command](../verification/LinkConfig.lean) | Require the entire recorded argument list to round-trip. Derive input order and GC. Read the optional absolute assignment from a decimal flag or the exact script bytes. |
| [Archive](../verification/LinkAr.lean) | Walk physical GNU archive headers. Match every index name and member offset against the embedded objects in order. For any remaining pool of members the first index hit agrees with a scan of their definitions. |
| [ELF inputs](../verification/LinkObjects.lean) | Read ET_REL section data, names, symbols, COMDAT groups and RELA records. Keep a literal for every ordinary byte outside a relocation. Assign section identities by file and section index. |
| [Resolution](link-resolve.md) | Follow ordered archive demand, discard losing groups, select the first surviving strong definition or the first weak one, then compute reachability from the entry when GC is enabled. A separate positional specification gives the winner. |
| [Binding reuse](../verification/LinkPlan.lean) | Validate cached rows against their ordered candidates and independent winner rule. No cache integrity premise is needed. A row can never supply a placed address. The old cache and an arbitrary extra list can contain stale, missing, extra or contradictory results. |
| [Layout and repair](link-layout.md) | Compute current virtual places, file offsets, addresses and encodings. Check fit, field separation and coverage. A previously valid physical field can stay only if its required encoding is unchanged. |
| [Revision policy](../verification/LinkHistory.lean) | Try repair or force a full build. If repair declines, try a fresh layout. Refusal preserves the entire modeled state. For all finite revisions, each success agrees with every successful fresh construction of the same source. This theorem covers the executable Lean algorithm. |
| [Actual files](../verification/LinkAudit.lean) | Recover each live section through its surviving labels, check binding, symbol size, entry, PT_LOAD coverage and permissions, and compare every reconstructed field with the physical file. |
| [Forwarding](../verification/LinkForward.lean) | Infer one public entry from an ABS64 reference. Check its executable mapping, the jump and every redirected use. Every other field must still agree byte for byte with the direct reconstruction. |
| [Unwind ranges](link-unwind.md) | Match live section ranges to physical frame records and the search index. For every program counter, lookup returns exactly the live range containing it. |
| [History certificate](../verification/LinkCertificate.lean) | For direct and forwarded images, the body layout provides a feasible fallback. The Lean policy succeeds with the same observations for any old image, cache, proposed placement and reuse flag. The omission theorems characterize exactly which physical fields a whole-field writer may skip, including the jump. |

At a **fixed placement** with the same entry strategy, equality means
per-field byte equality.
For **different placements**, compare in input site order after adding
back the place for a relative field and subtracting the current resolved
target modulo 2⁶⁴. This preserves addends and literal bytes. The checker
validates the target before normalization and interprets absolute
bytes and halfwords using the sign of the validated input expression.
[Correct.targets](../verification/LinkResolveTargets.lean) recovers the
actual destination of a direct call with addend −4 and the value of an
absolute 64-bit function pointer with zero addend from the output bytes.
Both must address the winner selected by the source rules. This catches
a stale pointer even if the caller, pointer and target all moved.

## Evidence from Rust

[Pipeline.certified](../verification/LinkPipeline.lean) combines the
normal dispatch and transaction paths with an approved file, the expanded
input bytes and the cache placement. A fast success selects reuse in
reconstruction. A decline followed by successful expansion selects a full
build. For arbitrary old state and supplemental binding rows, the result
has usable refreshed bindings and agrees with every successful fresh
construction. Both paths require successful completion and commit.
The theorem assumes the paths and the checked snapshot describe the
same execution. Statistics alone cannot recover internal call results.

* [Observed calls](link-observer-build.md) supply those results from
  a private build of the Rust linker. Lean checked 68 full preparations
  including two refusals, and 45 fast completions. On full paths it
  matched the bytes of all 335 input units, including eight archive
  members, and the selected file ordinals. All 113 commands agreed with
  ordinary runs on inputs, routes and output bytes. Fast paths use
  saved state and do not supply a fresh expansion.
* [Input expansion](link-inputs.md) reruns the production argument reader
  and expander. Lean matched 540 units across all 109 default commands
  and 2,785 across 558 commands in the longer walk. This includes the
  unselected archive members. [Archive discovery](link-discovery.md)
  checked 65 pulls in 31 diagnostic reruns, including the order of
  extraction callbacks, triggering symbol, referrer and provider. The
  five incremental archive images also passed for those inputs.
* [Cache admission](link-cache.md) has six Kani harnesses using extracted
  production Rust bodies. They check the fast-link gates, input verdict,
  restoration and retry conditions with explicit external service models.
  The exhaustive native rename check covers 289,000 ordered input graphs.
  [Wire tests](cache-wire.md) exercise the production serializer, mapped
  records, retained output and refusal paths. The Linux stamp proof
  covers arbitrary metadata values and saved bytes.
  [Dependency checks](link-dependencies.md)
  compare each successful warm cache with the current files and command.
  Lean proves the recorded paths plus the script suffice to reconstruct
  the supported inputs given their actual contents. Matching finite hashes
  alone cannot establish byte equality.
* [Static histories](link-history.md) exercise 107 successful pairs of
  actual incremental and fresh links, plus two rejected revisions. In
  the recorded run, reconstruction checked 25,322 source fields across all
  107 pairs. Three incremental images used a forwarding jump. The command
  replay needs no jump coordinates. A separate
  [thunk proof](../verification/LinkLayoutThunk.lean) cross-checks the
  native checker's coordinates. All pairs also run on the CPU.
* [Mixed RELR and RELA](relr-planner.md) handles a different ELF subset.
  `Planner.from_objects` computes whole-object retirement from accepted
  source revisions and checks the survivor and replacement decomposition.
  The [file transaction](../verification/RelrRustHistory.lean) executes
  retention and routing with [checked MIR bodies](relr-validate.md).
  The object strategy can legitimately issue more records than the
  minimum. Both agree on the observations.
* Existing [Rust movement proofs](static-relink-closure.md) cover
  publication, dependency lookup and field writing. They use specific
  cache and ELF contracts. There is no automated transfer of arbitrary
  Kani conclusions into Lean.
* [COMDAT selection](link-comdat.md), [binding](link-binding-mir.md)
  and [field repair](link-repair-mir.md) use Aeneas translations.
  [LinkComdat.step_eq](../verification/LinkComdat.lean) proves agreement
  with the Lean policy, including route, bytes and cache. This relies on
  effective input order, valid section indices, stable shard streams
  and distinct signature keys on this link.
* [Cache placement](link-placement.md) recovers the repair proposal
  from raw copy and replacement records. Lean matched 843 contributions
  and 75 replacement objects across the 107 successful default images.
  [Selective repair](link-closure-mir.md) checked production reverse
  lookups on 106 adjacent transitions, retaining 11,483 fields. In 57
  negative controls an omitted user would have left a stale field.
  [Production.transition](../verification/LinkProduction.lean) proves
  agreement on every live physical field, including forwarding jumps,
  for a checked pair and reverse-index answer.
* The [direct-input selective repair proof](link-demand.md) derives
  field coverage from the planner and includes SIZE32 and SIZE64. Its
  separate reader and theorem cover a fixed driver mode without section
  GC. The general history checker below keeps its original field set.
* [Physical ownership](link-ownership.md) checks separation in both file
  and virtual coordinates, including retained jump reservations in the
  pin replay. Lean predicted 60 pins in the default run. Two additional
  folding histories checked 576 logical fields through two splits and
  compared 1,064 Rust lookups with the interval model.
* [Movement filtering](link-prefilter.md) checked 106 prior cache
  snapshots. Separate Rust probes checked 12,316 [adoption budget](link-adoption.md)
  pairs and 9,838 [allocation decisions](link-allocation.md), including
  4,688 refusals. Lean also replayed 159 [unpinned allocations](link-rooms.md)
  inside the instrumented links. On [three table moves](link-rounds.md)
  the planner added the unchanged reader each time. The last reservation,
  the published symbol and the address loaded by the reader agreed.
  [Independent prediction](link-rooms.md) derives the writable area from
  the initial ELF, then the previous ELF and cache. All six nonempty
  reservations across the three moves agree with the predictions.
* [Driver dispatch](link-dispatch.md) checks normal Rust control flow.
  Lean independently reads rustc text and checks all 19 dispatch and
  21 transaction tables for missing and spurious return traces. This
  still trusts the event labels, region boundaries, correlated switch
  choices and interpretation of MIR.
* [Publication and rollback](link-transaction.md) follow the calls to
  install, commit, remove, restore and withdraw cache identities.
  Every normal error after entering the backend result split requests
  rollback and abandonment. These calls can fail. In the five native
  dependency-file failure trials both command keys were cleared on all
  three fast routes. Each trial recovered with a full link matching
  a cold incremental build byte for byte, followed by a null hit.
* [Filesystem rollback](link-rollback.md) distinguishes errors that leave
  the old file, the new file or neither at the public name. The native
  comparison covered 3,032 revisions including 13 rollback errors.
  A history theorem identifies the visible generation even after a
  failed compensating rename or removal. It distinguishes an unremoved
  candidate from a checked commit.
  [Mapped write replay](link-rollback.md#real-replacement-queues)
  reconstructs all bytes in 134 actual replacement outputs in the
  triples walk. The separate permission-denial probe demonstrates
  that an invalid write queue can expose a partial result if neither
  rename nor removal succeeds.
  [Short writes](link-partial.md) checked 197 cache updates through sync,
  reopen and retry. A failed withdrawal can clear the strict command key
  while leaving the rename key intact. Every retry in these trials matched
  a cold link and the next unchanged link hit the cache.

## Limits and reproduction

The static checker expects regular objects followed by one ordered list
of indexed archive members, ordinary default-visible names, named
nonempty allocated PROGBITS contributions, and file-backed static
little-endian x86-64 output. It accepts 8, 16, 32, 32S, ABS64, PC8, PC16,
PC32, PLT32 and PC64, with a surviving definition for each live relocation. The
command reader accepts the fixture's fixed warm flags, simple object
basenames, at most one GNU archive with a 32-bit or 64-bit index and
unambiguous member names,
optional `--gc-sections` and one optional `--defsym=setting=N` or
`-T file.ld`. The entire script must be `setting = N;` followed by a
newline, with a canonical unsigned decimal 64-bit value.

Forwarding is limited to a single retained entry for `target`. It needs a
zero-addend ABS64 pointer and accepts only such pointers, PC32 data words
with zero addend and E8 PLT32 calls with addend −4 for that name. The
E9 jump must reach the body in one hop. A separate replay pass checks
`.eh_frame` and `.eh_frame_hdr` for the fixture's fixed x86-64 CFI format.
It does not interpret general DWARF programs or machine instructions.
It does not compare padding, abandoned storage, every symbol-table byte
or every program-header field. The conclusions use the executable
reader's interpretation of ELF.

The [publication theorem](../verification/LinkDriver.lean) covers
arbitrary responses from both producer runs under an atomic publication
contract. Three conditions still limit what can be concluded about
the default Rust driver.

1. **Invocation.** The in-process records rely on faithful observation
   sites, stable inputs and accurate transport of the records. Agreement
   with the ordinary build on these runs does not prove equivalence for
   all executions. Internal cache reads and speculative work remain
   outside the observed extraction callbacks and final selection order.
2. **Placement.** The allocator proof starts with supplied free intervals,
   segment bounds and ownership. The growing table derives those inputs
   for one layout and one edited owner. The pin and fold checks require
   identifiable prior owners or representatives. They do not derive
   arbitrary free lists from every Rust planner path. The final whole set
   can be checked for sufficient coverage across arbitrary retries and
   promotions. The observer captures that set for the growing table.
   Proving every Rust path supplies such a set remains open.
3. **Storage.** The effect proofs require the stated syscall and metadata
   contracts. The synchronized short-write tests cover specific cache
   records. The mapped-store proof assumes completed copies and models
   specific cleanup outcomes. Concurrent writers, memory faults, process
   death and durability after power loss remain outside the result. A successful exit alone
   still does not imply a certified executable.

The general script evaluator, compiler, library contracts and OS remain
outside the proof. The two ELF subsets have different placement and loader rules.
Combining their evidence does not establish a general dynamic linker.

Run these commands on Linux x86-64 with the pinned Rust compiler, Kani
0.68, Lean 4.36.0, GNU binutils, libxxhash.so.0 and a temporary filesystem supporting
execution and write leases. See [the native run](link-history.md) for
the optional exhaustive triples and [the image suite](relr-files.md)
for tool prerequisites.

```sh
scripts/check-relr-proof.sh --images
```

The cache admission proofs (`verification/link_cache.py`) were deleted on
2026-12-19 with the other include-based Kani proofs; see [link-cache.md](link-cache.md).

The checks run in verification tools and test targets. No release code,
cache format or linker flags change.
