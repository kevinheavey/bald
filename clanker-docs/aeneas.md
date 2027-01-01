# Checking Rust with Aeneas

Run `scripts/check-aeneas.sh /path/to/aeneas` on x86-64 Linux.
The [CI workflow](../.github/workflows/aeneas.yml) runs the same checks
in parallel with `--cli`, `--control` and `--reference`. Each starts with
a fresh output directory. The reference suite extracts the ELF relocation
layout itself, while the full local run reuses it from the control pass.
All three use the commit pinned
in the script from the fork's [lean-fixes branch](https://github.com/kevinheavey/aeneas/tree/lean-fixes).
That branch contains the control backend. The static, RELR and SIMD
checks share this revision and its pinned Charon, nightly-2026-11-25
with rustc-dev, rust-src and llvm-tools, and Lean 4.36.0.
[The build steps](../.github/actions/aeneas/action.yml) produce both
compiler binaries and the Lean library (including its fetched Lake
packages and control-flow modules). The two proof workflows
share those outputs for the same fork revision, runner architecture and
setup scripts. Only main saves them. Each job still checks the Charon
pin and runs Lake to validate the library. When running locally, also run
`lake build Aeneas.Control.Boolean Aeneas.Control.Branches` in the fork's `backends/lean` directory.

The proofs of many crates import modules of `verification/`. The `crates` jobs take
these from a cache of the last run on main, where each has a key of its source, all that it
imports, and the Lean version ([compile-lean.py](../scripts/compile-lean.py), `BALD_LEAN_MODULES`).
Modules that can read files while Lean compiles them are never kept. Everything about
Bald's own code is checked anew, and the `relr` job compiles all of these modules
from scratch in each run on main.

CI keeps the built tools as an artifact. When the pin changes on `main`, [one job](../.github/workflows/aeneas-tools.yml)
rebuilds them for all proof jobs, in about 20 minutes. Proof jobs that start meanwhile wait for it. A job that
finds neither the artifact nor that build makes the tools itself and says so in a warning. They were a cache before. Its 2 GB were
gone 45 minutes after the build, since GitHub drops the oldest beyond 10 GB, and 23 jobs took 15 minutes longer.

The workflow runs nightly on main and for pull requests that touch its inputs.
Pushes to main do not run it, because main is pushed to often; dispatch it to
check main sooner.

The runner creates fresh Lean modules in a temporary directory. Set
`AENEAS_CARGO_TARGET_DIR` to an absolute directory dedicated to this
nightly build to reuse Cargo dependencies. Target dependencies need
MIR but no linked code. With an optimized Charon dev build and
`-Zno-codegen`, two local four-core control extractions took 94 and 79
seconds, down from 237 and 219. All 109 ULLBC files matched byte for
byte. Translating those files with three workers took 15 seconds instead
of 41. Once their imports were compiled, the 43 independent Lean checks
took 26 seconds with three workers and 63 seconds with one.

The reference suite checks independent symbol and archive proofs while
Aeneas translates the x86-64 dispatcher. Proofs that combine the two
wait for both groups. [The Lean scheduler](../scripts/aeneas-lean-parallel.py)
starts the longest chains of local imports first and prints results in
the order the caller requested.

The patch proofs run beside all of that, because they take as long and
share only the reference model. Six of their modules need 6 to 8 GB each,
including mapped imports. The scheduler's `--heavy` option runs those one at a
time; three at once ran out of memory on a 16 GB machine. With the global
record proofs also compiled together, a local four-core `--reference` run took
808 seconds and left at least 4.6 GB free.

The generated modules stay out of Git.
The [Lean pin](../lean-toolchain) is shared by the extracted proofs,
standalone proofs and image probes. Run `elan toolchain install "$(cat lean-toolchain)"`
from the checkout. The three extraction scripts check this pin against
the fork and the running compiler. The standalone suite uses the
workspace Rust toolchain via `scripts/check-relr-proof.sh --images`.
Lean imports the same checked-in contracts in both suites.

## Proving linker properties in Lean

The [RELR suite](relr-rust-encode.md) runs with
`scripts/check-relr-aeneas.sh /path/to/aeneas`. It carries ELF1, ELF2 and ELF8
from the [roadmap](proof-roadmap.md) and X01, X02, X04, X05, X10, X11, X68, X76,
X77–X80, X129–X132 and X178–X182 from the composition catalog.
[Placement and patch histories](../verification/aeneas/RelrStreamHistory.lean)
track each decision and reservation and the final loaded word. The
[RELA exchange proof](../verification/aeneas/RelrRowHistory.lean)
tracks the loaded word after a common prefix of edits.
Both Rust encoders have loader
proofs for arbitrary input lengths. The ordinary encoder proof follows
the written section through the optional target byte swap.
The [mutation cases](../scripts/relr-aeneas-mutations.tsv)
keep their IDs and Rust edits. A failed translation or an unrelated
compiler error does not count as detecting the intended fault. Native
tests continue to exercise the surrounding Rust interfaces.

### Theorems without an example

A theorem whose hypotheses contradict each other says nothing. An example shows that they don't: a theorem without hypotheses whose
proof hands them all to it, so that the kernel checks that they hold together. [unshown.py](../scripts/unshown.py) lists the audited theorems
that have none, over all catalogs and the modules of `verification/` outside of them, except for the older dynamic linker:

- An application counts only if none of the hypotheses rests on something that the proof itself assumes, as `h` in `fun h => ...`. What a
  proof takes apart (`obtain`) or has shown (`have`) is fine. A case of `by_cases` counts as assumed, so the list is rather too long.
- A theorem that another audited one uses is left out, since an example of that one covers it, unless `claim-stages.md` or `link-claim.md` names it.
- Theorems that only assume that functions return, or ranges of numbers, are left out too, unless two such hypotheses are about one value.
  Such hypotheses fail together only if the function never returns, and `check-crates-aeneas.py` refuses functions that a model stops.
- An example may assume 64 bits, and what the list `accepted` in [aeneas-chain.lean](../scripts/aeneas-chain.lean) has, with a reason for each. Now that is
  only `Different`, which says that types declared separately are different. Stream 121 replaces it after the next pin of Aeneas.
- A theorem that assumes a run of fixed values, as `f 1 = ok y`, isn't left out. It is mostly an example itself, and `f` may well fail there: a model made up for
  the example can lack an answer. Prove that `f 1` returns, in the example or in a theorem that applies it. The reason in the list is `run`.
  If a `#guard` in the module runs `f 1` instead, Lean has seen it return, though without a proof. Then the line can say `guard` in place of the stream.
- Theorems without hypotheses that prove something only if a function returns are in a list of their own. They need a proof that it returns.

Priority 1 and 2 are for modules that these two documents name, 1 with the theorem. 3 has a predicate, a quantifier or data that carries proofs, and 4 only
equations and predicates of the library. The column `example` says `apply` if theorems prove each predicate already, perhaps for different
values, `partly` if other hypotheses are left, and `missing` with the predicates that no theorem proves. It doesn't see a predicate defined by
`def` under an `∃`.

**The check.** [without-example.tsv](../verification/aeneas/without-example.tsv) lists the theorems of all catalogs that had none on 2026-12-30,
each with the stream that owes the example. `later` marks incremental links, other architectures and 25 theorems of the older claim for freestanding links ([why](lean-linker-roadmap.md#stream-135-fields-of-elf-sections)), and `driver` the modules of the authors of `Driver*`. `check-crates-aeneas.py` compares each entry that it proves with this list, and fails if

- a theorem without an example is not on it. Prove an example in a module of the entry instead of adding a line.
- a listed theorem has its example, or is gone. Take the line out in the same commit.

An example has to exercise what the theorem is about: if Bald sorts, moves, merges or drops something, it does so in the example, and the values before and after differ. `BinRooms.stepped` promised to
cover sections that a sort changes. It had an example, but nothing moved in it, so nobody saw that the assumptions fail as soon as something does.

It looks at one entry at a time. If the example needs the code of an entry that builds on the theorem's own (`uses`), write `see ENTRY` in place of the stream. The check of that entry then fails if it has no example for the theorem. It leaves out the modules without translated code.
A line `Example ENTRY: EXAMPLE for THEOREM` names the examples that it found. What a good one has is in [the rules for streams](lean-linker-roadmap.md#working-on-a-stream):
the script would also accept an empty link.

**Running translated code in an example.** Most theorems assume that a function returned something, so an example has to run it.
`forward [definitions]` in [RunForward.lean](../verification/aeneas/RunForward.lean) does that for given numbers and lists, loops, closures and
iterators included: `lay_out` and the merge of strings take seconds. It works in both overflow modes, and if it gets stuck the goal shows
where. Copy [WasmStringExample](../verification/aeneas/WasmStringExample.lean). Functions of another crate need an instance of `Calls` with
an answer for the one input that they get, and sorts an equation from `ParLaws` as in [EndShareExample](../verification/aeneas/EndShareExample.lean).
[RunMore.lean](../verification/aeneas/RunMore.lean) adds a few lemmas for it: sorts of a few items, and more arithmetic. A whole walk over a PE link's files
runs in [PeQueueWitness.lean](../verification/aeneas/PeQueueWitness.lean). The Lean linker runs by plain `simp`, as in
[PeQueueJoinExample.lean](../verification/aeneas/PeQueueJoinExample.lean), and what it reads in a file by `decide +kernel`.

`run_def t : f x` in [Evaluate.lean](../verification/aeneas/Evaluate.lean) finds the value too: it defines `t` as what `f x` returns and proves `t_run : f x = ok t`. `run_ok` proves
a goal `f x = ok v`. They take one step after the other and have the kernel check each, which suits functions that write bytes: a whole import table takes seconds. They need closed values
and stop at a function without a body, unless `using` gives equations for it, which can have variables. [MachoDylibWitness](../verification/aeneas/MachoDylibWitness.lean) has them for reads of whole records.
The kernel can't trim or split strings, as the Lean linker does with names, but the tactic `cbv` can: [ArchiveWalkExample](../verification/aeneas/ArchiveWalkExample.lean) reads a whole archive with it. Sorts of different elements work with [EvaluateSorts.lean](../verification/aeneas/EvaluateSorts.lean). If the
order of a hash map is unknown, they try every order, and the result has to be the same in all, so give such a map only a few entries.
Copy [ExportExample](../verification/aeneas/ExportExample.lean), or use `forward` if something in the call is a variable.

In a longer program, prove one step at a time and pass each to the next as an equation, and use `LoopRounds.more` for loops:
[UnwindLinkRun](../verification/aeneas/UnwindLinkRun.lean) runs all of `unwind_info`, with its map of 512 slots and its parallel loop. Unfold as little as possible: an equation about `f x` no longer
applies once `x` is unfolded.

### Examples for PE files

Theorems about a finished PE file need a real one that the kernel can read. [show_pe_file.py](../verification/show_pe_file.py) writes a module with its bytes, what Windows reads in it,
and `formed`, which proves that by [PeLinkConfirm.lean](../verification/PeLinkConfirm.lean). These modules are there:

| Module | File |
|---|---|
| [PeLinkShownDll](../verification/PeLinkShownDll.lean) | x64 DLL with five exports, among them a forward and one without a name, that loads user32 late |
| [PeLinkShownMingw](../verification/PeLinkShownMingw.lean) | x64 program with MinGW's `libkernel32.a`, which has the older kind of members, and an import record |
| [PeLinkShownI386](../verification/PeLinkShownI386.lean), [PeLinkShownArm64](../verification/PeLinkShownArm64.lean) | programs with import records |

[PeLinkImportedExample](../verification/PeLinkImportedExample.lean) and [PeLinkOlderExample](../verification/PeLinkOlderExample.lean) have the links of the first two as the claim sees them.
The kernel can't run the claim's own rules for symbols, since they use hash maps with strings. [PeLinkMirror](../verification/PeLinkMirror.lean) has the same rules without
them, proved equal.

### Runs without a meaning

A function that reaches a model of `"fail"`, or something that Aeneas's library leaves out, has no value on those runs. A theorem that assumes that the
function returns then says nothing about them, though it reads as if it did. [without-meaning.tsv](../verification/aeneas/without-meaning.tsv) lists where that
happens: the entry, the item without a meaning, the stream that looks after it, and the reason why the runs may stay open, such as a link that the claim leaves
out, or runs that the theorem's hypotheses rule out, which the runner can't see. No reason means that nobody has found one yet. The runner fails for an
item that isn't listed, and for a listed one that no theorem's function reaches any more. So give it a meaning, and add a line only with a reason.

### Modules that no job compiles

A proof that no job compiles stops holding without anyone noticing. [check-proof-modules.py](../scripts/check-proof-modules.py) finds these modules: no
catalog lists them, no script or workflow names them, and no compiled module imports them. [unchecked.txt](../verification/aeneas/unchecked.txt) lists the
ones that there are, mostly the driver's, and may only shrink. The check before a commit fails if you add or edit such a module that isn't on the list, and
`lean-proofs.yml` compares all. A document that rests on a listed module must say that nothing checks it.

Proofs that only join those of several entries need no translation of their own. Give them an entry without `roots` and `cases`, just `uses` and `modules`.
Such an entry has no mutations, as the entries that it uses have them. It can also use an entry of another catalog, as `relink/input-cache-store`, whose
proofs are then checked in this one again, so put the joining entry where the slower ones are.

### Which proofs a change can break

[`scripts/changed-proofs.py REV`](../scripts/changed-proofs.py) lists them, where REV is a commit on
which they passed. It prints two lists, with the commands for each:

1. Entries and suites that read what changed: the code of their crate, a Lean module, their
   catalog entry or script. Prove these again.
2. Entries that take a few items from a crate with new code, or only name a changed type or
   signature of another crate, perhaps through a type in between.
   `scripts/check-crates-aeneas.py --compare REV` translates these at both commits and names
   those that differ. It runs no Lean. Three entries took two minutes with nothing compiled yet.

Between them it names the modules right in `verification/` that depend on a changed one, with a command
that compiles them. No catalog lists these: a change of the Lean linker can break its example links.

It works with names and runs no compiler, and names a suite if in doubt. `check-relr-proof.sh --static` and
`--dynamic` compare what Bald writes, so it names both for nearly every change of an ELF crate. It does not
list the programs for other formats and machines, and a change of the Aeneas pin
concerns all proofs.

The control proofs and `verification/Link*Sites.lean` copy the compiled code of some functions, so
nearly any edit of these breaks `check-aeneas.sh --control` or `check-relr-proof.sh --static`.
`scripts/changed-proofs.py --copied REV` names the edited ones in a second. In December 2026 it
named every control program that the last eight updates of the digests without a new pin had to
follow. It can miss a change of a type or of a derived function. Without a built Aeneas, push the
change and tell stream 107, which brings the proofs up to date.

### Small crates from one catalog

Run `scripts/check-crates-aeneas.py /path/to/aeneas [CRATE...]` for crates
whose functions translate without a wrapper. Charon reads the shipped crate
through Cargo, once with overflow checks and debug assertions and once with
neither. ELF crates and those that several formats use are in this catalog, and
the [other formats](#crates-against-the-reference-linkers) have their own. To
add a crate, list its roots and theorems in
[crates-aeneas.toml](../scripts/crates-aeneas.toml) and at least one edit in
[crates-aeneas-mutations.tsv](../scripts/crates-aeneas-mutations.tsv). An edit
must change the named observation to the predicted value and leave the named
theorem resting on `sorryAx`, which is how Lean records a step that failed, or
on a lemma that Lean gave up on, which its axiom report lists by name.
The proofs of the edited copy that this theorem does not rest on are skipped:
Lean lists its lemmas in the clean build
([aeneas-chain.lean](../scripts/aeneas-chain.lean)) and
`debug.byAsSorry` replaces the others. An error must come from a proof that was
not skipped. Hence an edit can break other theorems without a report. Four
more things keep a catalog short:

- One Lean process checks a translation, its observations and its proofs in turn,
  and so loads Aeneas and Mathlib once, which takes about a second. The crate as
  shipped passes through the same command first. If that fails, this crate and its
  edits get a process for each file, which can double their time, and the log gives
  the first error. The usual reason is a name: the files see each other's `private`
  names, and those of modules before them in `modules` that they do not import.
  Rename one, or list the module with the name later.
- Cargo sees a workspace of the one crate that it compiles. It takes two seconds
  to read all 1,600.
- A proof module that imports no translation, directly or through another module,
  is compiled once and not again for each edit. Keep general lemmas in modules
  of their own for this reason.
- Charon translates an edited crate with the compiler command that Cargo printed
  for the shipped one. An edit in another crate than the translated one still
  goes through Cargo. Lints don't apply to the edited crate, so an edit may leave
  a variable unused.
- `scripts/check-mutants.py` compiles the edits that are new or whose file changed, without
  Charon or Lean. The full pre-commit check runs it, since CI makes the edits only
  after a push.
- `--format A --format B` checks catalogs in turn with one build of the workspace,
  which takes minutes on a CI machine.
- At most four processes run at once, but more jobs than that may wait for each
  other.
- A run stops at the first failure. With `--keep-going`, as in CI, it checks everything else
  too, prints each error once, and ends with a line `Failed:` for each, with
  the crates and edits that could not be checked because of it.

With `AENEAS_CARGO_TARGET_DIR` set, runs share what Cargo compiled. A crate under
mutation gets the version suffix `+edited`, so that no later run takes it for
the shipped one. Cargo alone would: it names workspace crates by version and by
their path in the workspace, and the shipped files are older than the output.
[The test](../scripts/test_crates_aeneas.py) builds such a case.

[Straight](../verification/aeneas/Straight.lean) rewrites straight-line code
to one bitvector expression in either overflow mode.

The following properties are checked by the suite.

- [ClassBucket](../verification/aeneas/ClassBucket.lean): the allocator's
  size classes, for any power-of-two limit from 2 KiB to 512 MiB.
- [SlotRung](../verification/aeneas/SlotRung.lean): the incremental slot is
  the smallest fitting rung, and the tighter code levels match exact arithmetic.
- [AdrField](../verification/aeneas/AdrField.lean): AArch64 ADR patching, and
  the target an execute-only thunk loads.
- [LoongPage](../verification/aeneas/LoongPage.lean): the LoongArch page
  high part, and flag merging for any number of inputs.
- [RiscvBranch](../verification/aeneas/RiscvBranch.lean): RISC-V branch reach
  for every field width, the scattered fields, and PLT stub reach for any
  table that fits in the address space.
- [EstimateSmall](../verification/aeneas/EstimateSmall.lean): the input-count
  shortcut agrees with the full small-link test under any policy.
- [ReachPc32](../verification/aeneas/ReachPc32.lean): the PC32 calculation.
- [ArmFields](../verification/aeneas/ArmFields.lean): ARM and Thumb PC-relative
  fields round trip for every value they hold and keep the other bits, including
  a negative zero from a group relocation.
  [ArmGroups](../verification/aeneas/ArmGroups.lean): group relocations split any
  magnitude into at most four disjoint bytes at even positions.
- [RiscvFlags](../verification/aeneas/RiscvFlags.lean): RISC-V flag merging
  accepts exactly the inputs with one ABI and unites their capabilities, for any
  number of inputs.
- [InputRanks](../verification/aeneas/InputRanks.lean): archive scan ranks of
  any number of inputs, and the least shift past a script's
  entries from any state.
- [SignedLeb](../verification/aeneas/SignedLeb.lean): signed LEB128 appends the
  shortest encoding that decodes to the value.
  [UlebField](../verification/aeneas/UlebField.lean): a padded unsigned field of
  any length holds the reference linkers' padded spelling of the value's low
  bits, and the result says whether any were lost.
- [ArchiveBrackets](../verification/aeneas/ArchiveBrackets.lean): one archive
  bracket from any state, in GNU and LLD order, with its group number, laziness
  and first error.
- [LazyBudget](../verification/aeneas/LazyBudget.lean): the patch budget picks
  the limit of the full driver scan, and runs that scan only when it matters.
  Even a scan that would fail changes nothing otherwise.
- [VeneerOwner](../verification/aeneas/VeneerOwner.lean): a call target has a
  known offset exactly when its source section is the only allocated one there,
  for any number of nested or overlapping sections. The
  proof starts from sorted endpoints. Sorting them in `AllocatedRanges::new` is
  not covered.
- [PoolRoutes](../verification/aeneas/PoolRoutes.lean): the worker-routing
  policy for any workload and any capacity.
- [IcfClasses](../verification/aeneas/IcfClasses.lean): every item joins the
  earliest equal item, whatever the hash, for any number of items.
- [RangeTree](../verification/aeneas/RangeTree.lean): a query of the range index
  returns the ID of every overlapping entry once, in increasing order, for any
  number of entries. The proof starts from sorted entries.
  It trusts Rust to sort integers and to compare neighbours in `Vec::dedup`.
- [RetpolineEntry](../verification/aeneas/RetpolineEntry.lean): every byte of an
  x86-64 retpoline PLT entry, and the target of each of its displacements.
- [IcfCounters](../verification/aeneas/IcfCounters.lean): the duplicate filter
  keeps a hash exactly when both of its counters are shared, so a repeated hash
  always stays, for any table size and any number of hashes.
- [IcfEarly](../verification/aeneas/IcfEarly.lean) checks the shared ICF
  filter's bit operations. Two claims for the same probes keep a repeated
  hash after repair, even with stale initial loads and intervening ORs.
  This assumes that the workers finish updating the word before lookup.
- [DriftPadding](../verification/aeneas/DriftPadding.lean): alignment padding
  keeps the bytes it needs and erases every later live byte, for any sorted
  deletions.
- [MachoBranch](../verification/aeneas/MachoBranch.lean): an ARM or Thumb branch
  keeps its link bit and condition when it is redirected, for any displacement,
  and changes instruction set only as a call.
- [SessionDrain](../verification/aeneas/SessionDrain.lean): an isolated LTO worker
  reads a whole batch of any length, and claims nothing
  after its first refusal.
- [DirectoryAlias](../verification/aeneas/DirectoryAlias.lean): a merged PE
  directory section keeps the raw bytes that the directory has for it.
- [RadixSlots](../verification/aeneas/RadixSlots.lean): the wide and the compact
  index name the last fragment which starts by each window, for any number of
  fragments.
- [PageBranch](../verification/aeneas/PageBranch.lean): each Thumb branch form
  round trips, and encoding refuses exactly the targets out of reach.
  [PageScan](../verification/aeneas/PageScan.lean): the Cortex-A8 scan steps
  over whole instructions in code of any length, in either byte order.
- [TailOrder](../verification/aeneas/TailOrder.lean): long COFF names of any
  length sort by their reversed bytes, whether by the word kept with them or by
  the rest. [TailPack](../verification/aeneas/TailPack.lean): every name of any
  number reads back at its offset, and in sorted order the table holds exactly
  the names which no earlier name ends with. It does not show that equal names
  get equal offsets. Tables of more than
  32,768 names are packed in runs; that joining the runs gives what one packing
  would is tested, not proven.
- [WeakRecord](../verification/aeneas/WeakRecord.lean): a stored weak PE
  candidate reads back unchanged. [WeakChoice](../verification/aeneas/WeakChoice.lean):
  the incremental index elects the same definition as a fresh link, for any
  number of candidates in any order, and an edit leaves the index a fresh one.
- [MemtagDescriptor](../verification/aeneas/MemtagDescriptor.lean): a tagged
  global's descriptor reads back, and is refused exactly when the format cannot
  hold it. [MemtagRun](../verification/aeneas/MemtagRun.lean): the section
  describes the sorted, distinct globals for any number of them in any order. It trusts Rust to sort the pairs
  ([PairSort](../verification/aeneas/PairSort.lean)).
- [RangeCuts](../verification/aeneas/RangeCuts.lean): the clearing passes call their
  callback once for each gap between owned ranges, in order, for any number of
  ranges and any callback.
  [RangeNested](../verification/aeneas/RangeNested.lean): the ranges they start
  from are apart and own exactly the bytes given, or one given range is reversed.
- [RangeGaps](../verification/aeneas/RangeGaps.lean): the ranges freed by an
  incremental Mach-O link, their gaps and both membership tests are exact for any
  number of ranges in any order.
- [SframeInputs](../verification/aeneas/SframeInputs.lean): the inputs of a merged
  SFrame table are the sections placed there which are not empty, in order, for
  any number of sections.
- [DebugMapSizes](../verification/aeneas/DebugMapSizes.lean): a forwarded Mach-O
  debug map keeps the size of a function exactly if it keeps the function, for
  any sequence of records.
- [Got32Forms](../verification/aeneas/Got32Forms.lean): which i386 instructions
  stop using their GOT slot, and the relocation kept for the rewritten field, for
  a section of any size.
- [GotForms](../verification/aeneas/GotForms.lean): which x86-64 instructions can
  stop loading from the GOT, for each relocation type and a section of any size. [GotRange](../verification/aeneas/GotRange.lean): when
  they reach their target directly or as an immediate.
  [GotRewrite](../verification/aeneas/GotRewrite.lean): the immediate form has the
  same operation, width and register, by a decoder of its own for REX and REX2.
  [GotScan](../verification/aeneas/GotScan.lean): a load the scan left without a slot
  needs none after its distance drifts by up to 16 MiB. The proof leaves out
  absolute targets that the scan passes without measuring, and the layout that
  bounds the drift. `GotWrite::decide` and `Immediate::rewrite`, which call the
  proved functions, are not extracted themselves.
- [LoaderTable](../verification/aeneas/LoaderTable.lean): the incremental link's
  directory of loader sites parses exactly when its rows are sound and in order,
  and a lookup finds the one row of a key, for any number of rows. [LoaderEncode](../verification/aeneas/LoaderEncode.lean) and
  [LoaderRound](../verification/aeneas/LoaderRound.lean): the writers refuse
  exactly the sites that make no directory, and every site reads back with its
  row in the output. They trust Rust to sort by key.
  [LoaderRepair](../verification/aeneas/LoaderRepair.lean): a repair needs the
  exact old relocation and names only its addend, for an image of any size.
- [SlotTake](../verification/aeneas/SlotTake.lean): a Mach-O patch gives out stub and
  GOT entries of any width in order, aligned and inside their section.
  [JumpThunk](../verification/aeneas/JumpThunk.lean): an x86-64 thunk jumps to its
  target exactly when a 32-bit displacement reaches it.
  [ClearSlot](../verification/aeneas/ClearSlot.lean): clearing a freed slot writes
  exactly its bytes that the new image did not write, however many writes there were. Which slots `clear_slot` is called for is not proved.
- [TocSetup](../verification/aeneas/TocSetup.lean): both relocations of a ppc64 TOC
  setup agree on whether it is rewritten, in either byte order and for full and
  compact relocation tables. The rewrite changes only the first instruction.
- [GotPairs](../verification/aeneas/GotPairs.lean): both relocations of an AArch64
  `adrp` pair find it and name the same register, exactly for the instructions and
  relocations that may be rewritten, anywhere in a table of any size. The `add` that
  replaces a GOT load gives the target's offset in its page.
- [RelocViews](../verification/aeneas/RelocViews.lean) proves when a relocation
  fits in one 64-bit word. It has a 22-bit offset, 16-bit symbol index, 10-bit
  type and signed 16-bit addend. Decoding recovers all four fields. Lookups,
  subranges and iteration from both ends see the same records in either form.
  `at_with_scratch` assumes an index inside the table, since it panics outside.
- [DelTable](../verification/aeneas/DelTable.lean): a table of deleted ranges is
  accepted exactly if they are in order, apart and end within 32 bits, and a padding
  boundary moves down by the deleted bytes before it.
  [DelStream](../verification/aeneas/DelStream.lean): offsets mapped one after
  another, forwards or back, get what a fresh lookup gives, for any number of ranges
  and offsets. Nothing below the
  first edit is erased. These assume rebased sites sorted without repeats, which
  `SortedRebases::new` makes and Aeneas cannot translate, and vectors within Rust's
  size limit.
- [RegularWindow](../verification/aeneas/RegularWindow.lean): regularly spaced
  relocation windows are accepted exactly if they are 4 or 8 bytes wide, apart and
  within the contribution, and each is then given back without overflow. This also
  replaced an SMT lemma.
  [DeletedGaps](../verification/aeneas/DeletedGaps.lean): in a section that the link
  deleted code from, a patch copies exactly the gaps between the windows, each moved
  down by the bytes deleted before it, and only if each deletion lies in one window.
  [CopyWindow](../verification/aeneas/CopyWindow.lean): copying a contribution
  changes exactly the bytes outside its windows, for any length and any windows in
  order. The proof assumes that
  `copy_streaming` copies: Aeneas cannot translate its AVX-512 path for large copies.
  [CompareGaps](../verification/aeneas/CompareGaps.lean): a contribution is unchanged
  exactly if the old output has the same bytes outside the windows, and the listed gaps
  are exactly those that differ. Relaxed sections, whose bytes moved, are not covered.
- [ReferenceState](../verification/aeneas/ReferenceState.lean): after any run of
  untyped references with GNU rules a global keeps its first strong reference, and
  its definition, rank and other fields are as they were. `LinkBindingRefines`
  proves the other half of the step, `select`, in the ELF suite.
- [TokenStream](../verification/aeneas/TokenStream.lean): the jobserver client gives
  back every byte that it read, in order, for any number of tokens, and after a passing failure offers the same byte again.
- [DynamicFlags](../verification/aeneas/DynamicFlags.lean): `DT_FLAGS` and
  `DT_FLAGS_1` for every architecture, any requested bits and a GOT of any size.
  [ToldFlags](../verification/aeneas/ToldFlags.lean) says what a loader learns from them: when to bind, where to look first, and each bit that the command asked for.
- [LebUnsigned](../verification/aeneas/LebUnsigned.lean) and
  [LebSigned](../verification/aeneas/LebSigned.lean): the LEB128 readers give the sum
  of the digits, or the right error, and stop after the right byte, for any bytes. [LebShort](../verification/aeneas/LebShort.lean): the short reader
  takes just the numbers of two or three bytes. Its generic wrapper is not extracted. A
  unit test checks that it leaves the position to its fallback.
- [ForwardCursor](../verification/aeneas/ForwardCursor.lean): the lookup that keeps a
  cursor always finds the first item with a key, for any items and queries in any order.
- [RaggedOrder](../verification/aeneas/RaggedOrder.lean): a set of table positions gives
  each of them once in row and column order, whether it sorts or scans, for tables and
  sets of any size.
- [RevisionStamp](../verification/aeneas/RevisionStamp.lean): a cache's ledger revision
  reads back, and the reader rejects a field with any one byte changed.
  [CommandStamp](../verification/aeneas/CommandStamp.lean): a cache is certified only for
  the command whose hash is both hashes of the link.
  [CacheStage](../verification/aeneas/CacheStage.lean): what was written to a cache reads
  back, and damage that a checksum covers is noticed. [What this
  assumes](cache-wire.md#what-a-link-gets-from-a-cache).
  [NotesRead](../verification/aeneas/NotesRead.lean) and
  [NotesWrite](../verification/aeneas/NotesWrite.lean): so do the files that a link read.
  [CacheLookup](../verification/aeneas/CacheLookup.lean): an entry about another object is refused.
  [CacheAnswer](../verification/aeneas/CacheAnswer.lean): what `lookup` gives comes from the entry for this path, and only if that entry isn't refused.
  [CacheGc](../verification/aeneas/CacheGc.lean): the GC table is read only as its bytes say.
  [PatchBack](../verification/aeneas/PatchBack.lean): what a later patch needs to know of an object reads back.
  [ImageWritten](../verification/aeneas/ImageWritten.lean): the file that a link writes is the image of the header, keys, notes and records that it was given.
- [ExactRead](../verification/aeneas/ExactRead.lean): a cache candidate is used only if
  exactly the expected bytes were read, for any number of short reads and interruptions. It takes from rustix that a read appends the bytes it counts.
- [PathSpelling](../verification/aeneas/PathSpelling.lean): a file name of any bytes
  encodes to text which decodes to the same bytes.
- [IndexList](../verification/aeneas/IndexList.lean): of any requests to stop after
  ThinLTO indexing, the last with an operand sets the list, and an empty one clears it.
- [StandaloneShape](../verification/aeneas/StandaloneShape.lean): the exact shape of an
  object with one collectable function, for any sections and names.
- [JsonName](../verification/aeneas/JsonName.lean): a name of any length in the timing
  trace reads back from its JSON string.
- [PrefixFields](../verification/aeneas/PrefixFields.lean): a ThinLTO prefix replacement
  takes exactly the native companion right after it, in an option list of any length, and
  a list of modules is needed exactly when the third field is nonempty.
- [KeptInputs](../verification/aeneas/KeptInputs.lean): removing repeated inputs keeps the
  others, and every boundary moves to the number of kept inputs before it, for any
  number of inputs and boundaries.
- [PcRebase](../verification/aeneas/PcRebase.lean): a PC-relative field of two, four or
  eight bytes keeps its target when its section moves, or is refused if the new value
  does not fit.
  [MovedFields](../verification/aeneas/MovedFields.lean): there is a plan for the
  moved fields exactly when the records pair up, every field stays inside both sections and
  no two overlap, for tables of any size. For AArch64 this
  covers tables without branches and instruction windows.
  [FieldOverlap](../verification/aeneas/FieldOverlap.lean) is the overlap test, whether or
  not the fields are in order.
- [LibrarySearch](../verification/aeneas/LibrarySearch.lean) and
  [BinaryScope](../verification/aeneas/BinaryScope.lean): a library is the first file found
  when every directory is tried in order with each of its names, for any directories, any
  name and any lookup, and each file name keeps the bytes of the operand. After a failed
  native parse only the inputs outside binary scopes count, for any run of options and
  inputs. How a rooted name joins its directory depends on `std::path`, which has no Lean
  model. Plain tests check every input that the two path harnesses allowed: they fixed the
  directories and left one byte free.
- [ArgumentGroups](../verification/aeneas/ArgumentGroups.lean): a captured command line of
  any length splits into options with the words they own, and joining the groups gives the
  same words in the same order. A delimiter that an option owns starts no literal tail. The
  number of words an option owns is a parameter of the theorem: `CliArityRefines` covers the
  driver tables, and plain tests check the output and search options of each driver.
- [FileRanges](../verification/aeneas/FileRanges.lean): the records and unwind data that an
  incremental link keeps lie inside their section and inside the file, for any sizes. The
  sums are those of unbounded numbers, so an overflow never passes as a small range.
- [RecordWrites](../verification/aeneas/RecordWrites.lean): a copy that compares first leaves
  the source bytes, for any length and chunk size. Runs of any number and length land one
  after another and keep the bytes around them, or none is written because one has no room.
  The queue keeps the pieces that still need a store, in file order. Iterators over the runs
  and the thread pool are outside the theorems. Plain tests cover `write_runs` at every start
  offset around the end of a short output, with one worker and with four.
- [OrdinalRanks](../verification/aeneas/OrdinalRanks.lean): for any number of ordinals and
  any block size, distinct ordinals below the total get distinct output slots with no gap, and
  the check refuses a repeated or too large ordinal. The marks are a serial fold of ORs. The
  atomic OR, the thread pool and the raw writes of `in_ordinal_order` are outside the theorems.
- [MergeScanBlob](../verification/aeneas/MergeScanBlob.lean): the merge-scan blob of a cache
  record, for any number of sections and tables of any length. The planner accepts exactly
  the well-formed sections whose blob fits, and each field can be read back from its place.
  The theorems assume that the bytes of each table fit in `usize`, as they do in memory.
- [DecodedRows](../verification/aeneas/DecodedRows.lean): the rows of a relink cache, for
  any number of rows and any decoder. The slots that several workers fill join to the rows
  and hashes that one worker collects. The threads themselves are outside the theorems.
- [RepeatedPaths](../verification/aeneas/RepeatedPaths.lean): a walk over the rows of a
  shard keeps the last row with each path and adjusts it once, for any rows and hash
  collisions. A list stands for the hash table, and `shard_order` is outside the theorems.
- [PublishOnce](../verification/aeneas/PublishOnce.lean): a written file is published by one
  exchange or rename, for arbitrary operations and errors. An operation that a theorem does
  not mention can panic, so the code does not run it. Aeneas ignores destructors, so a native
  test tries all outcomes with the guard that removes the temporary file.
- [ParseReads](../verification/aeneas/ParseReads.lean): if `object_file` accepts an x86-64 object
  and the reference does too, both have the same section headers, section names, symbols, symbol
  names, extended section indices and first global symbol, for any file and any options except
  LLD's. Bald replaces an alignment that is not a power of two by its lowest set bit, and large
  COMMON symbols by ordinary ones. The proof covers the checked header
  ([ParseHeader](../verification/aeneas/ParseHeader.lean)), the casts to ELF records
  ([ParseTables](../verification/aeneas/ParseTables.lean)), the walk over sections
  ([ParseSections](../verification/aeneas/ParseSections.lean)) and the symbol table
  ([ParseSymbols](../verification/aeneas/ParseSymbols.lean)). COMDAT groups, section
  classes and hashes stay arbitrary. [What this assumes](lean-linker-roadmap.md#stream-10-rust-equivalence).
- [ReaderFile](../verification/aeneas/ReaderFile.lean): `relas_for` returns the relocations that the reference reads for each
  loaded section, unless Bald [marked the file](link-reference.md#reading-objects) as an image that it converted. To go over a function with many early
  returns, state what holds of every result (`Every` in [ReaderSlots](../verification/aeneas/ReaderSlots.lean)) and let `paths` split it.
- [GroupHashes](../verification/aeneas/GroupHashes.lean): the row of each global in `hash_globals` holds the length of its name
  and the two hashes that `c_str_hash2` gives, also when threads share the work.
  [ParseIndexed](../verification/aeneas/ParseIndexed.lean): these are the names that the reference reads.
  [ObjectNames](../verification/aeneas/ObjectNames.lean) states this for `object_file`, with or without a relink cache or an archive
  scan before it. `CacheHolds` says that the rows of a cache are right for the file. [CacheJoin](../verification/aeneas/CacheJoin.lean)
  derives it from what the parser records, link after link, and from two assumptions: `CacheAnswers` about the code of the cache, and
  `OneFile` about files. `ScanHolds` says the same of the scan of an
  archive. [ArchiveRows](../verification/aeneas/ArchiveRows.lean) proves it for rows that come from a scan of the same symbols.
- [GroupShards](../verification/aeneas/GroupShards.lean): `by_shard` lists the section groups of each
  shard in the order of the file.
- [GroupRead](../verification/aeneas/GroupRead.lean): `read_group` keeps the members, the COMDAT flag and the hash of the
  signature that the reference reads. The signature can be the name of a symbol or, for an unnamed section symbol, of its section.
  [GroupCopies](../verification/aeneas/GroupCopies.lean): `places` gives each unaligned group its own part of one buffer, and
  `copies` fills it with the words of that group. [GroupList](../verification/aeneas/GroupList.lean) joins them for all groups of a
  file under 4 GiB, also if the hashes of their signatures come from a relink cache. `is_aligned` is arbitrary, so the theorems hold wherever the file lies in memory.
  [GroupFill](../verification/aeneas/GroupFill.lean): `LinkStorage::try_fill` puts what its closure returns for each index into
  the slot with that index. A new slot of the arena is an empty `Option`, and reading one that was not written fails.
  [GroupTables](../verification/aeneas/GroupTables.lean) states the result for `comdat_tables` and for `object_file`.
- [ObjectErrors](../verification/aeneas/ObjectErrors.lean): each error of `object_file` has a reason in the
  [list of malformed objects](../verification/LinkReferenceMalformed.lean).
  The parts are the header ([ParseHeadErrors](../verification/aeneas/ParseHeadErrors.lean)), the walk over the sections
  ([ParseWalkErrors](../verification/aeneas/ParseWalkErrors.lean), [ParseRefuse](../verification/aeneas/ParseRefuse.lean)),
  the symbols ([ParseSymbolErrors](../verification/aeneas/ParseSymbolErrors.lean)), objects with only GCC's intermediate code
  ([ParseLto](../verification/aeneas/ParseLto.lean), [ParseSlim](../verification/aeneas/ParseSlim.lean)) and the groups
  ([GroupErrors](../verification/aeneas/GroupErrors.lean)), the classes of the sections
  ([ClassRefuses](../verification/aeneas/ClassRefuses.lean)), the contents of compressed sections
  ([ContentsHeader](../verification/aeneas/ContentsHeader.lean), [ContentsRefuse](../verification/aeneas/ContentsRefuse.lean)) and the relocations
  ([ReaderErrors](../verification/aeneas/ReaderErrors.lean), [ReaderRefuses](../verification/aeneas/ReaderRefuses.lean)). These proofs start from a run that returned an error, so they need
  no bound on the length of a loop.
- [ReturnsObject](../verification/aeneas/ReturnsObject.lean): `object_file` does not panic and its loops end, for a file that the
  reference reads. [ParseReturns](../verification/aeneas/ParseReturns.lean) has the tactics: `through` goes over code whose calls
  all return, `called` closes a call with the lemmas marked `returns`, and `looped` needs a number that each step lowers.
  Write a lemma with a side condition as `refine lemma ?_; simp`. With `exact lemma (by simp)`, `simp` also runs for each call
  that the lemma does not fit, which took 40 of 56 seconds. [ReturnsOutside](../verification/aeneas/ReturnsOutside.lean) lists what
  is assumed. [ReturnsReader](../verification/aeneas/ReturnsReader.lean) shows that a call returns and what it returns at the
  same time (`Yields`), for counters that must not overflow. [ObjectParses](../verification/aeneas/ObjectParses.lean) concludes that `object_file` accepts every object that is not malformed.
- [CrelRows](../verification/aeneas/CrelRows.lean): if the parser decodes a CREL table, the reference decodes it to the same rows,
  for any table, and the largest symbol is the one that Bald returns. The model of `MaybeUninit` fails on a slot that was not
  written. [CrelCompact](../verification/aeneas/CrelCompact.lean): the same for twelve-byte rows, which expand to the
  reference's rows. [CrelReturns](../verification/aeneas/CrelReturns.lean): the decoder returns for any bytes, and refuses only a
  table that the reference refuses. [CrelWords](../verification/aeneas/CrelWords.lean) says the same about addends that lie in the
  contents of the section.
- [ArchiveMembers](../verification/aeneas/ArchiveMembers.lean): the members that Bald finds in a
  regular archive are the Lean linker's, with the same places and contents, for every format.
  [ArchiveOrigin](../verification/aeneas/ArchiveOrigin.lean): the same for thin archives.
  [What it leaves out](macho-link-claim.md#reading-archives).
- [ProviderLists](../verification/aeneas/ProviderLists.lean): the archive index lists every
  member that defines a symbol, in archive order, for any members and symbols. The index with
  one provider per symbol accepts exactly distinct IDs inside its domain.
  [ProviderChoice](../verification/aeneas/ProviderChoice.lean): the provider chosen is the
  first member that defines the symbol and is not selected, whatever was selected or released
  before. A list of rows stands for
  `RaggedTable`, and the heap in `IdProviderQueue` is outside the theorems.
- [ScanForms](../verification/aeneas/ScanForms.lean), [ScanLocal](../verification/aeneas/ScanLocal.lean),
  [ScanLoads](../verification/aeneas/ScanLoads.lean) and [ScanEvex](../verification/aeneas/ScanEvex.lean): the
  x86-64 relocation scan recognizes exactly the thread-local accesses that the reference rewrites to
  local-exec. The writer decides with the same functions.
  [ScanClasses](../verification/aeneas/ScanClasses.lean) gives the class of each relocation type in every kind of output (`every_table`). [ScanTypes](../verification/aeneas/ScanTypes.lean) joins these: in a static
  link at fixed addresses, one relocation that the reference accepts is accepted, needs no GOT slot, and a call
  to `__tls_get_addr` also takes the relocation of the call (`no_slot`).
  [ScanLoop](../verification/aeneas/ScanLoop.lean) runs the shipped loop over a whole loaded section with that
  result (`section_slots`), and [ScanFile](../verification/aeneas/ScanFile.lean) the scan of a whole file (`file_slots`).
  A row that belongs to the access before it, such as a call through the GOT, need not be acceptable alone (`Heard`).
  [ScanHeard](../verification/aeneas/ScanHeard.lean) derives this from the reference: what it takes after its TLS stage, Bald's loop takes as it is
  (`heard_of_handled`). So the scan of a file of such a link ends without an error (`file_scanned`), if the object that it scans holds the file (`Held`).
  [ScanHeardWitness](../verification/aeneas/ScanHeardWitness.lean) shows a file that meets all its conditions together (`example_scans`).
  Both are about the x86-64 `RelocScan` itself. The loops are fast because one relocation and one section have
  `#[inline(always)]` functions of their own, and all that lists further errors is in functions apart.
  [What it assumes](lean-linker-roadmap.md#stream-10-rust-equivalence).
- [ImportAdds](../verification/aeneas/ImportAdds.lean) and [ImportNeeds](../verification/aeneas/ImportNeeds.lean): what the x86-64 scan of an
  executable notes about a relocation whose symbol a shared library defines (`library_need`, and `library_full` for the types with a GOT
  slot): a PLT entry for a call, a GOT slot, a word that the loader fills, or an address fixed in the executable. The filter for repeats never hides an
  import that is not listed.
  [ImportPlan](../verification/aeneas/ImportPlan.lean): the reference plans the same (`same_plan`).
  [ImportShared](../verification/aeneas/ImportShared.lean): the same for a shared library with a symbol that another module can define
  (`exported_need`, `exported_full`). A PC-relative field to it is refused, but GNU mode leaves a 32-bit one in writable data to the
  loader (`exported_distance`). The reference plans the same words and calls (`same_shared`) and refuses every such distance (`no_distance`).
  [ImportWeak](../verification/aeneas/ImportWeak.lean): a call goes through a PLT entry wherever the function is defined (`plt_need`), and the address of a weak name without a
  definition is zero (`zero_need`) or left to the loader (`word_waits`).
  Not covered: `-z nocopyreloc` in `same_plan`, `-Bsymbolic` with IFUNCs, sizes, thread-local types in `same_plan`,
  and what the layout makes of the notes.
- [SlotNeeds](../verification/aeneas/SlotNeeds.lean): which GOT slot the x86-64 scan asks for if the loader binds the symbol: one for each reference
  through the GOT (`address_slot`), and for thread-local accesses the slot that the reference gives the type (`thread_slot`, `same_slot`).
  [SlotCalls](../verification/aeneas/SlotCalls.lean): a whole relocation with such a type notes the use of the symbol, then the slot (`site_full`,
  `full_slot`, `site_address`), and a general-dynamic call that an executable rewrites asks for the offset from the thread pointer (`call_slot`).
  [ImportSlots](../verification/aeneas/ImportSlots.lean) joins this to the use of the symbol in `ImportNeeds` and `ImportShared`: one relocation adds
  exactly that use and that slot to the demands (`slot_site`, `slot_pair`).
  Not covered: descriptors that an executable rewrites, and accesses that become initial-exec because another file makes one.
- [LoopNotes](../verification/aeneas/LoopNotes.lean): the loop over a loaded section adds what its relocations ask for, in their order, and nothing else
  (`section_notes`). [SectionNotes](../verification/aeneas/SectionNotes.lean) uses it for an executable that links shared libraries, position-independent or not
  (`program_section`), and for a shared library (`library_section`). For an executable, `Asked` in [ProgramNotes](../verification/aeneas/ProgramNotes.lean) lists the uses of symbols and the GOT slots of each relocation, for symbols of the image and of a library. The slots have the kinds that the reference
  gives the types (`slot_kinds`). The theorems also list the fields that the loader may have to write: every 64-bit
  word, and in GNU mode the 32-bit distances of a shared library's writable data.
  [LibraryNotes](../verification/aeneas/LibraryNotes.lean) does the same for a shared library (`Exports`), with the slots for thread-local variables of its own
  ([OwnSlots](../verification/aeneas/OwnSlots.lean)). [OwnLoads](../verification/aeneas/OwnLoads.lean) says when an image needs a slot for an address of its own (`own_load`), given what
  `classify_gotpcrel_for` says about the instruction, which `classify_exact` describes in a translation of its own.
  [FileNotes](../verification/aeneas/FileNotes.lean) puts the sections of a file together (`file_notes`).
  [IfuncNotes](../verification/aeneas/IfuncNotes.lean): what a relocation adds if its symbol is an IFUNC of the image
  (`ifunc_noted`). The scan lists the IFUNC, except for a word that the loader fills by calling the resolver. A relocation that takes the
  address of the function also asks for a PLT entry that stands for it (`stub_exact`). The section and file theorems include both lists.
  [ScanServes](../verification/aeneas/ScanServes.lean): what these theorems list is enough. If the tables of the link hold it, every relocation of an
  executable or a shared library reaches its target as [SlotStage](../verification/SlotStage.lean) asks (`program_served`, `call_served`,
  `library_served`). They assume that the reference and Bald agree about the symbol (`Agree`), and that the later stages change each instruction for which
  the scan notes no slot. [GotChange](../verification/aeneas/GotChange.lean) proves that these are instructions that a linker may change (`changes`).
  [ScanBound](../verification/aeneas/ScanBound.lean): the same for an IFUNC that a shared library exports (`resolves_ready`, `resolves_served`), with and without `-Bsymbolic`.
  Not covered: which calls to hidden functions such an executable notes in GNU mode (`call_noted` says that they change nothing else); the general-dynamic access that Bald
  rewrites for a library's variable (`slot_kinds` leaves it out); and distances to an IFUNC that another module can define.
  [ScanSizes](../verification/aeneas/ScanSizes.lean): a field with the size of a symbol (`size_ready`). The loader writes it if it binds the symbol, except in the
  cases that `sizeUses` lists. `size_served` in `ScanServes` says that this is enough, except for the size of a copied variable in LLD mode.
  [ScanSlots](../verification/aeneas/ScanSlots.lean) and [ScanEnough](../verification/aeneas/ScanEnough.lean) go from there to
  [the whole link](claim-stages.md#slots) (`link_enough`), with a library and a program that meet all assumptions
  ([EnoughExample](../verification/aeneas/EnoughExample.lean)). `Holds` asked for a PLT entry that stands for an IFUNC even if code only calls it. The new theorem asks for it only
  if some relocation needs the address.
  [EhNotes](../verification/aeneas/EhNotes.lean): what the scan of `.eh_frame` adds (`frame_notes`), which `file_notes` assumes of it. `Framed` lists what
  each relocation asks for: a slot for a load from the GOT, a fixed address for a library's symbol, and a word for the loader if GNU mode leaves an address in a
  position-independent image as it is. The scan looks at sixteen relocations at a time and skips only those that ask for nothing
  ([EhBatch](../verification/aeneas/EhBatch.lean)), or whose records the writer drops (`Gone`). [EhFacts](../verification/aeneas/EhFacts.lean): GNU mode turns an address
  into a distance if its symbol has a definition in a section and `bald_eh_frame_rewrite::fields` returns its field (`contains_exact`). Assumed (`Facts`): what
  `dead_fde_ranges` and `all_dropped` return, whose parts [FrameDeadUses](../verification/aeneas/FrameDeadUses.lean) proves. Not covered: relocations that the scan
  refuses, and absolute symbols.
- The tables of the slots, from the notes of all files. [FirstUses](../verification/aeneas/FirstUses.lean) has the members of a list in the order of
  their first use, and [SlotPlaces](../verification/aeneas/SlotPlaces.lean) puts slots in a row without gaps.
  - [ScanEnd](../verification/aeneas/ScanEnd.lean): the result of a file has every note, at its first use, also if a large file was scanned in parts.
    [ScanLists](../verification/aeneas/ScanLists.lean) proves this for `deduped`, whose two ways to drop repeats are in
    [ScanRepeats](../verification/aeneas/ScanRepeats.lean) and [DenseRepeats](../verification/aeneas/DenseRepeats.lean).
  - [GotMerge](../verification/aeneas/GotMerge.lean): `got::merge` leaves the table of the GOT with the old demands and those of the file, whichever of
    its three ways it takes. It leaves out only IFUNCs that have a slot of their own. [GotRows](../verification/aeneas/GotRows.lean) says what the table
    holds: one slot for each key, in the order of first use, and `get` finds it.
    [GotLink](../verification/aeneas/GotLink.lean) says the same for a whole link: `merge_files` enters what every file asks for (`link_merged`), and `get` finds
    each entry (`Holds.has`). Not covered: `merge_all_global_addresses`, by which threads share the work in very large links.
  - What drops words with a 64-bit address before their records are counted. Each step leaves the others in their order (`Leaves`), and leaves out exactly the words that name:
    a local symbol of a section that the output doesn't have ([LocalTargets](../verification/aeneas/LocalTargets.lean), `local_targets`), also where it skips the look at each word;
    a symbol in a section with SHF_EXCLUDE that the output doesn't have ([DroppedTargets](../verification/aeneas/DroppedTargets.lean), `excluded`);
    or, on x86-64, a thread-local variable of the link itself, whose offset the linker writes ([ThreadTargets](../verification/aeneas/ThreadTargets.lean), `thread_targets`).
    A file that skips the last step has no such word: `tls_globals` marks every such name, however the threads share the work, and `keeps_all` reads the marks
    ([ThreadMarks](../verification/aeneas/ThreadMarks.lean), `skipped`). [SilentSites](../verification/aeneas/SilentSites.lean): `filter_sites` leaves out only words of sections
    without contents, or whose relocations a script leaves out (`silent_sites`).
  - [IfuncPlaces](../verification/aeneas/IfuncPlaces.lean): `add_targets` gives each IFUNC that the files use a slot, and in GNU mode two global names have
    the same slot if their resolvers have one place. [IfuncOrigins](../verification/aeneas/IfuncOrigins.lean) says
    what a place is: the file, section and value of the input symbol that the name stands for through aliases of the linker. So all names of one IFUNC
    have one stub in GNU mode, and it is the address of all of them or of none (`one_function`).
    `Origins` follows the aliases of a linker script once and for all names. With it, the names get their slots the same way (`shared_once`), if each origin
    that it lists is the one that `lld::origin` finds. That `Origins::new` lists the right ones is not proved.
  - [IfuncSlots](../verification/aeneas/IfuncSlots.lean): after `mark_stubs` and `share_stubs`, all names with one slot have the stub as their address, or none
    has. The names that code calls or whose address it computes have it (`one_address`). This is for GNU mode in programs at a fixed address.
    [IfuncShares](../verification/aeneas/IfuncShares.lean) says the same for all files of a link: `gather` makes one table from what they note (`link_gathers`), and
    `share_marked` gives all names with one stub the same address (`link_shares`).
  - LLD mode joins slots in steps of its own. [SlotUnion](../verification/aeneas/SlotUnion.lean): after `unify_origins`, two names have one slot exactly if the first names of
    their old slots have one origin (`united`). [LldStubs](../verification/aeneas/LldStubs.lean) says what this means for its two callers: `unify` joins the names that stand for
    one input symbol (`unified`), and `share_places` joins the names of one resolver if `places` has it, that is, if the stub of one of them is its address (`shared_lld`,
    `one_slot_lld`). That `slot_at` finds each entry of the sorted `places` isn't proved.
    `Joined.first` bounds the rank of each representative by that of every key mapped to it. For a ranked input with one slot per
    name, `ranked` characterizes sharing by equal input symbols or the same name. Different names with no origin stay separate.
  - [IfuncWords](../verification/aeneas/IfuncWords.lean) proves the exact set added by `exported::mark_words` on return. This is
    every allocated name at an exported file, real section and offset. It includes non-key aliases and preserves earlier marks and
    the entire allocation. Map keys are visited in entry order. As in `shared_once`, the origin cache must agree with the lookup.
    [IfuncAssign](../verification/aeneas/IfuncAssign.lean) proves the overwrite and fresh-only paths of `canonicalize`'s assignment
    with a bounded flags index. [Stream 123](lean-linker-roadmap.md#stream-123-slots) describes the remaining caller boundary.
  - [PayloadSections](../verification/aeneas/PayloadSections.lean): `get_payload_sec` finds or adds an output section with the name and changes no size or alignment.
    This is for links without an INSERT script. `Table` says that one section got the size and alignment of a table and all others stay.
    A new section has the type and the flags (write, load, execute and thread-local) that the caller asks for. An old one gets only flags that Bald asks for.
    [GotSizes](../verification/aeneas/GotSizes.lean) proves it for `.got` and, on x86-64, for the stubs, words and relocations of the IFUNCs.
    `count_tls_relocations` counts one record for each thread-local word that the loader fills.
    [PltSizes](../verification/aeneas/PltSizes.lean): the same on x86-64 for `.rela.plt`, `.plt`, `.plt.sec` and `.got.plt`, with IBT and with retpolines.
  - [ImportLists](../verification/aeneas/ImportLists.lean): `sparse_imports` sets the bit of a use if and only if some file notes it.
  - [RankedOrder](../verification/aeneas/RankedOrder.lean): LLD's order of the dynamic symbols has every symbol once, if no two have the same rank (`kept`).
    The base version of a name (`name@`) goes where a loader finds it first (`bases`).
  - [ImportKinds](../verification/aeneas/ImportKinds.lean): on x86-64, the slot that `outcome` gives an import serves all of its uses (`answered`): a copy
    or a PLT entry that is the address for code that uses the address, a PLT entry for a call, and a word in the GOT for a load.
    Names that nothing defines and protected definitions of the library itself are separate cases.
    [ImportEntries](../verification/aeneas/ImportEntries.lean): `assemble` enters each import in the tables that its slot needs, in order.
    [ImportAnswers](../verification/aeneas/ImportAnswers.lean) joins the two for `classify`, which finds the slots in parallel (`tables`).
  - [GlobalFlags](../verification/aeneas/GlobalFlags.lean): what the flags of a global say, from its definition: whether the loader chooses it, whether its
    address moves with the image, and whether it is an IFUNC of this image.
    [LoaderWords](../verification/aeneas/LoaderWords.lean): a 64-bit address gets a record of the loader exactly if the loader chooses the definition or the
    address moves (`filled`). The three functions behind it are what the count of the records and their writer both call.
    [WordKinds](../verification/aeneas/WordKinds.lean): the same three functions for every architecture and every type of relocation.
  - [CopyRooms](../verification/aeneas/CopyRooms.lean): copies of library variables share a room exactly if they are at one address in one library. A room is
    large enough for all names of its address, and the loader copies one object into it, which fills it (`one_record`). What a name stands for in its library
    (`copied_object`) is an assumption. [CopyPlaces](../verification/aeneas/CopyPlaces.lean): each room lies in its section, behind what the section had, and
    rooms do not overlap (`rooms`).
  - [LayoutSeats](../verification/aeneas/LayoutSeats.lean): the sections of `GotSizes`, `PltSizes` and `CopyPlaces` are what the claim about the layout asks for these tables.
    [DynTables](../verification/aeneas/DynTables.lean): `configure_symbol_tables`, `configure_version_sections` and `configure_dynamic_relocations` give their tables such sections on x86-64,
    with the size that the number of symbols, versions and relocations needs. It leaves out Android's packed relocations.
    `configure_interpreter` and `configure_dynamic_table` do the same for `.interp` and `.dynamic`.
    [DynTablesWitness](../verification/aeneas/DynTablesWitness.lean) has a small program for which all of these functions return, one after the other, and gives the tables that they make.
    [DynDriver](../verification/aeneas/DynDriver.lean)`.named` and [DynSteps](../verification/aeneas/DynSteps.lean)`.tables`: `configure_dynamic_sections` adds these tables and leaves every section alone that has
    another name, whichever tables the link needs.
  - [HostedAside](../verification/aeneas/HostedAside.lean): `set_aside` empties the sections where the linker puts its own bytes before those of the inputs, such as `.bss` with copies, and notes what the inputs take.

  [AllPaths](../verification/aeneas/AllPaths.lean) has `Every` and the tactic `every_path` for functions with many ends, without a translation.
  [MapLooks](../verification/aeneas/MapLooks.lean) says what a hash map holds after an insertion or a removal.
- [ScanReach](../verification/aeneas/ScanReach.lean): of two inputs, the one with the smaller
  `ScanOrder::key` is the one that GNU ld's archive scan reaches first from the file with the
  reference: the rest of its archive and group, then the start of the group, then later
  inputs. Archives that it has passed for good come last. The ranks are inputs of the theorem.
  [ProviderPick](../verification/aeneas/ProviderPick.lean): `LazyTable::pick` returns the
  provider that this scan reaches first, for any number of archives, and `pick_strong` the first
  with a strong definition, if any. The rows of the table are inputs of the theorem, and names
  with a default version (`foo@@V`) are left out.
  [SeedNeeds](../verification/aeneas/SeedNeeds.lean): `keeps_seed` keeps a reference of a named
  file exactly when the reference linker finds no loaded definition that serves it. This
  assumes that the byte of the name records its strongest loaded definition and that no shared
  library defines it.
  [LateSettled](../verification/aeneas/LateSettled.lean): under the same assumptions the drain
  drops a queued reference (`QueueEntry::settled`) if it is blocked, or if it comes after its
  provider's archive or from a script and a loaded definition serves it.
  [MemberReference](../verification/aeneas/MemberReference.lean): for an undefined name of a
  loaded member, `QueueEntry::from_member` queues a reference to the provider that the scan
  reaches first from there, or nothing if that one is loaded.
  [DrainChoice](../verification/aeneas/DrainChoice.lean): with one provider for a name, the
  drain drops an ordinary reference (`QueueEntry::wanted`) exactly if a loaded file serves
  it, and `EntryRef::unmet` holds for a loaded member's name exactly if none does. Atomic writes
  do not show in the translation, so these theorems take what the table holds as given.
  [TableWrites](../verification/aeneas/TableWrites.lean): after a member's definitions have been
  written, the byte of a name again records the strongest loaded one, if each write stores what
  `Definition::promotion` returns.
  [DrainRun](../verification/aeneas/DrainRun.lean): a drain that makes these decisions and
  reports no contested name loads the members that the reference loads as it goes through the
  archives and groups, in any queue order. Its steps are written by hand, and it takes the contents of
  the table and of the live flags as given. [LoadedMembers](../verification/aeneas/LoadedMembers.lean) proves
  that `drain_with_threshold` takes these steps, if no COMMON symbol waits for a
  definition. It includes `speculate`, which takes a segment of the queue at once ([SpeculateRun](../verification/aeneas/SpeculateRun.lean),
  [SegmentServe](../verification/aeneas/SegmentServe.lean)). DrainRun leaves out tentative definitions, and archives
  with a name in two members.
  [ScanTurn](../verification/aeneas/ScanTurn.lean) is about the replay in GNU ld's scan order: its queue
  (`bald-resolve-extract-waiting`) gives the next turn to the reference whose member the scan looks at first, and
  [ScanVisits](../verification/aeneas/ScanVisits.lean) proves that `next_sweep` finds the time of that look.
  [SeedRun](../verification/aeneas/SeedRun.lean) starts it from the references of the named
  files that `keeps_seed` keeps.
  [LoadRanks](../verification/aeneas/LoadRanks.lean): `bald_resolve_load_order::ranks` gives
  each loaded file of a GNU link a number of its own, and the smaller one to the file that GNU
  ld's scan loads first. The visits and the order of extraction are inputs of the theorem.
- [NameLookup](../verification/aeneas/NameLookup.lean): `c_str_hash2` returns the bytes before
  the first NUL, with the key that `name_key` gives those bytes, for any table and offset. A search by bytes stands for the SIMD scan `nul_len`. [NameTotal](../verification/aeneas/NameTotal.lean): a
  name of any length has a key, so neither the hash nor the extra rounds for names over 8 KiB read outside the name or its keys.
- [KeptText](../verification/aeneas/KeptText.lean) and
  [KeptHint](../verification/aeneas/KeptHint.lean): a name that is `.text` or `.ltext`, alone or
  with a dot and any bytes, goes to that output, or with `-z keep-text-section-prefix` to the one
  that keeps `hot`, `unknown`, `unlikely`, `startup`, `exit` or `split`. A hint made while parsing
  is absent or gives the same output and the section's allocation and TLS bits.
- [MovFallback](../verification/aeneas/MovFallback.lean): an x86-64 `mov` through the GOT that
  may be out of reach becomes exactly a `lea` or is given back unchanged, and skipping
  that slow path changes nothing. It covers the forms without an assembler's promise.
- [ApplySection](../verification/aeneas/ApplySection.lean): the loop over the relocations of an
  x86-64 section writes what the reference's `Image.body` writes for the same fields. This holds for
  any number of relocations and for symbols that are ordinary, merged, or weak and undefined, in both shapes of
  the loop. [ApplyImage](../verification/aeneas/ApplyImage.lean) derives the conditions from the
  linker's tables for a static executable. The parts can be used alone:
  - [ApplyRule](../verification/aeneas/ApplyRule.lean): one field of every relocation type in
    the reference's `X86.rule`, from the values that the applier looks up.
  - [ApplyTls](../verification/aeneas/ApplyTls.lean), `ApplyTlsWritten`, `ApplyTlsModule`,
    `ApplyTlsSlot` and [ApplyGot](../verification/aeneas/ApplyGot.lean): the instructions
    that a thread-local or GOT access becomes are those of the reference's `Lower`.
  - [ApplyMerged](../verification/aeneas/ApplyMerged.lean): what the loop does with a merged
    symbol, an erased relocation, a flipped branch and a call that its predecessor covers.
  - [ApplyAbsent](../verification/aeneas/ApplyAbsent.lean): that it passes over `R_X86_64_NONE`, and that a weak symbol
    that no input defines counts as zero.
  - [ApplyRun](../verification/aeneas/ApplyRun.lean): the loop, given what each turn stores.
  - [ApplyRefuse](../verification/aeneas/ApplyRefuse.lean) and [ApplyDecide](../verification/aeneas/ApplyDecide.lean): for the types of a
    static executable, the loop returns an error exactly when some value does not fit its field.
  - [ApplyDeferred](../verification/aeneas/ApplyDeferred.lean): the loop over a loaded section returns an error at a use of
    `__tls_get_addr` that TLS relaxation did not remove, if no input defines the name.
  - [ApplyClaims](../verification/aeneas/ApplyClaims.lean): [stage 87](link-reference.md#relocated-contents) of a static link. `claim` has no example yet.

  The tables are arbitrary foreign functions, so theorems about slots assume what a lookup returns.
  The reference has no form for the x32 rewrites and none for the instructions of codes 47, 48 and 51.
  Not translated: the split into Rayon parts (`parts.rs`), `relas_scratch`, `MergeState`, which hands
  a merged symbol to `MergeLookup`'s cache, what replaces a discarded symbol, and the loop for other architectures.
- [MergeLookup](../verification/aeneas/MergeLookup.lean): the address of a symbol in a merged section. The
  last symbol, the last section and the 32 offsets that the lookup remembers never change its answer.
  [MergePlaces](../verification/aeneas/MergePlaces.lean): an offset in a fragment goes to the same offset in its copy, for a
  table of any length. A wrong bucket index can only make the lookup fail.
  `MergeStarts` proves that the compact table has the right rows. The two are separate translations, so no theorem joins them.
- [CodeFill](../verification/aeneas/CodeFill.lean): the padding between executable sections on x86-64 is a run of
  whole no-ops, for a gap of any length.
- [ContentRanges](../verification/aeneas/ContentRanges.lean): the copy jobs that `bald-output-content` accepts do not
  overlap, and each lies in its output section. Not proved: the check of a job's length against its source.
- [ContentPlaced](../verification/aeneas/ContentPlaced.lean): the job that a link without a plan makes for an input section
  covers the bytes that the section's place says.
- [Got32Write](../verification/aeneas/Got32Write.lean): the bytes of every rewritten i386 GOT32X
  instruction, at any offset of any section. A direct branch reaches its target wherever the
  image is loaded, and an instruction that keeps its slot addresses the slot.
- [ArmPieces](../verification/aeneas/ArmPieces.lean): the ranges of code in a BE8 image are cut
  out, turned around and put back, for any number of ranges. No other byte
  changes. A model stands for the `Vec` of borrowed pieces, and what each worker does to its
  piece is a hypothesis.
- [PackedWord](../verification/aeneas/PackedWord.lean): the scan of eight bytes of packed Android
  relocations finds what a reader of single bytes does, for every word.
  [PackedRows](../verification/aeneas/PackedRows.lean): the encoder writes the shortest signed
  LEB128 differences, from which a loader rebuilds every record, for any number of records in
  either class.
- [ExidxRows](../verification/aeneas/ExidxRows.lean): which entries become rows of ARM's exception
  index, for any number of entries and reserved slots. Every slot gets a row,
  rows stay in order, merging keeps what each address unwinds to, and the end marker stays last.
  [ExidxBytes](../verification/aeneas/ExidxBytes.lean): where the slots are, and that each row's two
  words decode to the row in its slot, in either byte order, with no other byte changed. An error
  names the first row that is out of reach. That the caller cuts the table out of the image
  and passes the ranges of the section is not proved.
- [WriteOperation](../verification/aeneas/WriteOperation.lean) and [PatchedFile](../verification/aeneas/PatchedFile.lean): the
  operations of a patch leave [the file of a full link](link-cache.md#what-a-patch-in-place-leaves).
- [PreviewBytes](../verification/aeneas/PreviewBytes.lean) and
  [PreviewRead](../verification/aeneas/PreviewRead.lean): a read of an image before its patch is
  written gives the bytes that the patch will leave, for any list of checked operations and any
  range. The index can only skip
  operations that change no byte of the range. What `Index::overlapping` finds is a hypothesis,
  which `RangeTree` proves. Slack that instructions fill is left out.
- [CieRead](../verification/aeneas/CieRead.lean): the reader of common information entries finds
  the FDE, LSDA and personality encodings that a short reader of byte lists does, or the same
  error at the same offset, for any record. The
  scanner's short cut for `zR` records changes nothing, and the scanner agrees with the reader
  that patches use. [CieReader](../verification/aeneas/CieReader.lean) has the reader's steps, on
  top of the [LEB128 proofs](../verification/aeneas/LebSigned.lean).
- [CfiWalk](../verification/aeneas/CfiWalk.lean) and
  [CieConvert](../verification/aeneas/CieConvert.lean): the rewriter that makes the pointers of
  `.eh_frame` relative finds every address in a call frame program of any length, or what is
  wrong with it. It changes only the FDE encoding, the length and the padding of any valid
  common information entry.
  Entries that do not say how their FDEs are encoded need bytes inserted, which is not proved.
  Neither is the rewriting of an FDE.
- [ErrataScan](../verification/aeneas/ErrataScan.lean): the scans for the Cortex-A53 errata call
  their closure for exactly the sequences that a look at every offset finds, in order, for any
  code range and closure. They skip most of each page and search
  for one byte. [ErrataStub](../verification/aeneas/ErrataStub.lean): a stub holds the moved
  instruction, and its two branches reach the stub and the instruction after the site. An ADR
  that replaces an ADRP computes the same page, and one is used exactly when it reaches. The
  theorems take the decoders of instructions as they are, `ImageMut` as a slice and `memchr_iter`
  as the positions of a byte.
- [ComdatWalk](../verification/aeneas/ComdatWalk.lean): which COMDAT groups lose in one
  shard, and which sections of a file they take with them. For all shards together
  [ComdatOwners](../verification/aeneas/ComdatOwners.lean) proves that these are the sections
  that the reference linker discards ([details](link-comdat.md)).
- [SymbolStep](../verification/aeneas/SymbolStep.lean) and
  [ShardWalk](../verification/aeneas/ShardWalk.lean): the loop over all symbols of a resolution
  shard, in GNU and LLD mode, including lost and excluded sections, tentative definitions and
  archive members that were loaded out of order.
  [ShardWinner](../verification/aeneas/ShardWinner.lean): every global then has the definition that
  the reference linker picks ([what is assumed](link-resolve.md#connection-to-bald-and-limits)), and the name of its
  symbols (`walk_named`).
  [SymbolWanted](../verification/aeneas/SymbolWanted.lean): it also has a strong reference if a file of the shard needs the name, that is,
  has a symbol for it that is undefined and not weak (`symbol_needs`, and the last part of `walk_exact`).
- [BindGroups](../verification/aeneas/BindGroups.lean): Bald's masks mark the sections that the reference drops with COMDAT
  groups that lost (`masks_exact`), for groups that are parsed as stage 79 proves (`same_groups`).
  [LinkReferenceGroupRows](../verification/LinkReferenceGroupRows.lean) says which groups the reference reads (`group_rows`).
  [BindEdits](../verification/aeneas/BindEdits.lean): its edits keep these groups, except for the numbers of relocation tables.
  [BindDiscards](../verification/aeneas/BindDiscards.lean) joins this for all objects of a link (`discards_exact`), with the
  [order of loading](link-comdat.md#from-rust-to-lean). [BindLost](../verification/aeneas/BindLost.lean) states it as
  `Bound.groups` needs it, for every section that is a part of the reference (`groups_exact`).
  [Followers](../verification/aeneas/Followers.lean): `drop_followers` then drops exactly the sections that follow a lost one
  (`SHF_LINK_ORDER`), in any order and through other followers (`followers_exact`), if the sizes of the sections of a file add up
  to less than 2^64. All of them are lost for the reference too (`groups_dropped` in BindLost).
- The same for every kind of output, against the Lean linker's own choice of definitions ([SystemLinkResolve](../verification/SystemLinkResolve.lean)), in GNU and LLD mode:
  - [SystemWinner](../verification/aeneas/SystemWinner.lean): the walk over the symbols of a name ends with the definition that the Lean linker picks, with its file, kind, size and alignment (`system_exact`).
    A name that only a library defines stays open.
  - [SystemNames](../verification/aeneas/SystemNames.lean): so after the walk over a shard every name has the Lean linker's definition (`system_names`), and without
    `--allow-multiple-definition` Bald reports a name exactly if objects have two strong definitions of it. Bald takes the files in the order of the command, and the Lean linker as they are loaded, with libraries in between.
  - [SystemObjects](../verification/aeneas/SystemObjects.lean): both linkers have the same symbols of an object, from what their readers find in its bytes (`ReadBoth.same`), so the theorem holds
    for all objects of a link (`ReadAll.winners`).
  - [SystemGroups](../verification/aeneas/SystemGroups.lean): a file's mask marks exactly the sections that the Lean linker drops from it, those of the COMDAT groups that lost and those that follow them
    (`system_masks`).
  - [SystemNamesExample](../verification/aeneas/SystemNamesExample.lean), [SystemObjectsExample](../verification/aeneas/SystemObjectsExample.lean) and
    [SystemGroupsExample](../verification/aeneas/SystemGroupsExample.lean) are small links that meet all assumptions, the last two with real object files.

  [What these assume](claim-stages.md#winners-common-and-comdat-groups).
- [GrownAll](../verification/aeneas/GrownAll.lean): what `lld::grow` in bald-resolve-dso-commons does to each name after that walk, in LLD mode (`grow_exact`). Tentative storage gets the greatest size of
  the libraries' definitions and at least their alignments, or gives way to the first library, and the name is noted as an import. If a weak definition stood before the storage, its
  size is that of the events in the order of the command (`replay`). What a library defines is any function here, and nothing compares the result with the Lean linker yet.
  [GrownStorage](../verification/aeneas/GrownStorage.lean) has the loops over the libraries, [GrownNames](../verification/aeneas/GrownNames.lean) one name, [GrownWalk](../verification/aeneas/GrownWalk.lean) all names,
  [GrownReplay](../verification/aeneas/GrownReplay.lean) the events, and [GrownExample](../verification/aeneas/GrownExample.lean) a link that meets all assumptions.
- [BoundOptions](../verification/aeneas/BoundOptions.lean): if stage 81's claim (`Bound`) holds for the options of the request, it
  holds for all others that the reference can end up with (`Bound.offers`, which has no example yet). These only add names of the linker itself. Each must be
  one that Bald defines too, or have the value zero and no definition in an input. The added names must not change which archive
  members are linked, or their order. `Named.Resolves` says so for `chosen`. For `supplied` it follows from what Bald does: it defines a name
  itself only if the program can contain no definition of it (`Whole.vacant`), and `Asks` leaves out links whose archive members have
  such a name (`supplied` in [LinkReferenceSteady](../verification/LinkReferenceSteady.lean)).
- [BindDefinition](../verification/aeneas/BindDefinition.lean): the definition that the walk gives a name is the
  `SameDefinition` that stage 81 has to deliver, with its value, section and size, or the storage of a COMMON symbol
  (`Together.definition`). The steps after the walk are the subject of OrderedNames.
- [BindVisits](../verification/aeneas/BindVisits.lean): the same for all names of a shard at once (`Files.winners`), if the
  occurrences of the shard list the global symbols of its names in order and numbers agree exactly for equal names (`Occurs`).
- [BindObjects](../verification/aeneas/BindObjects.lean): after the walk over a shard, the global of a name has the definition
  that the reference picks from the same objects, and Bald reports a name exactly if the reference has two strong
  definitions of it (`Objects.winner`). It starts from what the [parser](../verification/aeneas/ParseReads.lean) is proved to
  deliver, and `Objects` lists what is still assumed about each file. [BindRows](../verification/aeneas/BindRows.lean) puts
  the files together, which Bald takes in the order of the command and the reference in the order of loading.
  [LinkReferenceNameRows](../verification/LinkReferenceNameRows.lean) says what the reference reads: the command's own
  definitions, then one for each global symbol with a section of each selected file (`name_rows`).
- [UndefinedNames](../verification/aeneas/UndefinedNames.lean): what Bald binds a name to if no object defines it, for a
  static x86-64 link without libraries. `pending` lists exactly the candidates that nothing has defined. For each of them
  `bind_all` takes one step and changes no other global. The name then stays undefined, is left to TLS relaxation, or is
  defined by Bald, which happens only for names that are not `LinkReserved.ordinary`. The theorems assume distinct numbers,
  no `--physical-image-base`, and a trait that answers questions about the script, sections and libraries of the link.
  With GNU ld's default script, in a program that isn't position-independent, Bald always defines the fixed names (`Sure`), such as `_end`
  and `__init_array_start`. [OwnNames](../verification/aeneas/OwnNames.lean) has the list and proves that Bald's own list contains it (`image_own`).
- [MarkedNames](../verification/aeneas/MarkedNames.lean): in GNU mode Bald defines `__start_X` and `__stop_X` if its search finds the section X (`all_marked`).
  `present_in`, the search itself, is not translated.
- [LinkedNames](../verification/aeneas/LinkedNames.lean): the same with libraries, for every kind of x86-64 output (`all_linked`). A name with default
  visibility gets the definition that the libraries offer. If they offer none, it stays undefined, is left to TLS relaxation in a program, or to the loader in a
  shared object. A name with another visibility never gets a library's definition. This holds for names that no linker defines itself. What the libraries offer is an
  assumption (`Answers`): the answer depends only on the name and its
  reference, in each state that Bald's questions lead to ([BindStates](../verification/aeneas/BindStates.lean)), and the list of names that Bald looks up is the one that it binds.
- [LinkLibraries](../verification/aeneas/LinkLibraries.lean): that assumption holds for real links in GNU mode (`real_answers`). `Around::new` looks up each name with
  `FirstDefinitions::get`, one by one or in parallel (`new_exact`), nothing that Bald asks the link later changes what it found (`real_keeps`), and `provided`
  makes the import of it (`provided_exact`). So an ordinary name gets the library that `get` found for it (`real_linked`). `classify`, which passes the names on, does not translate.
  [LinkWitness](../verification/aeneas/LinkWitness.lean) is a small link in which all assumptions of `real_linked` hold, and those of `same_library` ([SameLibrary](../verification/aeneas/SameLibrary.lean)), which joins it with the search in the libraries.
  Its library is [written by hand](../verification/aeneas/DsoByHand.lean), so that it needs no assumption about how the parser reads bytes, or parsed from a file.
  [OwnerWitness](../verification/aeneas/OwnerWitness.lean) has a link for the theorems about the reference's choice (`owner_first`, `owner_open`).
- [RetainedLibrary](../verification/aeneas/RetainedLibrary.lean): which library an import has after `--as-needed`, in GNU mode. `selected_metadata` keeps the library if it
  is still there, and otherwise takes the first one that is and has the name (`reselected`). If names were bound to the first library of the list, and those left are in
  the same order, the import gets the first of them that has the name (`settled`). What `first_definition` returns is an assumption here (`Searches`), which `first_exact` proves.
  [SkippedLibraries](../verification/aeneas/SkippedLibraries.lean) goes on to `settled_metadata`: Bald may leave out the first libraries if they don't have the name (`skipping`), and if
  the libraries are loaded in another order, the import goes to the first one in that order (`settles`).
  [KeptLibraries](../verification/aeneas/KeptLibraries.lean) says that this is the first library that supplies the name in the reference (`kept_library`).
  [ImportedLibraries](../verification/aeneas/ImportedLibraries.lean) starts from the name that the objects leave open (`imported_library`).
  [RetainedWitness](../verification/aeneas/RetainedWitness.lean) is an example in which all assumptions of `settled`, `skipping` and `settles` hold, and
  [ImportedWitness](../verification/aeneas/ImportedWitness.lean) one for `kept_library` and `imported_library`.
- [FirstLibrary](../verification/aeneas/FirstLibrary.lean): `FirstDefinitions::get` returns the first library of its list whose symbols answer to a name, with its
  place and the record of the symbol (`first_library`). This is the search without the index, which only very large links build. The model `Real` fills the open
  types and functions of the translation with those of the entry `dynamic`, so that its theorems apply.
  [FirstWitness](../verification/aeneas/FirstWitness.lean) has two libraries for which all assumptions hold, and Bald takes the second.
- [IndexedNames](../verification/aeneas/IndexedNames.lean): the index, which `FirstDefinitions::new` builds in parallel. One key at a time, the first library with a name
  keeps it (`add_key_ok`), a task does this for its run of libraries (`fill_ok`), and the maps of all tasks, asked in order, lead to the first library of the whole list
  (`new_ok`). [IndexedSearch](../verification/aeneas/IndexedSearch.lean): so `get` returns the same with an index as without one (`index_same`). The number of threads is left open. Rayon's `sum` has its model in
  [ParSum](../verification/aeneas/ParSum.lean), which the script imports only where a translation calls it, so that a change there doesn't touch the other parallel entries.
- [MentionedLibraries](../verification/aeneas/MentionedLibraries.lean): how many libraries a search may skip (`FirstMentions::skip`). None of them defines the name, and if no library
  does, none of them refers to it with a type (`skipped`).
  [IndexWitness](../verification/aeneas/IndexWitness.lean) has examples for the theorems about the index. They have too few names for Bald to build one, so they don't show that it returns.
- [AssignedNames](../verification/aeneas/AssignedNames.lean): Bald finds the global of a name or adds one behind all others.
  A change to it leaves every other name and all numbers alone. With that, `--defsym` gives each name its last number and
  `-u` marks each name as needed, whatever the inputs define, and GNU ld's default script takes `_edata`, `__bss_start`
  and `_end`. The step that chooses more bounds for ARM and RISC-V is not translated.
- [OrderedNames](../verification/aeneas/OrderedNames.lean): `settled` gives the final definition of every name once the objects are
  read, for the order of steps in `bald_resolve_assign::order::settle`. GNU ld's default bounds win over everything, then the
  last `--defsym` counts, then the definition of an object. Any other name stays undefined, is left to TLS relaxation, or is
  one that the linker makes itself. The [steps for scripts, libraries, versions and aliases](lean-linker-roadmap.md) are
  assumed to change nothing.
- [NamesOccur](../verification/aeneas/NamesOccur.lean): the lists of the first pass and the numbers of names are what the walk
  over a shard assumes (`Occurs`), if the walk reads them back as they were written (`Reads`).
- [BindFinish](../verification/aeneas/BindFinish.lean) joins the walk, these steps and `bind_all` (`finished`). The names that
  the linker defines itself are then reserved ones, since the walk leaves a name undefined, COMMON or defined by one of
  its symbols ([WalkKinds](../verification/aeneas/WalkKinds.lean)). The three crates are separate translations, so it assumes that
  their globals are the same (`Handled` and `Merged`), for links without versioned names and `--wrap`.
- [BindLast](../verification/aeneas/BindLast.lean): the finished definition of a name is the `SameDefinition` that stage 81 has to
  deliver, whether it comes from the objects (`definition`), from `--defsym` (`defsym`) or is one of GNU ld's default bounds
  (`bound`). [LinkReferenceCommanded](../verification/LinkReferenceCommanded.lean) proves that the reference takes the command's definition
  of a name. The command may define each name only once, and the objects no default bound, since
  [the reference differs from the linkers there](link-reference.md#the-stages-of-bald).
- [BindJoined](../verification/aeneas/BindJoined.lean) puts the globals of all shards in one table: the global under the number of a
  symbol has the symbol's name and the definition of the reference (`symbol`), and no other global has that name (`once`).
  [BindNames](../verification/aeneas/BindNames.lean) says this in the types of the later stages (`Whole.names`), as `Bound.names` and
  `Interned` ask. `Whole` lists what it takes from the other parts and what is assumed. If Bald leaves a name undefined, the
  reference has no definition of it that the program can contain (`Whole.undefined`), also if only the command uses the name.
  With `groups_exact` this gives `Bound` (`Whole.claimed`).
  Bald defines no name itself if the program has a definition of it in a section that Bald keeps (`Whole.own`).
  A used name that stays undefined has no rank, and in GNU mode a strong reference if a file needs it (`Whole.needed`). `keeps` in BindFinish
  carries the reference through the steps after the walk.
  In GNU mode Bald defines each name that the reference places (`Whole.owns`). That includes names that only the command asks for (`Carried.asked`). For `__start_X` and
  `__stop_X` it assumes that Bald's search finds each section of which the reference places the bounds. A reference of the link comes from the command or from an undefined symbol of a file that it takes (`referred` in
  [LinkReferenceTargets](../verification/LinkReferenceTargets.lean)).
- Bald does not count definitions in sections that the program cannot contain, such as excluded ones (SHF_EXCLUDE), but the
  reference does. If its winner is one of those, Bald takes the winner of the rest (`Passes`), which
  [winner_kept](../verification/LinkResolveVisit.lean) and `Together.definition` prove. They assume that Bald leaves out exactly
  the definitions that the program cannot contain (`Leaves`).
- [NumberedNames](../verification/aeneas/NumberedNames.lean): a shard numbers its names without a key in the order of their
  first symbols, behind the names with a key and without gaps. Two of its symbols then get one number exactly if their
  names have the same hash and length (`Counted.same_number`). If names with a key keep to their own numbers, two symbols
  anywhere in the link have one global exactly if their names agree (`one_global`). That the hash table finds what was added, and that the
  numbers fit in 32 bits, are assumptions. The numbers of names with a key are only proved for
  [a model](../verification/aeneas/LinkKeyIntern.lean).
- [ScatteredNames](../verification/aeneas/ScatteredNames.lean): the first pass sorts the global names of a file by shard. Each
  shard gets the names that belong to it, in the order of the file (`scattered`, `listed`). Bald uses the same loops with
  --wrap, where the names of some symbols change first.
- [FirstPass](../verification/aeneas/FirstPass.lean): the readers in `bald-resolve-shards` that these loops use, without
  --wrap. After the first pass, a shard has the global symbols whose names belong to it, in the order of the file
  (`shard_lists`), and each occurrence tells the hash and length of its name (`identity_reads`). The model of atomics
  forgets what is stored, so the numbers that occurrences keep later are not covered.
- [ShardLists](../verification/aeneas/ShardLists.lean): Bald resolves names in shards. The joined lists of undefined names, TLS
  candidates and positional history have the entries of every shard, in shard order. `candidates_exact`: if the numbers of
  each shard follow those of the shard before it, the joined undefined names are exactly the globals of rank 0, ascending.
  So no number is in the list twice.
- [UndefinedCandidates](../verification/aeneas/UndefinedCandidates.lean): the undefined names that can make Bald refuse a link,
  except with `-r`. `candidates_exact`: they are the listed names that need a definition, in order. `strong_found`: a name of
  the list that nothing defines and that has a strong reference is always one of them. In LLD mode a weak definition that was
  lost with its COMDAT copy is an exception.
- [FoundReferences](../verification/aeneas/FoundReferences.lean): in GNU mode, Bald finds every use of such a name by a relocation
  of a section that the output keeps (`uses_found`). It assumes that the iterator over the relocations of a section ends. Which
  sections are kept, which symbol a relocation names and which unwind tables are dead come from functions that are not translated.
- [UndefinedVerdict](../verification/aeneas/UndefinedVerdict.lean): `judge` in `bald-undefined-diagnose` decides what the link does with one
  such name. A strong reference is an error if a live relocation uses the name and no option waives it (`live_refused`).
  In GNU mode no option waives a hidden name (`hidden_refused`). A name with default visibility that only objects refer to
  passes if no live relocation uses it (`unused_passes`).
- [CollectedUses](../verification/aeneas/CollectedUses.lean): `collect` in `bald-undefined-collect` reads the files on several threads and
  puts their uses together in the order of the files (`collect_exact`). For each name it returns the first file and the first places
  (`join_exact` in [JoinedUses](../verification/aeneas/JoinedUses.lean)). In GNU mode it returns a file and a place for every candidate that a relocation
  of a kept section names (`use_collected`).
- [UndefinedRefused](../verification/aeneas/UndefinedRefused.lean): in GNU mode, except with `-r`, `diagnose_live_undefined` returns an error if a relocation that
  the output keeps names something that nothing defines and that an object needs, unless an option waives such names (`undefined_refused`). No option waives a hidden
  name. This assumes that the function returns, that all uses fit in memory and that the relocations of the file can be read. What the messages say is arbitrary.
  LLD mode is not covered. [RefusedUses](../verification/aeneas/RefusedUses.lean) goes the other way: if the reference misses a name, Bald keeps such a relocation (`Linking.unmet`). Its `refuses_of` has no example yet.
- [SectionStep](../verification/aeneas/SectionStep.lean): `place_label` gives an
  output section the address and file offset of the [placement model](dyn-place.md),
  and refuses exactly what overflows. The words reserved in a lazy GOT end on the
  first protection boundary, for any header size.
- [SectionAppend](../verification/aeneas/SectionAppend.lean): binning puts any number of
  inputs into an output section aligned, inside it and in order, and refuses a size that
  does not fit in 64 bits. [RunPacking](../verification/aeneas/RunPacking.lean) shows on
  a model that packing each file's sections first gives the same offsets.
  [ClassWords](../verification/aeneas/ClassWords.lean): the 12-byte table between the two
  passes gives back every class, also with an offset past 4 GiB.
  [ChunkRuns](../verification/aeneas/ChunkRuns.lean): a file's sections of one name go into runs
  that start with their strictest section, at the offsets of `RunPacking`.
  [ChunkKeys](../verification/aeneas/ChunkKeys.lean): the keys of the hash table for files with
  many names agree exactly where the search through the runs would join two sections.
  [ChunkPlaces](../verification/aeneas/ChunkPlaces.lean): `ChunkLookup::place`, which packs one
  section, is proved whole, with and without the table. Sections of one output name, script rule
  and type class never go to an earlier run than the ones before them, and each run holds its
  sections back to back. If a file's runs of one name are placed in order, each section gets the
  offset that it gets if they are placed one by one. The proof assumes less than 2^32 runs, and
  models the `SmallVec` of runs as a slice and the hash table as a list of entries. It found two
  errors where GNU ld's default script puts NOBITS and other sections into one output: a section
  could join a run before the latest one.
  [OffsetAssign](../verification/aeneas/OffsetAssign.lean): after any sort, the inputs get the
  offsets that binning would give them in the new order. If its padding no longer fits in 64 bits,
  the link fails. LLD 18 wraps the size and writes overlapping symbols.
  [CommonPack](../verification/aeneas/CommonPack.lean): the same for COMMON symbols in one block.
  [OutputNames](../verification/aeneas/OutputNames.lean) and [OrphanNames](../verification/aeneas/OrphanNames.lean): in GNU
  mode for x86-64, an input section goes to the output section of the reference linker, whatever its name. Bald also joins a few
  names that GNU ld for x86-64 keeps apart, such as `.srodata.*`, and puts `.gnu.linkonce.s.*` and `.sb.*` into `.data` and
  `.bss`. The reference allows both, since a linker can choose which sections it joins (`Named.collected`).
  [OutputLookup](../verification/aeneas/OutputLookup.lean): in GNU mode without a linker script, an input joins
  the first output section with its name and class (allocated, excluded, note, without bytes in the file), or adds one at the
  end. The class does not matter in the sections that GNU ld's own script writes. So a link has one section for each key, in the
  order in which its inputs bring the keys (`order_exact`). [HintedNames](../verification/aeneas/HintedNames.lean) has the same
  lookup for LLD mode, where only the name counts.
  [StoreInput](../verification/aeneas/StoreInput.lean): `store` adds an input to the section that it joins.
  [StoreLink](../verification/aeneas/StoreLink.lean) puts lookup and store together for all inputs of an x86-64 link without a
  linker script, for each lookup that keeps to `Rule`. [StoreGnu](../verification/aeneas/StoreGnu.lean) and
  [StoreLld](../verification/aeneas/StoreLld.lean) prove `Rule` for the two modes (`gnu_laid`, `lld_laid`). There is one section
  for each key, in the order in which the inputs bring the keys. Each section holds exactly the inputs with its key, in the
  order of the link and packed as if no other section existed. So each input is aligned, lies inside its section and ends before
  the next one starts. The section has the strictest alignment and all permissions that its inputs ask for, and is zero-filled
  only if each input is. The Lean relation `Filled` stands for the serial loop. The closures around the two calls in `bin_impl`,
  which read the headers and handle scripts, groups and `-r`, are not translated.
  [RunLookup](../verification/aeneas/RunLookup.lean) and [RunLoop](../verification/aeneas/RunLoop.lean): the serial loop of
  `bald-layout-bin-core` stores the runs that each file packed in parallel, and it remembers the last section of recent names.
  The tables of names change no answer, and the runs of a section are packed in order (`gnu_runs`, `lld_runs`).
  [RunMembers](../verification/aeneas/RunMembers.lean) opens the runs: every section of a file gets the place that packing it
  alone would give (`runs_open`). [FileRuns](../verification/aeneas/FileRuns.lean) shows that `ChunkLookup::place` packs each
  file so (`file_exact`). Parallel and serial binning therefore make the same table of output sections and give each input the
  same place (`gnu_agree`, `lld_agree`). [BinnerEnds](../verification/aeneas/BinnerEnds.lean): both get through every link whose
  sections stay below 2^64 bytes and don't mix thread-local with other data (`serial_ends`, `runs_end`).
  [BinnerExample](../verification/aeneas/BinnerExample.lean) applies all this to a link of two files. In LLD mode this was false: with 8,192 sections or more, Bald put the notes of a file
  behind the other inputs of their output section. Now a file, too, has one run for each name there, whatever the types are.
  [RankBands](../verification/aeneas/RankBands.lean) and [RankNames](../verification/aeneas/RankNames.lean): the rank of every
  output section, which is also the rank of the dynamic merge proofs.
  [SectionKeys](../verification/aeneas/SectionKeys.lean) and [SectionOrder](../verification/aeneas/SectionOrder.lean): the final
  order for x86-64 without a linker script. Sections without memory come last and `.tbss` comes before other zero-filled data
  (`Final`). `lld_order` covers the sorts of LLD mode. In GNU mode `sort_exact` covers the main sort. Then
  [NotePlaces](../verification/aeneas/NotePlaces.lean) moves the allocated notes: every section stays, those that are no notes
  keep their order, and `Final` still holds (`place_exact`, `property_exact`). It does not say that the notes go where GNU ld has
  them. Its proof found that a note of a shared library went behind a `.rodata` without memory. `sort_exact` assumes that no
  `.plt.got` or `.plt.sec` is without memory or zero-filled, because GNU ld puts those names beside `.plt`. Both sorts take from the inputs that zero-filled data is writable and that nothing is both writable
  and code. They say nothing about `--section-start`, `--section-ordering-file` and headerless images.
  [OrderStage](../verification/aeneas/OrderStage.lean) derives from `Final` what LoadStage assumes of an order (`Usual`),
  apart from the alignments.
- [InitPriorities](../verification/aeneas/InitPriorities.lean) and
  [ConstructorSort](../verification/aeneas/ConstructorSort.lean): in GNU mode Bald reads the priority of a
  constructor section as the reference does, and sorts by priority, then name, then input order. A
  suffix that is no number is left out, since GNU ld's comparison then has cycles.
- [LoadLayout](../verification/aeneas/LoadLayout.lean): `plain::layout` lays out a default
  GNU link, for any number of LOADs and sections. If it succeeds, no two sections share
  memory or bytes of the file, and no two LOADs share a page of memory. Every LOAD holds
  its sections, and its address and file offset agree modulo the page size and its own
  alignment. Zero-filled memory at the end of a LOAD lies past the file image. No page holds
  both a RELRO section and a later writable one, except for the header of a lazy GOT. Only the
  padded `.bss` changes size. Otherwise the call names a LOAD or section that does not
  fit. Which sections RELRO protects comes from a test that the caller supplies, and the
  theorem holds for any test. Not covered: `-z noseparate-code` and a writable first LOAD, which
  still use the general loop. A Rust test compares both paths.
- [LoadStage](../verification/aeneas/LoadStage.lean): LoadGroups, LoadLayout and LoadCounts
  together, in the terms of `Addressed` (stage 85). The calls that group sections into LOADs,
  place them and leave out empty LOADs give sections room of their own in segments that a
  loader accepts, also when the headers have a LOAD of their own. This assumes a layout below
  2^47 and what `Usual` says about the order: sections without memory come last, `.tbss`
  comes before `.bss`, nothing but `.bss` and other NOBITS sections follows `.bss`, and no
  section is both writable and executable. OrderStage derives this from the proved
  order. The large-model sections `.lrodata` and `.ldata` come after `.bss`, so such
  links are not covered. With separate loadable segments, every LOAD lies inside the loaded part of the
  file, also one without file bytes: it states the page as its alignment if it does not start on the wider
  one that a section asks for. The theorem composes the
  calls; it does not translate the code between them.
- [PaddedBss](../verification/aeneas/PaddedBss.lean): `plain::padded_bss` chooses the section that GNU ld pads to whole
  words, the first `.bss` with memory (`found`), so no other section grows (`named`).
- [HeadStage](../verification/aeneas/HeadStage.lean): the same for `plain::layout_with_headers`, which
  `bald-layout-builtin-segments` calls for a default layout. It moves the image base down to a page
  boundary and adds the LOAD of the headers. The base stays on a page, and every byte of the headers
  keeps its address. [RelroTests](../verification/aeneas/RelroTests.lean) shows that the shipped tests of
  what RELRO protects always return, and that a lazy GOT with a header has bytes in the file. It does
  not say that they protect the sections that GNU ld protects. One difference is known: GNU ld puts a writable
  `.gcc_except_table` before `.tdata` and protects it, and Bald puts it after `.data`.
- [RelroPlace](../verification/aeneas/RelroPlace.lean): `relro::file_offset`. The RELRO range of a default layout
  starts at the address of the first section that RELRO protects, at least in part (`Starts` in LoadStage), so it starts
  in a LOAD. If that LOAD has bytes in the file for this address, `file_offset` returns their place (`placed`). Nothing
  else lies before the start on its page (`alone`), if the order puts protected sections before other writable ones
  (`Ahead`). The driver that passes the start on is not translated.
- [RelroOrder](../verification/aeneas/RelroOrder.lean): the key of GNU ld's order puts writable sections in the order of their
  ranks, with zero-filled orphans after `.bss` (`sorted`). So protected sections come before other writable ones (`before`),
  if each rank fits the protection (`Fits`) and at most one section has the rank of `.got.plt`.
- [RankFits](../verification/aeneas/RankFits.lean): the shipped ranks fit in x86-64 links in GNU mode without a script (`fits`),
  so protected sections come before other writable ones (`placed`, `protected_first`). Only `.got.plt` and writable `.plt` and `.iplt` can have
  the rank of `.got.plt` (`slot_names`). `linked_rank` makes the last
  changes to a rank, such as those of `.toc`, `.got2` and `.igot`; [RankLink](../verification/aeneas/RankLink.lean) says which.
  [RelroNames](../verification/aeneas/RelroNames.lean) says exactly which sections `in_relro_for` protects in GNU mode. `Ordinary` lists
  what the proof excludes, because Bald's order really breaks there: protected sections with the flag for large data,
  zero-filled tables such as `.ctors`, `SHF_TLS` on `.toc`, `.got2` or `.got.plt`, writable sections called `.plt` or
  `.iplt` (except as data with eager binding), and `.plt.got` and `.plt.sec`. A protected section with the large flag
  loses its protection in Bald, but not in GNU ld. The proof assumes that GNU ld's script names
  `.data.rel.ro` and `.bss.rel.ro`. The conditions apart from the rank are in `Plain`.
- [SortLevels](../verification/aeneas/SortLevels.lean): the same order has six levels of loaded sections. A level needs one set of
  permissions, and its data in the file precedes its zero-filled memory, so a LOAD can end only between levels. `Phased` (in
  [Phases](../verification/aeneas/Phases.lean)) carries this over the moves of the notes.
- [WritableLast](../verification/aeneas/WritableLast.lean): the same order puts writable sections after all others that are
  loaded (`sorted`), and the ranks fit that (`sides`). Read-only `.eh_frame` and initialized thread-local data share rank 29.
  The third part of the key separates them.
- [OrderNotes](../verification/aeneas/OrderNotes.lean): GNU mode moves notes after the sort. `arranged` composes both calls: the
  final order still has what the layout needs (`SectionOrder.Final`), and writable sections in the order of their ranks, after the
  others that are loaded (`Behind`).
  `ahead` derives `RelroPlace.Ahead` from that, from `LoadStage.Padded` (only the section that GNU ld pads
  changes its size) and from `PaddedBss`. It assumes that the notes that move are read-only and that no `.bss` has the
  flag SHF_TLS. It also assumes that `.rodata` is read-only, because Bald puts the notes of a shared library after it. Bald and GNU ld also move a writable note, for which the GNU assembler warns. Without a build ID, Bald then puts it into the LOAD of the RELRO
  data, and RELRO protects nothing, while GNU ld still protects its data.
- [LinkedOrder](../verification/aeneas/LinkedOrder.lean): `linked` derives the field `linked` of `Addressed` (records of a SHF_LINK_ORDER section
  follow the sections that they describe), and `sorted` derives its assumption from the rows that `apply_link_order` sorts and
  packs (`Packed`). `RunPacking.pack` stands for `offsets::assign`. The keys of the sort must follow the addresses of what the records describe
  (`Climbs`). They do if they are the offsets in one output section (`climbs_alone`) or the addresses themselves (`climbs_addressed`). These theorems have no example yet.
- [LinkedSort](../verification/aeneas/LinkedSort.lean): `sort_linked` returns the same records in the order of their keys.
  [LinkedRows](../verification/aeneas/LinkedRows.lean) derives `Packed` from it, `offsets::assign` and `store`.
- [LayoutRows](../verification/aeneas/LayoutRows.lean): `rowed` gives `HeaderImage.Rowed`, which the header proof assumes, and
  `relro` its part about PT_GNU_RELRO, from the proofs of the layout. Left as assumptions: the property note, the
  unwind index and SFrame data are loaded and have bytes, only loaded sections ask for a NUMA node, and the
  thread-local block ends before the loaded part of the file does. `NoteStage` bounds the notes, but nothing joins its types yet.
- [HeaderHandover](../verification/aeneas/HeaderHandover.lean): what `bald-output-header-layout::of` takes from a finished `Layout`
  for the header writer. `handed` proves that a static link gives exactly `written`, `fenced` turns `LayoutStage.Fence`, which
  `OrdinaryStage` proves, into `LayoutRows.Protected`, and `merged` says that the section with the merged properties is loaded. The
  proof assumes that every number in the order names a section. This is the first translation of the whole type `Layout`. The parts that `of` does not
  read are parameters.
- [DefaultOrder](../verification/aeneas/DefaultOrder.lean): `arranged` proves the whole order of an ordinary link's output sections,
  `bald_layout_default_order::arrange`: it ranks the sections, sorts them, moves the notes and aligns the thread-local block.
  Every section occurs once, has the rank that its name asks for, and keeps everything else, except that the first thread-local one gets the strictest
  alignment of its block. The order has what the layout and RELRO need (`usable`, `RankFits.Placed`). `Inputs` lists what it assumes about the
  sections: alignments are powers of two, permissions are usual, notes and `.rodata` are read-only, and `RankFits.Plain`. Because the first thread-local
  section can get a larger alignment, `Addressed.same` only says that the new alignment is a multiple of the old one, where 0 counts as 1. As for DefaultStage, the
  translation leaves the called functions arbitrary, and [OrderCalls](../verification/aeneas/OrderCalls.lean) puts in their own translations.
  `order_sections` calls `arrange` if no script or option places sections: `OrdinaryOrder.sections_route` proves it, and that the link keeps the
  order. Before that, `order_sections` may store the zeros of `.data.rel.ro` (`Stored`).
- [DefaultStage](../verification/aeneas/DefaultStage.lean): `assigned` proves the whole address stage of an ordinary link,
  `bald_layout_default_addresses::assign`. It calls functions of three other crates. The translation leaves them arbitrary, and
  [DefaultCalls](../verification/aeneas/DefaultCalls.lean) puts in their own translations. The result is `LayoutStage.Sited`, the
  start of RELRO (`Fenced`, given `RelroPlace.Ahead`), and the places of the sections that the link does not load. It
  assumes what `Ready` says about the sections and their order, and an image that ends below 2^47. `LayoutStage.refiled` allows for sections
  without memory that go back to the end of the file. `assign_addresses` first asks `ordinary::route`, which calls `assign` for exactly the links that
  `OrdinaryRoute.link_route` names.
- [SegmentNumbers](../verification/aeneas/SegmentNumbers.lean): `drop_empty` only takes sections without bytes out of the order (`emptied`). Then
  `renumber_segments` gives each segment the range of its sections that stay, and changes nothing else (`segments_kept`). Groups of notes keep the
  sections at their ends (`notes_kept`). `drop_empty_sections` calls `drop_empty` unless no section is empty; its test for the empty sections to keep is not translated.
- [Addressed](../verification/aeneas/Addressed.lean): the two functions that get the sections and segments to change after the address stage,
  `make_room` and `check_sections`, leave those of an ordinary x86-64 link as they are (`room_kept`, `check_kept`).
  `header_table` drops an optional PT_PHDR exactly if no segment maps the program headers, and counts one header fewer (`table_mapped`).
  A link in GNU mode with a loader keeps its PT_PHDR (`loader_kept`), and `LayoutHanded.told` says so in the terms of the two drivers.
- [FinishPages](../verification/aeneas/FinishPages.lean): the page that the headers of an x86-64 link state, which is 4096 if the link does not name
  one (`stated_page`). The step changes no segment unless `-z common-page-size` made the pages larger than that.
- [Interpreter](../verification/aeneas/Interpreter.lean): without a script, PT_INTERP describes a loaded section with bytes: the one that Bald made for the
  name of the loader, else the one that the inputs call `.interp`. An empty section or one that isn't loaded gets no header (`loaded`).
- [LayoutHanded](../verification/aeneas/LayoutHanded.lean): what an ordinary x86-64 link hands from the address stage to the writer of the headers, in the
  terms of `LayoutOrdinary.claimed`. The segments and the page stay the same (`segments_on`, `paged`), there is room for the headers (`room`), and
  the notes keep their places (`notes_on`). It joins SegmentNumbers, Addressed and FinishPages. That `prepare` and `finish` call these functions one after the
  other with each other's results is by reading. A link with `-z common-page-size` above 4096 and no `-z max-page-size` is left out, as its segments can state more.
- [LayoutFinished](../verification/aeneas/LayoutFinished.lean): what `LayoutOrdinary.claimed` assumes of the drivers (`Passed`) holds for what
  `bald_output_header_layout::of` makes of the finished `Layout`, and `program_headers` writes the table for it (`carried`). It assumes `Carried`, one line for
  each value that `prepare` and `finish` store, and `Fits`: limits of addresses and counts, one header planned for each row, and which
  sections the special headers name. That a LOAD holds the headers and that the segments are in order comes from the address stage (`LayoutStage.Alone`).
  `LayoutHanded` proves the lines about segments, the page, the room for headers, notes and PT_PHDR for the functions that the drivers call, and the others hold by
  reading the drivers, except one. `prepare` stores zero as the size of RELRO if `has_relro` found nothing to protect. That the address stage gives zero then,
  too, is not proved. No example shows yet that all these assumptions can hold together.
- [OrdinaryOptions](../verification/aeneas/OrdinaryOptions.lean): `options` gives a link the default addresses exactly if both page sizes are powers of
  two and no loaded section with bytes is aligned to more than a page. `OrdinaryStage.ready` derives from it what `placed` assumes of the options.
- [OrdinaryStage](../verification/aeneas/OrdinaryStage.lean): `placed` joins DefaultOrder and DefaultStage. `arrange` returns, and if
  `assign` then succeeds with memory that ends below 2^47, the result satisfies `LayoutStage.Sited` for the sections as they were
  before both, and with `-z relro` also `Fenced`. `Ready` lists the assumptions, all about those sections and the options: `DefaultOrder.Inputs`, at most
  one section called `.got.plt`, no writable `.plt` or `.iplt`, and no `.bss` with the flag SHF_TLS.
  With `-z separate-loadable-segments`, the default for x86-64, all LOADs end within the loaded part of the file.
  It also gives `LoadStage.Ends`, where each LOAD ends, and the loaded sections in their order in the file.
- [FilePlaces](../verification/aeneas/FilePlaces.lean): `placed` proves where `bald_layout_unloaded::place` puts the sections
  that a link does not load: after the loaded part of the file, aligned, in their order, and apart. Loaded sections keep
  their places, except those without bytes that lie past the loaded part. These go back to its end, aligned.
- [AddressedStage](../verification/aeneas/AddressedStage.lean): `addressed` joins the results about the layout into the stage statement `Addressed`. What the
  parts about symbol values, thread-local storage and the unwind index have to add is in `Valued` and `Headed`.
- [LayoutStage](../verification/aeneas/LayoutStage.lean): `sited` turns the result of `LoadStage`, which follows the
  order of the file, into the fields of `BaldStage.Addressed` about numbered output sections and LOADs. `framed` derives
  its field about `.eh_frame` and `.eh_frame_hdr`. Both assume that the order leaves out only sections without memory.
- [SymbolValues](../verification/aeneas/SymbolValues.lean): `section_sym_value` for 64-bit
  files. An absolute symbol keeps its value. A symbol in a section that is copied whole moves
  with that section, if no symbol of the link moves with deleted `.eh_frame` bytes. A symbol in a
  merged section keeps its distance from the start of the entry that holds it, also if it
  labels the end of the last entry. The fragment table is a parameter that meets
  `Table`: its getters agree, and `map_offset` finds the right fragment through its index.
  That is an [assumption](lean-linker-roadmap.md#stream-10-rust-equivalence) about Rust.
  Not covered: weak undefined, COMMON and linker-defined symbols.
- [SymbolStage](../verification/aeneas/SymbolStage.lean): those values are the addresses that
  `Plan.address` gives the same definitions, for sections that are copied whole and for merged ones.
  `whole_of_spots` and `entry_of_tables` get the places of the sections and entries from the tables of stages 83 and 84.
- [LinkSlotDeferred](../verification/aeneas/LinkSlotDeferred.lean) (in the reference suite): `global_slot` in `bald-layout-assign-locals` gives the
  flag `DEFERRED` to every use of a `DeferredUndef` name that is not swept, whatever the type of the use is. The `MIXED_TLS` variant is not covered.
- [LocalValues](../verification/aeneas/LocalValues.lean): the value that `visit` in `bald-layout-local-value` stores for a
  local symbol of a file without IFUNCs. An undefined symbol is zero, and one in a section that is copied whole moves with it.
  In a merged section it gets the result of `section_sym_value`. Labels in `.eh_frame` and absolute symbols are not covered.
- [LoadGroups](../verification/aeneas/LoadGroups.lean): without a script or placed
  sections, every allocated section is in exactly one LOAD. The LOADs keep the order of the
  sections, and their permissions are the union of what the sections need. File contents
  never follow zero-filled memory directly. If NOBITS sections are writable, no
  LOAD mixes writable sections with others. With separate code, sections of a LOAD that is
  not writable all need the same permissions. Sections next to each other that need the same
  permissions share a LOAD, unless zero-filled memory comes first. A Rust test compares this path
  with the loop for placed sections.
- [NoteGroups](../verification/aeneas/NoteGroups.lean): without a script or
  `--section-start`, `note_groups` puts every loaded note section with contents in one group. A group
  is a run of such sections with the same alignment and permissions.
  [NoteStage](../verification/aeneas/NoteStage.lean): so the notes of a group share a LOAD, and the PT_NOTE
  segment that `note_segment` makes for them ends inside the loaded part of the file. The code
  that passes the groups from one function to the other is not translated.
- [LoadCounts](../verification/aeneas/LoadCounts.lean): a program header is counted, and
  a LOAD is kept, exactly if some section owns memory in it or it holds the headers. The
  file ends with the last byte of a kept LOAD.
- [SectionPlaces](../verification/aeneas/SectionPlaces.lean): a section's header number is
  its position plus one. If the overlap scan finds nothing in sections sorted by address,
  no two of them share a byte, even if one ends at 2^64.
  The sort itself is the standard library's.
- [JobSchedule](../verification/aeneas/JobSchedule.lean): every copy into the output gets
  the slot that a serial walk over the output sections and then the files gives it, for
  any files, sections and chunks.
  [SectionSpans](../verification/aeneas/SectionSpans.lean) lays out the sections in file
  order. [JobCounts](../verification/aeneas/JobCounts.lean) and
  [JobSlots](../verification/aeneas/JobSlots.lean) cover the counts and the slots.
- [DynSymbolsCopy](../verification/aeneas/DynSymbolsCopy.lean): `par_copy` leaves the source's
  bytes in the destination, however the [chunks](#parallel-code) are scheduled.
- [SymbolPlaces](../verification/aeneas/SymbolPlaces.lean): one run of rows of `.dynsym`. If `fill_rows` succeeds, an alias of a copied
  variable has the row that layout gave it, and the ordinary symbols take the other rows in their order, each asked for with
  its position and row. [SymbolTableRuns](../verification/aeneas/SymbolTableRuns.lean) proves the same for the whole table, which threads fill in
  runs of 4096 rows (`fill_runs`). Layout must give the aliases ascending rows after row 0.
- [WrittenSymbols](../verification/aeneas/WrittenSymbols.lean): layout's order and these rows together. Every symbol that `order` got has one row, made
  from its own name, with its own version number, and the map leads relocations to it. The same holds for every other name of a copied variable, and
  no row is left over. [SeatedSymbols](../verification/aeneas/SeatedSymbols.lean) is layout's part. [ListedSymbols](../verification/aeneas/ListedSymbols.lean)
  proves that the function that makes a row (`Records::at`) reads the symbol and its name at the same position. Assumed: `write_symbols`, which Aeneas doesn't translate, hands
  layout's tables to these functions. [WrittenWitness](../verification/aeneas/WrittenWitness.lean) is an example.
- [ClaimedSymbols](../verification/aeneas/ClaimedSymbols.lean): from this to `TablesClaim`. In a file with these rows, strings and version numbers, the conditions "exports", "copied
  variables", "requests", "other symbols" and "rows" hold if the row of every symbol says what the claim asks for this symbol (`claimed`). [SeatedRows](../verification/aeneas/SeatedRows.lean)
  gives what `RowConditions` needs about each: its row is the one that `Records::entry` makes from its own name, its name can be read (`names_read`), and its version number is its own (`ordinary`).
  Still to be shown for a whole link: which condition applies to which symbol. [ClaimedWitness](../verification/aeneas/ClaimedWitness.lean) is an example.
- [SymbolNames](../verification/aeneas/SymbolNames.lean): the names of the dynamic symbols in `.dynstr`, for a link with few symbols (`name_symbols`
  in `bald-layout-dyn-info`). Symbols get consecutive rows from 1 on. The name goes to the end of the table, up to its first `@`, and its
  offset leads to it however much the table grows. It needs globals that occur once and a table below 4 GiB, which `build_small` checks.
  [ParallelNames](../verification/aeneas/ParallelNames.lean) proves the same, and the hashes, for a link with many symbols (`many_named`). Its names come from
  `base_name` (`base`), which leaves out the search for `@` if no input has a versioned name. Assumed: a definition of an object has no `@` in its name then,
  and `append_parts` of `bald-fill-regions` puts the parts that its workers fill behind each other. [NamesWitness](../verification/aeneas/NamesWitness.lean) is an example.
  [LookupNames](../verification/aeneas/LookupNames.lean) covers symbols that only take part in the lookup (`insert_participating`): the symbols, their name
  offsets and hashes go to the same rows, and every symbol gets its new row. Assumed: `Vec::splice` with an empty range inserts the items.
  [SpelledSymbols](../verification/aeneas/SpelledSymbols.lean) sums up both ways to write the names: each offset has the name of its symbol, if no name has a NUL
  ([SpelledNames](../verification/aeneas/SpelledNames.lean)). Names that go to the table later don't change that.
- [SymbolOrder](../verification/aeneas/SymbolOrder.lean): the order of the dynamic symbols (`import_groups` and `symbol_order` in `bald-layout-dyn-info`). First come
  the undefined ones and the exports that the hash tables leave out, then functions of libraries with a PLT entry as their address, copied variables and the other
  exports. The hash tables cover exactly the last three groups (`covered`). LLD mode sorts them again afterwards, which is not covered.
- [DynamicPayload](../verification/aeneas/DynamicPayload.lean): how the path of the loader, `.dynstr` and `.dynsym` get into a 64-bit file. If
  `write_symbol_payloads` succeeds, each payload is in its range and no other byte has changed. The ranges are those of the
  sections, with the size of the payload (`ranged`). Assumed: writing at a range of the file changes only that range, which `slices` proves for a plain slice, and
  `bytemuck` gives the bytes of the rows. The function takes a `CopyTable` and not a closure, because Aeneas loses what a closure
  writes through a `&mut` argument.
- [DynamicRows](../verification/aeneas/DynamicRows.lean): what a row of `.dynsym` says for x86-64 (`entry` in `bald-output-dyn-entry`). A
  symbol that a shared library defines, without a copy, is undefined with size zero and the binding of the reference. A symbol that an
  object defines has the address that layout gave it, or its offset in thread-local storage, the header index of the output section
  that its input section is in, its size after relaxation, and its own type and binding. The place of merged and unwind data is only covered as far as that there is one.
- [CopiedRows](../verification/aeneas/CopiedRows.lean): the other rows of `.dynsym` that `entry` and `alias_symbol` make. A copied variable and each other name of
  it have the place of the copy. A symbol that nothing defines is weak unless a reference needs it. A fixed value is absolute.
  A common symbol is in the section for them, with its address. A thread-local one has its offset in the block, but its section is not proved.
- [LinkerRows](../verification/aeneas/LinkerRows.lean): the row of a symbol that the linker or a script defines. It has the value from
  layout, and a thread-local one has its offset in the block. The symbol is defined unless a script leaves it undefined (`kept`).
  Assumed: the table of sections by address has no zero, and a section that a marker names and `.sdata` have headers. The type and the binding are not
  proved. An indirect function has the value that `resolvers` returns.
- [ScriptResolvers](../verification/aeneas/ScriptResolvers.lean): for x86-64, and without LLD's aliases, `resolvers` returns the address that
  layout's table of resolvers has for the function's PLT entry, unless that entry is the function's address. What the table has is not proved.
- [IndirectRows](../verification/aeneas/IndirectRows.lean): the row of an indirect function that an object defines. Either it is an
  indirect function at the address of its resolver, or an ordinary function at the PLT entry that layout gave it, with size zero.
  Without a PLT entry as its address it is the first. The resolver is at the function's place in the output (`resolver_at`).
- [RowConditions](../verification/aeneas/RowConditions.lean): these rows give the conditions "requests", "copied variables" and "exports" of `TablesClaim` for one symbol, if the
  symbol in `Wanted` has the values that layout and resolution gave it, and the strings and versions in the file are right. That a loader finds a copied variable follows from its row and
  its version number (`SystemLinkSymbolRows.visible_right`). For a symbol that an object defines,
  `binding` says which binding it has. An indirect function is exported with its resolver, or as an ordinary function at its PLT entry. For a symbol of the linker,
  `LinkerRows.type_is` and `binding_is` say which type and binding it has, also if a script gives it a type and size. A thread-local common symbol needs a thread-local section that holds its address.
  Six mutants change what Bald writes, and for each the condition itself, evaluated on Bald's row, turns from true to false (`DynamicRowsCases`).
  [RowConditionsWitness](../verification/aeneas/RowConditionsWitness.lean) has files with the variable, the imported function and the linker's symbol of the next example.
- [RowsWitness](../verification/aeneas/RowsWitness.lean): a small library that meets the assumptions of the theorems about rows, one after the other for a
  variable, an indirect function, an import and a symbol of the linker. Bald's translated code gives the four rows that one expects.
- [PlacedSection](../verification/aeneas/PlacedSection.lean): `section_at` only gives section numbers from its table, and what follows for `linker_section`.
- [DefinedTypes](../verification/aeneas/DefinedTypes.lean): `defined_types` collects the types of
  all globals that the files define, whatever the schedule of its [reduction](#parallel-code).
- [FocusLibraries](../verification/aeneas/FocusLibraries.lean): the two parallel lists of `focus`
  answer for each library, in the libraries' order.
- [DrainPool](../verification/aeneas/DrainPool.lean): work whose result does not depend on the
  schedule gives the same result on the drain's own pool.
- [LiveMark](../verification/aeneas/LiveMark.lean): of the threads that mark a section, exactly the
  first wins, also if its load missed another thread's mark.
- [Chase](../verification/aeneas/Chase.lean) and [Drain](../verification/aeneas/Drain.lean): the
  [parallel drain](#parallel-code) of GC loses no section, and ends at the reachability closure.
- [PhaseJoin](../verification/aeneas/PhaseJoin.lean): `bald_join::join` returns the same results
  on one worker as on several, for jobs whose own results do not depend on the schedule. Its serial
  path catches panics, which does not translate, so a model of `serial_with` stands for that.
- [ScatterSlots](../verification/aeneas/ScatterSlots.lean): the stable parallel
  scatter gives every item its own slot. The slots cover the output, buckets are in
  order, and equal buckets keep the input order, for any number of chunks, items and
  buckets.
- [SortedItems](../verification/aeneas/SortedItems.lean): `sort_by_position` returns the items in order, a permutation of what it got (`sort_ok`), for
  up to 2^32 items, any number of threads and any way that Rayon splits the work. The order has to be a strict weak order, and the position must not contradict
  it. `rows_sorted` says so for the rows of `.eh_frame_hdr`, and `witness` is an example. Its steps are the scatter for many threads (`scatter_ok`), the ranges
  that are sorted by themselves (`distribute_ok`) and the version for one thread (`SortSerial`). Vectors that nobody has filled yet are vectors of options, and
  the proof shows that all are filled at the end. Assumed: after the join of the scatter's threads, memory holds what each of them wrote (`place` in the catalog).
- [MemberTrailer](../verification/aeneas/MemberTrailer.lean): the archive members
  saved in a replacement record read back in order, for any number and length. The reader accepts nothing but the empty trailer and what
  the writer makes.
- [RelinkRecord, RelinkInspect, RelinkSweep, RelinkManifest, RelinkRename, RelinkChurn, RelinkUnits, RelinkOrder, RelinkCalls, RelinkPrepare, RelinkJoin and RelinkOptions](link-cache.md#when-a-patch-may-be-tried): what Bald has checked of the
  command, output, inputs and options when it patches an earlier ELF output.
- [ImageSame](../verification/aeneas/ImageSame.lean): the incremental PE route's `same` says
  whether two images have equal bytes, for any division among [threads](#parallel-code).
- [RiscvPatchCode](../verification/aeneas/RiscvPatchCode.lean) and
  [ArmPatchCode](../verification/aeneas/ArmPatchCode.lean): the jumps and stubs that an ELF
  patch writes, run one instruction at a time ([RISC-V](../verification/aeneas/RiscvRun.lean),
  [AArch64](../verification/aeneas/ArmRun.lean)). A jump is made exactly if the body is in
  reach. It ends at the body and changes no register, except `t3` for a far RISC-V body. A stub
  ends at the address in its slot. On AArch64 it leaves the slot's address in `x16`, as lazy
  binding needs. A RISC-V linkage entry is read as the slot that it loads.
- [ArchiveSelect](../verification/aeneas/ArchiveSelect.lean): the archive members that a
  relink selects are those that a scan of the command line loads, for any inputs, archives and
  references.
  [ReachRows](../verification/aeneas/ReachRows.lean): the section that one relocation keeps
  alive, and which of the loaded definitions of a name wins. The theorems do not cover how
  `Rela::visit` cuts a table into rows, nor `walk` in `bald-gc-edges`, which has its own proof.
- The unwind records of an ELF patch, for any number of records of any size. [EhParse](../verification/aeneas/EhParse.lean): an FDE is accepted exactly
  if its fields fit, and each field is where its CIE's encodings place it. The theorem takes a
  LEB128 reader as given. `LebUnsigned` proves that reader in the entry of `bald-binary-read`.
  [EhMove](../verification/aeneas/EhMove.lean): in a moved section every PC-relative pointer names
  what it did, or the move is refused. [EhSelect](../verification/aeneas/EhSelect.lean): the records
  that a changed object keeps are those of its live functions, in order, each with its relocations
  and a pointer to the one copy of its CIE. It assumes that twice the section's size,
  times the number of FDEs, fits in a `usize`. [EhRows](../verification/aeneas/EhRows.lean): the
  rows of the search table, and its bytes as a consumer reads them. The CIE parser, `replacement_cie`, is in `bald-eh-frame-read`.
  Rust tests compare `fde_at`, which joins the two, with `parse`.
- [FdeTable](../verification/aeneas/FdeTable.lean): a patched search table has the rows of the code
  that stays and the new ones, in the order of their functions, for tables of any size. The rows of a range of code are together, and one that several ranges
  cover goes once.
- [TakenSpans](../verification/aeneas/TakenSpans.lean): the tree of taken ranges says that a range
  meets one of them exactly if a look through all of them does, for any number of ranges in any order,
  also empty ones and those that reach the last address.
- [OwnRooms](../verification/aeneas/OwnRooms.lean): a section that a patch lays out again takes aligned room inside of one old
  place of its object, and what is left stays apart from it, for any number of places and sections. The model of a `BTreeSet` is
  a `BTreeMap` without values, as in Rust. `Own::take`, which asks each kind of place in turn, has no proof: the library's
  `find_map` does not return what its closure borrows.
- [Settled](../verification/aeneas/Settled.lean): the one function that places a section which does not stay. The kinds of old place are
  asked in turn, then the unused end of a segment. The answer is one of the claims `again` and `fresh`, at the section's alignment, and
  an old place that it uses is then in `taken`. `own_takes` is about places of several kinds, which are apart from each other.
- [StaysPut](../verification/aeneas/StaysPut.lean): where a section stays, every global name in it keeps its address and room, and the
  place is aligned, in a segment with the right permissions and in one old range.
  [PlainPlaces](../verification/aeneas/PlainPlaces.lean): `places` offers an old range again only if no address of a global name
  is in it or at its end. [All three serve](link-cache.md#what-a-patch-leaves-that-moves-or-adds-sections)
  the proof that no two sections share a byte.
  [LeftJumps](../verification/aeneas/LeftJumps.lean): when a function moves, each of its names has a jump to its new place at its
  old address, or `jumps` reports the name, and its users are laid out again. The jumps fit in the room of their names and
  meet neither each other nor anything placed before.
- [ObjectPlaces](../verification/aeneas/ObjectPlaces.lean): `place_all`, the loop that gives each section of a changed object its place.
  Its claims are those of [ReplacedRooms](../verification/ReplacedRooms.lean), one after the other, and all bytes of each section that it
  lays out are claimed (`place_all_known`). What `stays`, `settle` and `jumps` promise are its hypotheses (`Rests`), with the theorems
  above that prove them.
- [ObjectLaid](../verification/aeneas/ObjectLaid.lean): `lay_out` runs that loop for one object after the other (`laid_known`, `all_known`),
  after `template` has taken the bytes of a thread-local block that is laid out afresh, if there is one (`template_known`, `started`).
- [RowsThatStay](../verification/aeneas/RowsThatStay.lean): which of the image's symbols stay in the table when a patch lays objects out again
  (`keep_exact`). A definition goes if its address is laid out again and one of those objects had its name, or if sections folded with it
  keep its address. A row that stays has its old fields, but the section that has its address now. The patch is refused if another
  name, as from a script, stands for data that moves.
- [RelaWhole](../verification/aeneas/RelaWhole.lean): the rows of `.rela.dyn` when a patch writes all of it again (`whole_exact`).
- [RowVersions](../verification/aeneas/RowVersions.lean): when a patch makes `.dynsym` again, each symbol keeps its version (`keeps_version`), and
  a name that the patch adds has the base version. [HeaderPlaces](../verification/aeneas/HeaderPlaces.lean): the section headers have the new
  places of what the patch moved (`settle_exact`).
- [InitializerPlaces](../verification/aeneas/InitializerPlaces.lean): the initializer sections of one kind go to old places of their object in the image's
  array, each to one with its size and alignment, and no two to one (`slots_exact`).
- [ThreadBlock](../verification/aeneas/ThreadBlock.lean): when a patch lays the thread-local block out afresh, each section has its own bytes
  in it, at an offset with its alignment, first the initialized data and then the zero-filled data (`laid_exact`).
- [PutBytes](../verification/aeneas/PutBytes.lean): what a patch puts at addresses is in the file at the place of each address, as if it were
  written there one after the other (`files_exact`), although the new bytes of each segment are gathered first and written once, at the
  end (`finish_exact`). `apply` writes sections, slots, stubs and jumps with it.
- [DynamicTold](../verification/aeneas/DynamicTold.lean): a patch writes a value into the entry of `.dynamic` for each tag that it names
  (`tell_exact`). Then the table has the same entries, with those values and otherwise the old ones (`follows`). That `Dynamic::get`
  finds the first entry with a tag, and how the entries are read, is proved in `RelrLookup` and `RelrColdRead`.
- [CopyOwners](../verification/aeneas/CopyOwners.lean): a patch finds the same strong owner of a name
  as the full link, or the same collision, for any definitions in any order. It compares with the rule
  that [LinkBindingRefines](../verification/aeneas/LinkBindingRefines.lean) proves of the full link's
  `select`. It also gives every field that `Pinned::publish` returns.
- The writer of ordinary x86-64 fields, `apply` in `bald-elf-replace-reloc`, had 14 harnesses.
  Older theorems replace them, for all inputs. [writer](../verification/aeneas/LinkRepairRefines.lean)
  covers the field, its range check and every other byte. [read_rela, rela_resolve and
  patch_slot](../verification/aeneas/LinkTargetPatch.lean) run it on a RELA row and a target table.
  [link_agrees](link-reference.md#from-translated-rust-to-loaded-bytes) starts at the definitions of a
  name and ends at the bytes that the loader maps, and [SpanFront](../verification/aeneas/SpanFront.lean)
  covers the cursor that places them. These run in `check-aeneas.sh` and
  `check-spans-aeneas.sh`, not in a catalog.
- [EhHeaderSort](../verification/aeneas/EhHeaderSort.lean): a replaced `.eh_frame_hdr` lists its
  functions by address, with the same rows for every schedule of the [sort](#parallel-code).
- [ScalarEdits](../verification/aeneas/ScalarEdits.lean): the edits deferred by an
  incremental link name exactly the RELA records which differ, and replaying them
  gives the new records, for tables of any size.
- [CopyPlan](../verification/aeneas/CopyPlan.lean): copies within a relinked file leave the bytes that
  they would if each had read the old image, for any number of overlapping copies and any change
  of the file's length. A copy is refused exactly if
  one of its ranges is outside its image, and every changed byte is in a recorded range. The model
  of `copy_within` reads the whole range first.
- [StoredWrites](../verification/aeneas/StoredWrites.lean): a patch cuts the writes that meet no other into pieces for all cores and
  then stores the rest in order. For any writes and any order of the pieces, the file has the bytes of all writes one after the other.
  [AloneWrites](../verification/aeneas/AloneWrites.lean) proves that the sweep marks only writes that meet no other.
  `sort_unstable_by_key` has a model only for a key function that always returns, so the sweep sorts pairs instead of looking places up.
- [DefinitionRows](../verification/aeneas/DefinitionRows.lean): exactly a live definition with a name
  and an address gets rows in a relinked symbol table. The ordinary row describes the body, and the
  exported one keeps the address other objects use, with the size of the jump there if a function moved.
- [KeptRows](../verification/aeneas/KeptRows.lean): a patch filters the old `.symtab` on every thread. For any number of threads and any
  division, the result is the rows that `keep` keeps, in table order, or its first refusal. `keep` is a parameter.
- [Holder](../verification/aeneas/Holder.lean): the section that a row of `.symtab` names has its address, or ends there if none has it.
  If none ends there either, the symbol is absolute. The ranges of the patch's own sections and arrays are parameters.
- [Renumbered](../verification/aeneas/Renumbered.lean): after a patch makes `.dynsym` again, each number that relocations use for a symbol
  leads to the row that now comes from it, or says that the symbol went. New imports and new exports have the numbers that relocations
  already gave them. It assumes fewer than 2³² symbols.
- [HashTable](../verification/aeneas/HashTable.lean): the bytes of the `.gnu.hash` that a patch makes (`built`), and that the loader's
  walk gets to each export (`finds`): its bits are in the filter, its bucket starts at or before it, no word before it ends the
  walk, and its own word has its hash. It assumes that the exports are in the order of their buckets, which `sort_by_key` in
  `rewrite` gives, a filter of a power of two words, and a shift below 32, which Bald's own tables have.
- [ReservedRoom](../verification/aeneas/ReservedRoom.lean): the first patch keeps a table and the room
  after it exactly if one LOAD maps all of it from the file and no other section has a byte there, for
  any segments and sections.
- [AboveImage](../verification/aeneas/AboveImage.lean): the segments of a first patch start above every segment of the image, by at least
  a page, and past the file, at whole pages of the largest size that a segment asks for (`past_above`). Each area starts where the last
  one ended, in memory and in the file (`taken`). How `first` asks for the areas in turn is read.
- [PatchJumps](../verification/aeneas/PatchJumps.lean): x86-64 import stubs and the jumps of moved
  functions reach their target, and are refused exactly if no 32-bit displacement does. An existing
  PLT entry names the slot which it loads.
- [HiddenCall](../verification/aeneas/HiddenCall.lean): whether an edited relocation changes GNU ld's
  count of calls to hidden symbols, for a cache with any number of symbols. An
  answer holds whatever the visibility of the symbols that the cache lacks.
- [BrokenChain](../verification/aeneas/BrokenChain.lean): when an edit breaks the recorded chain
  that kept a section, a walk back through references says that it is kept exactly if a live section
  uses a name defined there or some section on the way has an intact chain, for any graph. It gives up only at the 257th section or at an
  object it cannot read. The theorem assumes that objects are told apart by their owners.
  [RecordedUses](../verification/aeneas/RecordedUses.lean): a placed object's record keeps the last
  uses noted for it, and they count until the object changes. What those uses keep alive follows from
  the proofs of [binding](../verification/aeneas/LinkBindingRefines.lean) and of
  [relocation fields](link-repair-mir.md). A native test follows such a call through a moved callee.
- [ArchiveEdits](../verification/aeneas/ArchiveEdits.lean): as edits load and drop an archive member,
  a weak pointer to its symbol holds after each what a fresh link would store, for any number of
  edits and even for a definition at address zero.
  [SelectedMembers](../verification/aeneas/SelectedMembers.lean): the provider of a symbol names the
  same object once the inputs that are not loaded are gone, for any number of inputs.
  [SymbolDemand](../verification/aeneas/SymbolDemand.lean): only a strong undefined symbol loads a
  member. That the callers of a function which moves are found and repaired follows from
  [CopyOwners](../verification/aeneas/CopyOwners.lean),
  [exact_matching](../verification/aeneas/LinkClosureRefines.lean) and
  [writer](../verification/aeneas/LinkRepairRefines.lean).
  In the same way [placed](../verification/aeneas/LinkTarget.lean),
  [pinned](../verification/aeneas/LinkTargetLookup.lean) and
  [weak_zero](../verification/aeneas/LinkTargetSource.lean) cover `bald-elf-replace-resolve`, where a relocation gets the address of its local section, of a changed
  definition before the old one, or zero.
  Which members an edit loads, which of them a weak reference keeps and which definition it uses
  follow from [ArchiveSelect](../verification/aeneas/ArchiveSelect.lean),
  [ReachRows](../verification/aeneas/ReachRows.lean) and [Walk](../verification/aeneas/Walk.lean).
- [FilteeErrors](../verification/aeneas/FilteeErrors.lean): `-F` and `-f` without
  `-shared` are reported in the order and up to the limit of each driver.
- [RepairRows](../verification/aeneas/RepairRows.lean): code and name repairs are
  admitted exactly if each has a valid width, lies within one section and, unless
  overlaps are allowed, shares no byte with a different repair. The rows are the
  repairs in order, for any number of them.
  [FieldRestore](../verification/aeneas/FieldRestore.lean): a field is read as it
  was before any number of earlier repairs, or refused if it is outside the file.
- [ScalarWord](../verification/aeneas/ScalarWord.lean): an x86-64 field repaired in
  place holds what a fresh link would write there, for any targets, and a record
  covers the bytes of its relocation type.
- [RunRestore](../verification/aeneas/RunRestore.lean): a cached compressed debug
  section unpacks exactly if its bytes are a record, to the bytes which its
  literals and source references describe, for any number of runs.
- [AdlerJoin](../verification/aeneas/AdlerJoin.lean): combining two Adler-32
  checksums gives the checksum of the joined bytes, for any lengths.
- [AdviceRanges](../verification/aeneas/AdviceRanges.lean): the memory advised
  for read-only input mappings is exactly the pages under the acceptable ranges,
  in ordered chunks of at most 32 MiB, for any number of ranges and any
  power-of-two page size.
- [TermNames](../verification/aeneas/TermNames.lean): which terminal names get
  colored diagnostics, for names of any length.
- [CliTrieLookup](../verification/aeneas/CliTrieLookup.lean): each option
  vocabulary keeps its longest match, for any table and argument. The
  command-line suite uses the same proof with overflow checks on.
- [EhFrameRecords](../verification/aeneas/EhFrameRecords.lean): every item of an
  unwind section, in both DWARF formats and byte orders, for sections of any
  length.
- [EhFrameWalk](../verification/aeneas/EhFrameWalk.lean): in a section that the reference linker accepts, these items
  are its records: one CIE, then an FDE for each relocation, without gaps up to the end.
- [IndexRows](../verification/aeneas/IndexRows.lean) and
  [LinkClosureRefines](../verification/aeneas/LinkClosureRefines.lean): which rows
  of a symbol table the relinker indexes, that its keys sort by hash, table and
  position, and that a lookup finds every colliding row. They hold for tables of
  any size. The hash function is an
  arbitrary parameter which must not panic. The table must end 264 bytes below
  the largest `usize`, which every slice in Rust does, because the hint for a later
  name computes an offset past its end.
- [SpanUnion](../verification/aeneas/SpanUnion.lean) and
  [SpanHolding](../verification/aeneas/SpanHolding.lean): a relink's sets of
  address ranges answer membership and containment as a scan of the ranges does,
  for any number of them in any order.
  [SpanLast](../verification/aeneas/SpanLast.lean) covers the search they share.
- [SpanOverlap](../verification/aeneas/SpanOverlap.lean): the bounds of overlap
  questions, and the sweep which finds a byte with two owners.
- [UnresolvedPolicy](../verification/aeneas/UnresolvedPolicy.lean): which undefined
  references are checked after any options that change it, for every kind of output. A plain
  test takes every policy and kind through `build_elf_args`, which Aeneas does not translate.
- [EntryName](../verification/aeneas/EntryName.lean): an option replaces any earlier entry
  and keeps every byte of its operand.
  [ReportPaths](../verification/aeneas/ReportPaths.lean): where a garbage collection report,
  a time trace and a separate debug file go, for any names.
- [MapDispatch](../verification/aeneas/MapDispatch.lean): where a link map goes, for any
  renderer and destinations. The file is written first, and its error stops the link before
  anything is printed, for both linkers.
- [Walk](../verification/aeneas/Walk.lean): the worklist that section graphs share marks exactly
  what its roots reach, and expands each section once, for any finite graph. It fails only at a section that it reached and could not read. The proof takes a
  stack with the usual laws. `walk` and `drain` pass their closures on to `expand`.
- [UnwindPass](../verification/aeneas/UnwindPass.lean): a pass over unwind records reports a
  change exactly if it kept a new section, and passes that end without one reach the least fixed
  point with the ordinary edges, for any records.
- [RequiredNames](../verification/aeneas/RequiredNames.lean): the names of `--require-defined`
  that are missing are reported last to first, once for each time they were given.
- [TraceWhole](../verification/aeneas/TraceWhole.lean): the joined table for stack traces of `bald-sframe` tells
  [what the claim asks for](claim-stages.md#stack-traces). The parts on the way are the reader (`TraceTable`), the rows that stay (`TraceKeep`,
  `TraceSection`), the writer (`TraceLoop`, `TraceJoined`), the starts of the functions (`TraceStarts`),
  and the rows for the PLT (`TracePlan`).
- [SframeRetired](../verification/aeneas/SframeRetired.lean): a merged SFrame table drops exactly
  the input sections it took, for any placements.
- [SectionAssert](../verification/aeneas/SectionAssert.lean): a section `ASSERT` is recognized by
  its lowered form alone, for any expression, and its value never moves the location counter or
  becomes an offset. The evaluations are parameters.
- [ChunkTypes](../verification/aeneas/ChunkTypes.lean): merging the types of any number of inputs
  gives the same output type however ld.lld groups them, and folding `.ctors` into `.init_array`
  does not change which output section either finds, for any name.
- [StackPolicy](../verification/aeneas/StackPolicy.lean): GNU ld's stack header, permission and the
  input that its warning names, for any inputs, every machine and any size.
- [LoaderNames](../verification/aeneas/LoaderNames.lean): each string added to `.dynstr` can be read
  at the offset recorded for it, whatever is added later, for any names.
- [ListedNeeds](../verification/aeneas/ListedNeeds.lean): the versions that a file needs from its libraries (`assigned`). Each number that `assign` puts in
  `.gnu.version` for such a version is in one record of `.gnu.version_r`, in the list of the right library and with the name and hash of the version.
  Every record is of a version that a symbol asks for or that marks a feature of glibc, and no library has an empty list. Only references of an LLD link can
  have weak records, which a loader forgives. If a file needs a `GLIBC_2.*` of a `libc.so.*`, then it also asks for the versions that mark its features,
  packed relocations and marked PLTs ([GlibcFeatures](../verification/aeneas/GlibcFeatures.lean), with the names in `features_right`).
  [NumberedVersions](../verification/aeneas/NumberedVersions.lean) proves this for one more version, and
  [LinkedVersions](../verification/aeneas/LinkedVersions.lean) for all symbols.
- [SymbolVersions](../verification/aeneas/SymbolVersions.lean): all of `build_requirements`, for any symbols and any number of threads (`required`). If a library
  provides a symbol, then the symbol's number leads to the record with this library's name and the version that the library gives the symbol
  ([ProvidedVersions](../verification/aeneas/ProvidedVersions.lean)). A symbol that the file defines has the number from `.symver` or from its node in the version script (`Defines`).
  Any other has number 1, or 0 in LLD mode if nothing provides it. The other names of copied variables get theirs in the same way. The file asks no library for a version without a reason. No two records have the same number, and
  a record is weak only if the link is one of LLD's and no file has a strong reference. The theorem assumes fewer than
  32,768 own versions, which `build_definitions` checks. What a library says of a name (`SharedObject::definition`) is a foreign function here; `DsoLookup.definition_ok` is about it.
- [OwnVersions](../verification/aeneas/OwnVersions.lean): the versions that a file defines. Each named node of a version script and each version that only
  `.symver` names gets a record of its own in `.gnu.version_d`, with its name, hash and number (`nodes_numbered`). A symbol with a version
  gets this number, hidden unless it is the default (`bound_right`), `foo@` gets the hidden version of the file (`explicit_right`), and
  any other symbol the number of its node in the script (`node_right`). The parents of a version are read by their names (`described`).
- [DefinedVersions](../verification/aeneas/DefinedVersions.lean): all of `build_definitions`, for any version script and any `.symver` (`definitions_right`). The records are
  numbered in order, and the first one is that of the file. Each node of the script and each symbol that `.symver` binds leads to the record with its name, in whatever order
  a hash map has its entries. If the output defines undeclared versions, every such symbol has a record. No record is of a version that
  neither the script nor `.symver` names. `mark_empty_definitions` changes only the flag for weak versions ([MarkedVersions](../verification/aeneas/MarkedVersions.lean)).
  Which versions are weak is not covered, nor are the parents of the final records.
- [LoadedVersions](../verification/aeneas/LoadedVersions.lean): what the claim's reader finds in a file that has these tables and strings. Under the number of a symbol
  from a library it finds this library and the version, and under the file's own numbers nothing (`needs_loaded`). `.gnu.version_d` gives it the file's versions and no others (`own_loaded`).
  A symbol that `.symver` binds has this version, hidden for `foo@V` (`explicit_tag`), and one that a named node of the script exports has the node's version (`node_tag`).
  The texts in the link must have no NUL, and no library may have 65,536 versions, which `needs_size` checks.
- [RecordedVersions](../verification/aeneas/RecordedVersions.lean): the condition "records of versions" of `TablesClaim` for the tables of one link (`recorded`): each number has a record,
  only a symbol that the file defines has one of the file's own versions, and a file with packed relocations asks for the version of glibc that knows them (`packed`), given the conditions about
  needed versions, needed libraries and the places of other tables. [RecordedVersionsWitness](../verification/aeneas/RecordedVersionsWitness.lean) has a file for which all assumptions hold.
- [WantedVersions](../verification/aeneas/WantedVersions.lean): the conditions "needed versions" and "defined versions" of `TablesClaim` hold for these tables (`read_right`),
  if the versions in `Wanted` are those of Bald's symbols and copied variables. Each number in the table of the symbols is 0 or 1 or has a record (`numbers_recorded`). It assumes that no two libraries have the same name, that a GNU link has one glibc, and that a map has one entry for a key.
  [WantedVersionsWitness](../verification/aeneas/WantedVersionsWitness.lean) has a file for which all assumptions hold together.
- [SymbolNumbers](../verification/aeneas/SymbolNumbers.lean): what the claim's reader gets from the number of one symbol: the library and the version for a symbol that a library provides
  (`provided`) and for another name of a copied variable (`copied`), and no version of a library for any other symbol (`own_`). Numbers for libraries start at 2.
- The parser's state after any options in any order:
  [OrderRequests](../verification/aeneas/OrderRequests.lean) (symbol order files and call graphs),
  [SizeErrors](../verification/aeneas/SizeErrors.lean) (which invalid PE size is reported),
  [SectionStarts](../verification/aeneas/SectionStarts.lean) (`-Ttext` and `--section-start`),
  [PackingMode](../verification/aeneas/PackingMode.lean) (`--pack-dyn-relocs`) and
  [OptionSwitch](../verification/aeneas/OptionSwitch.lean) (the on and off `-z` keywords).
  [SectionAddress](../verification/aeneas/SectionAddress.lean) reads an address of any length as
  LLD or as `strtoull` does.
- [ScriptPrecedence](../verification/aeneas/ScriptPrecedence.lean): whether an option or a script
  names the entry and the raw output format.
  [ScriptHistory](../verification/aeneas/ScriptHistory.lean): which of any number of default scripts
  counts, and which INSERTs of any number of scripts wait for a section. Plain tests read real
  scripts through `apply` and `finish_default`, whose trait objects Aeneas does not translate.
- [BuildIdStyle](../verification/aeneas/BuildIdStyle.lean) and
  [BuildIdHex](../verification/aeneas/BuildIdHex.lean): what the last `--build-id` chooses, for any
  style and any number of digits. The system's random bytes are an arbitrary function.
- [InputErrors](../verification/aeneas/InputErrors.lean): which input errors are printed, in what
  order, and which one ends the link, for any inputs, donors, limit and callback. An input past the limit is never asked for.
- [ColorChoice](../verification/aeneas/ColorChoice.lean): which color option counts on a command line
  of any length, for any rule about which options take an operand. A plain test checks that a link asks the
  terminal at most once, because the answer is kept in an atomic.
- The command-line suite (`check-aeneas.sh --cli`) already proved the output mode, duplicate
  definitions, input scopes, deferred options and the COFF error limit.
- [SymbolRuns](../verification/aeneas/SymbolRuns.lean): how workers share the output symbol table.
  Each chunk's local and other symbols get slots of their own, in the given order, as many as were
  counted. This holds for any symbols and chunk size.
- [HashedNames](../verification/aeneas/HashedNames.lean): a name's lookup in a library's `.gnu.hash`,
  for any table: its filter, chain, the first strong or else weak definition, and explicit versions.
  If the chains hold every visible definition, the answer is that of a scan of all symbols. The hash itself is a parameter. Its catalog entry is `dynamic`, which has
  [all that Bald reads from a shared library](lean-linker-roadmap.md#stream-121-shared-libraries-as-inputs):
  a proof about one translation does not fit another, even of the same code.
- [ExportOrder](../verification/aeneas/ExportOrder.lean): the parallel sort of exported symbols by
  hash bucket gives the stable order, for any symbols, runs and buckets.
  The closure that stores a position is a parameter.
  [SortedExports](../verification/aeneas/SortedExports.lean) proves this for the whole of `bucket_order`.
- [CompactNames](../verification/aeneas/CompactNames.lean): in a link with 2 to 64 dynamic symbols, `compact_symbol_names` lets names that are ends of
  others share their bytes. Each offset still leads to its own name with its NUL, and the bytes before the names stay (`compacted`).
  This is about `compact_ordered`, which does everything after the sort, for every order that has each name once. The sort is the standard library's.
  [SharedSuffixes](../verification/aeneas/SharedSuffixes.lean) proves which names share.
- [ExportTable](../verification/aeneas/ExportTable.lean): what `order` in `bald-layout-dyn-gnu-order` does to the dynamic symbols. The
  imports stay, and the exported symbols and copy aliases are moved to other rows, each to one. If the tables were in step before, they
  are after: the names, the versions and the row that the map gives each global belong to the symbol of that row, the aliases have
  ascending rows, and each stored hash is the hash of the name in its row, for both hash tables. It needs globals that occur once and
  fewer than 2^32 symbols. [ExportRows](../verification/aeneas/ExportRows.lean) proves the parts.
  `scatter`, `order_groups` and `renumber_dense` start the workers that write to separate places of one table. They have models that do
  this in turn. [SysvHash](../verification/aeneas/SysvHash.lean) proves the hash for the SysV table.
- [GnuTable](../verification/aeneas/GnuTable.lean): the `.gnu.hash` table of a full link (`write_gnu_table`). If the function
  succeeds, the section holds a right table for the hashes that it asked for, whatever was there before: the header, the first
  symbol of each bucket, the hashes with a mark at the end of each bucket, and both filter bits. It assumes a size and shape that
  `GnuHashShape` gives (`usable` in [DynHashRefines](../verification/aeneas/DynHashRefines.lean)), and is for 64-bit files. [HashNames](../verification/aeneas/HashNames.lean)
  proves about the function that supplies these hashes (`gnu_hash_of`) that each is the hash of the symbol's own name, or the one that
  layout stored for it. [ExportTable](../verification/aeneas/ExportTable.lean) proves that layout stores the right ones. Given hashes of the names,
  [DynGnuTable](../verification/DynGnuTable.lean) proves that the reader of ELF files accepts the section, that every defined symbol is
  found through it by its name, and that no other row is in it.
- [SysvTable](../verification/aeneas/SysvTable.lean): the `.hash` table (`write_sysv_table`), for every machine but s390x, which has words of eight bytes.
  If the function succeeds, each bucket has the last symbol with such a hash, and each symbol leads to the one before it. The
  section has to hold zeros before, also in a file that Bald overwrites: copying the inputs clears the gaps between them.
  [SysvNames](../verification/aeneas/SysvNames.lean) proves that each hash is that of the symbol's own name, or the stored one.
  [DynSysvTable](../verification/DynSysvTable.lean) proves that the reader of ELF files accepts such a table and finds every symbol through it.
- [ClaimedHashes](../verification/aeneas/ClaimedHashes.lean): the condition "hash tables" of `TablesClaim`. In a file with one of these tables and with rows whose names have the
  hashes in it, the claim's reader accepts the table (`gnu_right`, `sysv_right`). Each symbol with a section or an address has to come after the first hashed one.
- [VersionTables](../verification/aeneas/VersionTables.lean): the three version tables of a full link. `write_symbol_versions`,
  `write_needs` and `write_definitions` fill a section of the right size with exactly the bytes that
  [DynWriter](dyn-writer.md) lists for the records, or `write_needs` and `write_definitions` fail because a count does not fit its 16 bits.
  `needs_size` and `definitions_size` return the right size if they succeed.
- [SectionStart](../verification/aeneas/SectionStart.lean): the place that `section_start` returns for such a table is the start of its
  section in the file, and the table fits both the section and the file.
- [DynamicTags](../verification/aeneas/DynamicTags.lean): the dynamic section of a full link, for x86-64 and the command line of GNU ld.
  If `entries` succeeds, it returns exactly the tags that the layout asks for, in this order, and then zeros up to the size that the
  layout gave the section. `lld` mode and other processors are not covered. A loader knows all of these tags (`known`), if it knows the one of
  `-z unique` (DT_GNU_FLAGS_1).
- [ReadTags](../verification/aeneas/ReadTags.lean): in a file with these entries, the claim's reader finds exactly this list (`read_tags`). With `-F` twice, GNU ld and Bald keep the last one,
  so the proof assumes at most one filter. [DirectoryBytes](../verification/aeneas/DirectoryBytes.lean) is the part about bytes.
- [ClaimedTags](../verification/aeneas/ClaimedTags.lean): then the ten conditions of `TablesClaim` about the entries hold: "strings", "needed libraries", "own name", "search paths", "other names",
  "binding time", "search order", "flags", "places of other tables" and "known tags". `Tells` lists what layout's record has to say for this: the strings at the offsets are those that the command
  asks for, the flags are those of the command, and the other stages place their tables where the claim says. [DynamicTagsExample](../verification/aeneas/DynamicTagsExample.lean) takes one library with its own name, a search path, flags, relocations and versions from the record of layout to what a loader reads in the file.
- [OpenedTags](../verification/aeneas/OpenedTags.lean)`.whole`: the dynamic section names each table of relocations (DT_RELA, DT_RELR and DT_JMPREL) with its address, its size and the size of a row, or not at all.
  The claim's reader asks for this ([SystemLinkOpened](../verification/SystemLinkOpened.lean)`.accepted`).
- [LayoutRecord](../verification/aeneas/LayoutRecord.lean)`.recorded`: the record that layout makes has the flags of `configure_dynamic_flags` for the bits that the command asked for. The loader also
  binds at once if there is no PLT, but a table for indirect functions. The offsets of names stay as they were chosen.
- [RecordFlags](../verification/aeneas/RecordFlags.lean)`.told` puts `recorded` and `flags_told` together: the six conditions of `Tells` about flags hold for the record, if the options given to
  layout are those of the command (`Asks`). `commanded` starts from the options of the whole link (`Commands`), from which `dynamic_options` makes them. It assumes that a link with a table for indirect functions in DT_JMPREL has a PLT, as Bald's routing makes sure unless Android's packed relocations are on.
  The writer's record is another type in Lean, so `Same` says that its three words of flags are those of layout.
- [SymbolRecords](../verification/aeneas/SymbolRecords.lean): which symbols fit an ELF32 record, and
  that reading one gives the symbol back.
  Together with `HashedNames` they cover
  [export lookup](gnu-export-lookup.md).
- [TargetRecords](../verification/aeneas/TargetRecords.lean): code folding tells two relocation
  targets apart exactly if they differ, for any targets.
  The proof sees the locked pool as the value it holds at each comparison.
- [ScriptNumbers](../verification/aeneas/ScriptNumbers.lean): a linker script's integer literals. For
  GNU ld the scanner takes the longest text that a rule of its lexer matches, with the value that
  `strtoul` gives; for lld it takes one word, and fails exactly on the words that lld refuses.
  [ScriptTokens](../verification/aeneas/ScriptTokens.lean) states the rules.
- [HintedNames](../verification/aeneas/HintedNames.lean): the cache of output sections for the names
  that parsing hints at changes nothing. Any run of hinted and other lookups gives the sections, and
  leaves the table, that lld's lookup by name gives, even if section headers change in between. The
  hash map of names is a model: a list that binds each name to one section.
- [LinkContract](../verification/aeneas/LinkContract.lean): any run of the ELF options that choose the
  output kind, where libraries are searched and which undefined references are errors, with
  libraries and `--push-state` between, up to the verdict of the link. [OutputPlatform](../verification/aeneas/OutputPlatform.lean) and
  [DiagnosticEffects](../verification/aeneas/DiagnosticEffects.lean) cover changes that come from a
  format or a platform, and the diagnostics that the link shares.
- [LoaderFlags](../verification/aeneas/LoaderFlags.lean): the `-z` words for the loader and the stack, in
  any order, for any reader of numbers. The parser of all `-z` words was too large to
  translate in 15 GB, so these words have a function of their own.
- [DylibVersions](../verification/aeneas/DylibVersions.lean): the last request for each version of a
  Mach-O dylib, the first error of a link, and when the inputs choose the format, for any
  reader and detector. [MachoRequests](../verification/aeneas/MachoRequests.lean): switches that each
  replace one request. [PlatformVersions](../verification/aeneas/PlatformVersions.lean): the
  deployment targets after any run of options.
  [IgnoredOperands](../verification/aeneas/IgnoredOperands.lean): the operands of ignored options.
- [Ld64Checks](../verification/aeneas/Ld64Checks.lean): which conflict between Mach-O options is
  reported, and which runtime search paths stay, for any number of paths of any length.
- [WorkerCounts](../verification/aeneas/WorkerCounts.lean): the worker and partition counts of wasm-ld,
  for operands of any length.

- PE command lines from eleven crates
  - [PeSwitch](../verification/aeneas/PeSwitch.lean): a slash switch such as `/nxcompat:no` replaces its own setting, and a
    refused value changes nothing. [PeProtection](../verification/aeneas/PeProtection.lean) covers the five that need
    lld-link's option table. [PeHeaderSwitch](../verification/aeneas/PeHeaderSwitch.lean): GNU's switches
    for DLL characteristics, where a relocation switch also decides those it depends on.
  - [PeAutoImport](../verification/aeneas/PeAutoImport.lean) and [PeVersions](../verification/aeneas/PeVersions.lean): automatic imports and
    MinGW's subsystem version after any number of options, given the parsed numbers.
    [PeIndexList](../verification/aeneas/PeIndexList.lean): the last ThinLTO index list. [PeEntry](../verification/aeneas/PeEntry.lean): the
    entry request after any number of options.
  - [PeXlink](../verification/aeneas/PeXlink.lean): `--Xlink` forwards its operand unchanged, whatever it is.
    [PePluginOption](../verification/aeneas/PePluginOption.lean) and [PeIgnored](../verification/aeneas/PeIgnored.lean): which options are
    ignored. [PeExclusions](../verification/aeneas/PeExclusions.lean): the names in an exclusion list of any length.
  - [PePadding](../verification/aeneas/PePadding.lean) and [PeBase](../verification/aeneas/PeBase.lean): `/functionpadmin` and
    `/base` read any number in any radix, if an
    ASCII character starts and ends the operand. [PeFunctionPadding](../verification/aeneas/PeFunctionPadding.lean): the padding
    of any number of objects. The theorem takes the flags of each compile record as given,
    and a native test reads them from COFF objects.
  - [PeDefaults](../verification/aeneas/PeDefaults.lean) and [PeOutputName](../verification/aeneas/PeOutputName.lean): the default image, import
    library and side files for paths of any bytes. [PeConflicts](../verification/aeneas/PeConflicts.lean): which conflict
    or bad size is reported. [PeEmulation](../verification/aeneas/PeEmulation.lean): the first option that the
    emulation refuses. [PeParserMode](../verification/aeneas/PeParserMode.lean): what the parser asks of its mode.
  - [PeOptions](../verification/aeneas/PeOptions.lean) and [PeSettle](../verification/aeneas/PeSettle.lean) prove that the header options of
    `lld-link` and the settings made from them are [what the Lean linker's are](pe-link-claim.md#from-the-command-to-the-headers).
    [WordText](../verification/aeneas/WordText.lean) relates a Rust `str` to a Lean `String`: splitting at a character, comparing without case, and numbers.
  - [PeDll](../verification/aeneas/PeDll.lean), [PeCharacteristics](../verification/aeneas/PeCharacteristics.lean) and
    [PeDefinitions](../verification/aeneas/PeDefinitions.lean): the output mode after `/dll`, the header bits of the
    resolved options, and the section directives of any number of definition files that merge
    without running out of room.

  The handler of `bald-args-pe-options` as a whole is too large for these theorems. Native tests
  check that each address option leaves the other requests alone.

Lean models only what the fork declares. If the caller of such a closure reads
the captured variables afterwards, the generated Lean does not type-check.
`bald-input-rank` needs `types = ["std.path.PathBuf"]` in the catalog,
which makes the path type an arbitrary parameter. `functions` does the same for
foreign functions, and their signatures can use those types. Do not model `PathBuf` in the
fork: the CLI proofs define it themselves. Negation without overflow checks is
supported for Lean only.

A generic closure cannot take a `&mut` argument: the translated call does not return what it left
there, and Lean rejects the caller. Since the pin e52ed488, the fork inlines most of these calls. Otherwise, pass a small trait with a `&mut` method instead, as
`bald-gc-unwind` does. A closure passed by value also loses what it changed, so take it by `&mut` if a
theorem is about its calls.

A crate that uses `try_fold`, or `try_for_each` with a closure that the caller did not write in place, needs `exclude = ["core::ops::try_trait::Residual"]`
in the catalog. That breaks the recursion between `Try` and `Residual`. Aeneas
ignores destructors, so a claim about `Drop` needs a native test.

Where a harness had only a few possible inputs, a plain test that runs all of them proves as
much. These tests replaced five harnesses:

- [special-output](../crates/bald-special-output/src/lib.rs): a failed link removes its
  temporary file at most once, and never a file that reused its name. All 128 combinations run
  against real files, and a counter also catches an unlink that is retried at once.
- [lto-assembly](../crates/bald-lto-assembly/src/combined/stages.rs): each assembly output is
  named after its LLVM task ID, for every pair of IDs up to ten.
- [lto-index](../crates/bald-lto-index/tests/index_operands.rs): the plugin gets both
  index-list operands in their order, for every spelling and kind of output. The
  [CLI index](cli-proof-coverage.md) lists only proofs, so it no longer names this rule.
- [section-hints](../crates/bald-section-hints/tests/stable_id.rs): a cached output name keeps
  its number, and no other slice is taken for a cached name.

### Types that several entries share

Each entry has a translation of its own, so the same Rust type is another type in Lean for each of them. A theorem that takes
an `ObjectFile` from one entry to another could not even be stated without a bridge between the two copies. With `shared = true`, an
entry takes the types that [SharedTypes](../verification/aeneas/SharedTypes.lean) declares from there. The functions stay in
the entry. Two entries that translate the same function now agree by `rfl`:
[ScanReads](../verification/aeneas/ScanReads.lean) uses a theorem about `stored` from the stages of a link for the scan
(`same_stored`), and shows that the scan reads the symbols, names and sections of the object that the stages pass on as the Lean linker does
(`symbols_read`, which is the part of `Held` in [ScanHeard](../verification/aeneas/ScanHeard.lean) about symbols, and `bytes_read`).
[ScanHeld](../verification/aeneas/ScanHeld.lean) derives all of `Held` from the claim of stage 79 about the object (`held_of`), and
[ScanLinked](../verification/aeneas/ScanLinked.lean) that the scan of each file of a link ends without an error (`linked_scanned`).

- On every run, the script compares each shared declaration with the one that Aeneas wrote for the entry, and fails if they
  differ. It can't be told to skip that. The proofs are still about what Aeneas made of this Rust.
- `Foreign` in that file has the types that Aeneas gets no definition of. They stay arbitrary. An entry with a model or a
  definition of one of them can't use the file, since the type would mean two things. These would have to change first:
  `gc-mark`, `elf-stack-policy` and `gc-start-stop` define the three types of `bald-section-class`, and `input-parse` defines these and three
  more. `layout-ifunc-aliases`, `layout-dyn`, `layout-dyn-imports`, `reloc`, `layout-bin-merge-dedup` and
  `layout-bin-merge-finish` have models.
- An entry takes all of the declarations that it has. If it leaves one without a definition, the script asks for it: add it to `include`.
- Names stay as they were, also `x.field` and `x.function`. If a module imports two entries that have the same function, `x.function` is
  ambiguous and Lean says so: write the full name. The numbered fields of the entry's own `Foreign` and `Calls` move, so
  its cases need an edit. A name that starts with `_root_.` doesn't find a shared type: write `SharedTypes.…`.
- `scripts/check-crates-aeneas.py --format elf --share bald_x.Type FORK ENTRY` writes a type to the file as this entry has it,
  and brings the others up to date. A type that Aeneas gets no definition of goes into `Foreign` and `units` by hand.
- A change of the file concerns the entries that take one of the changed types, and those whose proofs use them.
  `changed-proofs.py` lists all that could be, and `--compare` finds them.

### Parallel code

Aeneas cannot give Rayon a useful translation: its traits are recursive in a way that Lean
rejects. For an entry with `parallel = true` the script removes the generated declarations of
`bald_par`, `rayon` and `rayon_core`, and [ParModel](../verification/aeneas/ParModel.lean)
defines the ones that proofs have needed. An operation without a model is an unknown name, which
Lean reports. [ParMore](../verification/aeneas/ParMore.lean) has those that few entries need. Only
their translations import it, so a change there leaves the proofs of the other entries alone.

- A `Par` in the model is one way to run the work: where Rayon cuts the items, which candidate it
  sees first, and the same for the work nested in it. A theorem for every `Par` holds for every
  such way. Include a case that evaluates the function, since a theorem about a function that
  always fails can hold for no reason.
- [ParLaws](../verification/aeneas/ParLaws.lean) says when an operation gives the sequential
  result. State what the iterator produces with `Gives`, then use the lemma of the operation that
  ends it.
- A reduction joins the results of neighbouring runs, in a tree of any shape. `reduce_ok` asks
  what makes a result right for a run of items, and a proof that the operator keeps that.
- The stable sorts are `List.mergeSort`. An unstable one leaves the order of equal items open.
  Both need a strict weak order only of the items that are there.
- The catalog entry `resolve-extract-pipeline` has models of `BinaryHeap`, of `entry`, `or_insert` and `pop_first` of `BTreeMap`, and
  of `as_slice` of a vector's iterator. The heap leaves the order of equal items open, and so does its iterator for all items.
  In December 2026 the models of `BinaryHeap` and `BTreeMap`, with the fork's `insert`, gave the same results as Rust for 300 random
  series of 60 operations. Some keys were equal but not identical. For the heap this compared only the keys, since either of two
  equal items may come first. `as_slice` was not compared.
- The catalog entry `pe-extract-queue` has models of `BTreeSet`, of `drain`, `get` and `front` of `VecDeque`, and of `HashSet::remove`. It also has one of a function of
  Bald, `first_places` in `bald-pe-extract-fresh`: many workers write to one table, and `fetch_min` leaves the least number for each name. The model goes through all items in
  order. Rust tests compare the callers with sequential loops, but the proof takes it as given that the atomics do this.
- A closure over `&mut` items returns what it leaves in them. The script turns its `Fn` instance
  into `Writes`, and `for_each` puts each result back in its own place. The same goes for a vector of `&mut` items that `into_iter` consumes
  (`into_iter.lent`), if the caller reads the items afterwards.
- A closure that writes to its items can return a value, too: [ParWrites](../verification/aeneas/ParWrites.lean) has `map` with `reduce`, and
  `filter` with `flat_map_iter` and `collect`. An item that the filter drops stays as it is.
- The model runs a closure on every item, also where Rayon stops early. So it may fail where Rust
  returns, and never the other way round.
- `try_for_each` has a result in the model only if every call succeeds. Rust does not say which
  other items are done when one fails.

[Stream 10](lean-linker-roadmap.md#stream-10-rust-equivalence) lists what this assumes of Rayon and
the compiler. Proofs of these functions show how to use the model:

| Operation | Function | Proof |
| --- | --- | --- |
| `map` and `collect` | `page_hashes` in `bald-macho-sign` | [MachoPageHash](../verification/aeneas/MachoPageHash.lean) |
| `map_par` and `collect` | `rewrite_groups` in `bald-input-decompress` | [ContentsReturns](../verification/aeneas/ContentsReturns.lean) |
| `chunks_mut`, `zip` and `for_each` | `par_copy` in `bald-output-dyn-symbols` | [DynSymbolsCopy](../verification/aeneas/DynSymbolsCopy.lean) |
| `zip` of two or three `&mut` iterators, `enumerate` and `for_each` | `hinted_chunks` in `bald-input-section-classify` | [ClassChunks](../verification/aeneas/ClassChunks.lean), [ClassReturns](../verification/aeneas/ClassReturns.lean) |
| `chunks_mut`, `zip` and `try_for_each` | `write` in `bald-eh-frame-hdr` | [FrameHeader](../verification/aeneas/FrameHeader.lean) |
| `chunks`, `zip` and `all` | `same` in `bald-pe-incr-selection` | [ImageSame](../verification/aeneas/ImageSame.lean) |
| `chain`, `copied` and `collect_into_vec` | `permute` in `bald-layout-dyn-gnu-order` | [ExportRows](../verification/aeneas/ExportRows.lean) |
| `unzip` | `focus` in `bald-resolve-demand-state` | [FocusLibraries](../verification/aeneas/FocusLibraries.lean) |
| `reduce` | `defined_types` in `bald-resolve-dso-types` | [DefinedTypes](../verification/aeneas/DefinedTypes.lean) |
| Stable sort | `build_reloc` in `bald-pe-write-reloc` | [BaseSort](../verification/aeneas/BaseSort.lean) |
| Unstable sort | `header` in `bald-elf-replace-eh` | [EhHeaderSort](../verification/aeneas/EhHeaderSort.lean) |
| `enumerate` over `&mut` slices that `into_iter` consumes, and `for_each` | `fill` in `bald-string-tail` | [EndShareLines](../verification/aeneas/EndShareLines.lean) |
| `any` with `enumerate` and `with_min_len` | `validate_jobs` in `bald-output-content-validate` | [ContentRanges](../verification/aeneas/ContentRanges.lean) |
| `join` whose second job writes to what its closure captures by `&mut` | `gc_drain` in `bald-gc-mark` | [DrainedGroups](../verification/aeneas/DrainedGroups.lean) |
| `extend` with `enumerate` and `filter_map` | `append_link_order_edges` in `bald-gc-unwind` | [DrainedGroups](../verification/aeneas/DrainedGroups.lean) |
| `zip` of a `&mut` iterator, `enumerate`, `map` and `reduce` | `sweep_pre` in `bald-gc-state` | [SweptFiles](../verification/aeneas/SweptFiles.lean) |
| `zip` with a `&mut` iterator, `enumerate`, `filter`, `flat_map_iter` and `collect` | `sweep_link_order` in `bald-gc-state` | [SweptFiles](../verification/aeneas/SweptFiles.lean) |
| `join` | `join` in `bald-join` | [PhaseJoin](../verification/aeneas/PhaseJoin.lean) |
| `install_in` | `on_drain_pool` in `bald-resolve-extract-speculate` | [DrainPool](../verification/aeneas/DrainPool.lean) |
| `enumerate`, `filter_map`, `map`, `collect` and `install_in` | `speculate` in `bald-resolve-extract-speculate`, where a segment of references claims its members | [SpeculateRun](../verification/aeneas/SpeculateRun.lean) |
| `flat_map_iter`, `fold`, `reduce` and `for_each` over pairs of lists | `drop_defined_earlier` in `bald-resolve-extract-speculate` | [DropDefined](../verification/aeneas/DropDefined.lean), [DropKept](../verification/aeneas/DropKept.lean) |
| `install_in` and an append of ordered runs | `append_runs` in `bald-parallel-write` | [AppendRuns](../verification/aeneas/AppendRuns.lean) |
| `scope` | `chase` in `bald-gc-closure` | [Chase](../verification/aeneas/Chase.lean), [Drain](../verification/aeneas/Drain.lean) |
| `scope` whose jobs spawn others, with atomic marks | `visit` and `expand` in `bald-pe-section-gc` | [PeWalkRun](../verification/aeneas/PeWalkRun.lean) |
| Atomic bit set | `Live::mark`, `mark_from` and `get` in `bald-gc-state` | [LiveMark](../verification/aeneas/LiveMark.lean), [GcExpand](../verification/aeneas/GcExpand.lean) |

`map` and `collect` over a `zip` of two `&mut` iterators, with a closure that captures a slice of structs with borrows, ends in an
internal error of Aeneas (`SymbolicToPureValues.ml:603`). `for_each` works if the closure writes its result through a third iterator, as in
`hinted_chunks`.

The other sorts share the definitions of these two. [ParFold](../verification/aeneas/ParFold.lean) has the lemmas for `flat_map_iter`, `fold` and
`collect` into a set. `ParLaws` also has lemmas for `filter`,
`filter_map`, `find_first` and `find_any`, which no translated function uses yet.
`count`, `find_map_first`, `try_for_each`, `extend` and `windows` have a model but no lemma.

Aeneas rejects the signatures of `scope` and `Scope::spawn`, whose lifetimes are higher-ranked.
Keep the body of a spawned job in a function that takes what it spawns with as a closure, like
`chase`, and prove that function. The GC drain has these parts:

- [Chase](../verification/aeneas/Chase.lean): one worker expands or hands over every section it is given.
- [GcExpand](../verification/aeneas/GcExpand.lean): what `expand_batch` asks for a section: the targets of
  its edges and the next member of its COMDAT group, in order. `turn` is about one edge, so it holds
  whatever other threads mark between two edges.
- [LiveMark](../verification/aeneas/LiveMark.lean): exactly one of the calls that mark a section wins. It
  holds for any values that [relaxed atomics](lean-linker-roadmap.md#stream-10-rust-equivalence) allow. A
  shared word is a pair in the model: what a load sees, and what each read-modify-write would find.
- [Drain](../verification/aeneas/Drain.lean): such workers, in any interleaving of their steps, mark
  exactly what the roots reach.

No theorem says that the shipped `drain_pre` takes the steps of `Drain`, because `go` spawns itself through `scope`.

[Live sections](link-reference.md#live-sections) lists the proofs about the tables that the drain reads.

These have no model, since no proof has needed them:

- `bridge`, `map_init`, `chunk_by_mut` and the exact chunks.
- `join_context`, `broadcast`, `scope_fifo` and `spawn`. A job that outlives its caller has no
  result to state.
- `yield_now` and `yield_local`, which run unrelated work.
- The locks and `Once` cells of `bald-par`. Aeneas does not show what they hold.

These parallel functions do not translate: `has_version`, `matches_parts`, `alongside_image` and
`group` in `bald-stable-buckets`, whose closures keep or receive borrows, and `bald_join::ordered`, which is
an internal error of Aeneas. A function of another crate used directly as a closure, such as `.reduce(|| 0, u64::saturating_add)`, gives a
type that Lean cannot parse. Write `|a, b| a.saturating_add(b)`.

### Rust that Aeneas rejects

[What the fork can't translate yet](aeneas-gaps.md) lists the functions that sessions reported, with small programs.

Streams 75 and 76 fixed what they could in the fork, with a small Rust test for each fix.

To move the pin, first translate every catalog crate with the old and the new Aeneas and compare
the Lean. Proofs of a crate whose translation is the same still hold, unless the Lean library
changed. Run the crates that differ, and `check-aeneas.sh` with `--control`, `--cli` and `--reference`, `check-relr-aeneas.sh` and
`check-simd-aeneas.sh`.

Lean can't notice a translation that is wrong but has the right type. So before each move, also run the fork's
`tests/random_borrows.py` (on `lean-fixes`) with `AENEAS_EXE` set to the new Aeneas and seeds that nobody used, for about an hour.
It generates Rust functions that write through mutable borrows, runs them, and compares the results with those of the evaluated
translations. For the pin 4cd36cba, 1,366 programs with nested tables gave equal results, 690 were rejected and none differed. The test
finds the [swapped values](#swapped-values-after-a-loop) in a version without that fix. It covers slices, tables, structs, closures, traits and
loops, but not `dyn` or parallel iterators.

**Fixed in the fork:**

- **Memory.** Charon copies the code after a nested condition into each arm, which used more than
  15 GB for `resolve_general`, `bin_core` and `apply_relocations`. With `--no-code-duplication`
  it emits jumps, and the fork turns those into flags or shared code. Each function then
  takes under a minute and 350 MB. Use `--labels` with `--try`, or `labels = true` in a catalog entry.
  It is an option because it changes the generated Lean, which existing proofs depend on.
- **Typed indices.** `outsecs[id]` translates with `labels`. Without it, the runner still
  excludes those `Index` impls.
- **Function pointers** that take and return values or shared borrows, as fields and arguments.
- **`dyn` traits** behind shared references and boxes.
- **Pointer addresses.** `ptr.addr()` and `ptr as usize` translate to an opaque number, so a proof
  needs a hypothesis for any fact about it, such as two addresses being different.
- **`bald-gc-closure::expand_pre` and `Chunks::push`** translate as they are, and Lean accepts the result.
- **The whole `Layout`** translates, though its `placements` hold mutable borrows. Two uses of a shared `&Layout`
  fail with "Mutable borrows inside shared borrows": a loop or closure that captures it, and a join of branches that borrow from it.
  Give the loop or the branches the slices they need, as `bald-output-header-layout` does.
- **Mutable borrows and early exits.** These work since the pin 3f1ae8db: `&mut []`; a `?` that leaves a loop
  over `&mut rows` and drops `rows`; a `?` in a function whose result holds a mutable borrow; a loop that keeps a
  structure with a shared and a mutable borrow; and a generic function that returns `&mut [T]` for a `T` with borrows.
- **Joins of nested shared borrows.** These work since the pin 6cd9c977: a loop or branch that keeps a value borrowed from inside
  another shared borrow, such as `files[file].sections[section].size` in a loop; a loop that pushes borrowed names into a vector; one
  that updates a structure with shared borrows behind `&mut`; and `&mut [T]` for a `T` with borrows as an argument.
- **Elements that are matched.** These work since the pin 4cd36cba: `match rows[i] { Some(x) => .. }`, also with a guard and for arrays,
  and slice patterns that look into an enum, such as `let [E::A(x), rest @ ..] = rows else { .. }`. Charon indexes again for each use of
  `rows[i]`; the fork reuses the matched element if nothing in between can change the slice or the index.
- **Constructors as functions and `zip`.** These work since the same pin: `x.map(Some)`, `x.map(Ok)`, `x.map(Err)` and
  `rows.iter_mut().zip(other)`, where the items of `other` hold no mutable borrow.
- **Loops in a row** over a structure with several `&mut` fields, such as `replay` in `bald-gc-pre`, work since the same pin.
- **Closures that capture closures** by mutable borrow, and generic functions that get a closure by value and only call it, work since
  the same pin.
- **Swapped results of a loop**, which Lean accepted: [see below](#swapped-values-after-a-loop).
- **A wrong translation.** After a loop over `iter_mut()`, an `if` made Aeneas drop the
  iterator's final value. Lean rejected the result as ill-typed.
- **Methods that return `impl Fn`**, such as those of `bald_par::ParIteratorExt`, on a type that is known at the call (fork commit b28a7185).
  If the crate that declares the method is not the translated one, list the method in `include`: without its body Charon keeps a trait bound
  on the closure type, and Aeneas then rejects the two as mutually recursive.
- **Many conditions with `continue` or `?` in one loop**, with `labels`, and **a type that holds a `&'static [u8]`**, read through a
  shared borrow in a nested loop (fork commit 66213d81).
- **Since the pin 4cd36cba:**
  - Vectors of mutable borrows in one function: `Vec<&mut [T]>` or a vector of structs with such a field, with `push`, `pop`,
    `mem::take` and a `for` loop that takes the vector. A tuple with a `&mut` field is still ill-typed, so use a struct.
  - `vec![..]` of shared borrows, `Option::as_deref_mut`, and `LazyCell` with a closure that changes no captured variable.
  - Loops and branches that replace shared borrows inside a slice, a vector or a struct behind `&mut`, such as `data[k] = f`.
  - Loops that keep shared borrows from inside other shared borrows: references to elements that hold borrows, or what a method
    such as `fn at(&self, i: usize) -> &'l [u8]` returns.
  - A `return` from a loop over a vector whose elements hold shared borrows.
  - A local closure that changes captured variables, called in a loop, also with `?` or an early `return` in the loop.
  - A `flat_map` closure that returns an iterator with another closure in it.
  - A field called `rec` or `mk`.
  - A closure that captures or returns borrows, as a `&dyn Fn`.
- **Since the pin e52ed488:**
  - Two loops over `iter_mut()` in a row of which the second one can `break`, and a loop that leaves before it has used its second iterator.
  - `Option::into_iter().flatten()`, and `for_each_par` over a `&mut [&mut [T]]`.
  - `HashMap::contains_key`. For `insert`, an entry needs a model of its own, as `fast-relink-cache` has.
  - `chunks_mut` and `chunks_exact_mut`.
  - `zip` and `enumerate` over several iterators with mutable borrows, such as `jobs.chunks(n).zip(gaps.chunks_mut(n)).enumerate()`, in `for` loops,
    `while let` loops and `for_each`, also if the loop returns early. The sides can be slices and ranges, but not iterators with closures.
  - A loop after which a mutable borrow is still alive that nothing uses, with a later loop that changes the same data. For example, the first loop takes
    items from a second `iter_mut()` by hand.
  - An inner loop with several exits that changes an item of the loop around it.
  - A loop inside a loop over structures that contain borrows, as in `for shard in shards { for &size in shard.sizes.iter() { ... return ... } }`.
  - `iter.map(closure).collect()` into a vector if the closure changes captured variables that are used afterwards, or returns mutable borrows,
    such as the pieces that `split_at_mut` cuts from a slice.
  - Closures that change captured variables, passed to functions that take `impl FnOnce` or `&mut dyn FnMut`, that pass `&mut f` on to an
    `impl FnMut` parameter, or that give the closure `&mut` arguments. The fork inlines these calls, so the caller contains the function's code.
    A recursive function, or one without a body in the translation, is not inlined.
  - A closure that captures another closure which is also used later.
  - A structure with `&mut` fields that implements a trait, passed as `&mut S` to a function that is generic over the trait, such as `Writers` for `Sink`
    in `bald-gc-pre`. The methods may write through the fields, but not replace a borrow in them. The trait must not have parent traits.
  - `as_deref_mut` on an `Option<&mut T>` that the function owns, such as an optional output. An `&mut Option<&mut T>` parameter is still rejected.
  - `%` and `/` in an assignment whose index needs its own calculation, such as `c[c.len() - 1] = x % 7`.
  - A structure with `&mut` fields, passed as `&S` to functions that only read it, such as `defined_markers` in section GC.
  - Loops that read the fields of a structure of slices behind `&`, such as `check_all_deferred`, and `rows.sort_by_key(..)` on a vector of borrows
    before a loop over it.
  - A closure or an `if` that tests a captured `Option<&T>` twice, such as `script.is_some() && script.is_some_and(..)` in `build_load_segments`.
  - `matches!(self.0, Mode::Inactive)` for an enum whose other variants hold borrows.
  - `unwrap`, `expect`, `unwrap_or`, `or` and `map_or` on an `Option<&mut T>`, also `is_some_and` and `is_none_or` with a closure that writes, and `expect`,
    `ok` and `is_ok_and` on a `Result<&mut T, E>`. The models have names such as `core.option.Option.unwrap_mut`. `unwrap_or_else` is still missing.
  - Casts between characters and integers, and loops inside loops over an array of constant strings.
- **Since the pin e2526a50:**
  - An option of a shared borrow, such as `Option<&[T]>` or an option of a structure with borrows, that several branches look into before the
    code after them uses it again, such as `diagnose_undefined`.
  - A statement after an inner loop that uses up a value and can leave, such as `v.push(f(x)?)`.
  - `*m.entry((name, k)).or_insert(v)` in only one branch, where `name` is a shared borrow. `or_insert_with` with a closure that changes a
    captured variable, and `match` on the entry, translate but don't type-check in Lean.
  - `Iterator::try_for_each` with a closure that returns `Option<()>`, `Result<(), E>` or `ControlFlow<B, ()>`. It becomes a loop, so it needs no `exclude`,
    and the closure may change captured variables and contain loops with `return` or `?`. An iterator of your own must not have its own `try_fold` or
    `try_for_each`. The method of `bald_par` with this name still has its model.
  - `r = 'a: loop { .. loop { .. break 'a Err(x); .. } .. }`, where only some ways out of the inner loop give `r` a value.
- **Since the pin eee0d719:**
  - Closures that write to what they capture, in `any`, `all`, `find` and `find_map`, in `filter`, `filter_map` and `map` (in a `for` loop, before one of
    these methods, or before `collect` into a vector), and in `HashMap`'s `entry(k).or_insert_with(..)`.
    The captured values must be borrows, so `move` with a counter inside doesn't count.
  - `Vec::retain` and `retain_mut` with closures that write to what they capture, if the caller reads it later. Other calls of `retain` stay as they are.
  - `match` on the entry of a `HashMap`, with `e.into_mut()` and `e.insert(v)`.
  - Closures that index twice, such as `|x| *x = t[0][1]`, in `for_each`.
  - `break 'a Some(t[i])` out of an inner loop, where `i` belongs to the loop around it.
  - Not yet: `from_fn`, `sort_by_key` and `Option::get_or_insert_with` with such closures, and an inner loop which both returns
    and gives a value to a `break 'a`.
  - A structure of which only one branch moves a field out: `if a { v.extend(w.rows) } for s in w.slots { .. }`.
  - A callback that writes to its arguments: also a named function (`each(xs, clear)`), several arguments (`impl Fn(&mut [u8], &[u8])`),
    and a borrow inside a structure (`impl FnOnce(Region<'a>) -> Filled<'a>`). The function that receives it is inlined, so it must not be recursive.
  - Two named functions with the same signature, both used as values. Their Lean names clashed; now they contain the name of the function.
  - Now an error: a function that stays generic and calls `f: impl Fn(&mut A) -> (B, A)`. It got a **wrong** translation that Lean
    accepted, with the second component of the result as the updated argument. No closure could be passed to it in Lean. The pins up to
    e2526a50 had this fault. All 314 entries translated the same without it, so none was affected.
  - Large functions with `labels = true` whose conditions have many `&&`, `||` and `?`. Aeneas didn't finish them, or reported
    "There should be no bottoms in the value".
  - Several `matches!` with byte strings in one condition, without `labels`: "Unsupported operation: &raw const .. with_metadata".
- **Since the pin 189389ad:**
  - Closures that read the rows of a table which the function also writes, such as `rows.iter().map(|row| row.len())` with `rows: &mut [&mut [T]]`.
    Until then, "Unreachable" in the function: write a `for` loop. A function that gets the table must be in `include`, as one that Aeneas can't see
    could swap rows.
  - A closure in a variable, as in `let f = |x| ..; xs.iter_mut().for_each(f)`, if it is used once.
  - Loops over elements with borrowed fields, as in `&mut [Hit<'_>]` with `hit.name.iter().position(..)`.
  - Statics and constants with borrows inside, such as `[(&[u8], u32); 3]` or `&[&[u8]]`, also when a loop reads them. `for name in NAMES` by value
    is still an error: write `&NAMES`.
  - Functions of another crate: closures that write to what they capture, `*n += 1`, `self.words[i] |= x`, `rows[i][j].offset = x` with
    `rows: &mut [&mut [T]]`, and moves out of a `Box`. Until then, "Could not read a borrow" or "Can't copy a mutable borrow", only when
    another crate's entry includes the function. Of the fork's 310 test files, 23 failed when translated like a dependency. Now 5 do, among them those with
    `vec![..]`.
  - `fold` and `position` with a closure that writes to what it captures or to the elements.
  - Constant tables of byte strings: Lean's time grew exponentially with their length, and 16 names took 30 seconds. Now 94 take 9.
- **`map_or`, `is_some_and`, `is_none_or`, `unwrap_or_else`, `or_else`, `ok_or_else`, `filter` or `map_err` with a closure that changes a captured variable:** include the function,
  for example `core::option::_::map_or` or `core::result::_::map_err`. Then its own Rust body is translated instead of our model, which can't return the changed variable.
- **`Vec::new` as a value,** as in `resize_with(n, Vec::new)`: write `|| Vec::new()`. The code is the same.
- **A function that looks up borrowed rows in several branches one after the other** ("Nested borrows are not supported yet"), such as a long `match` over the
  kind of a relocation. Move each step into a small function that returns a number or a `bool`. Then no branch keeps a borrow (`bald-wasm-patch`).
- **`let done = a && b; if done { return .. }`** instead of `if a && b { return .. }` in such a function: the translation then has the rest of it once, not
  once for each condition.
- **A callback that writes to its argument,** as in `write: impl Fn(Ref, &mut [u8]) -> Result<()>` ("call of a callback which writes to its arguments"), if the function
  can't be inlined. Take a trait with that method instead. It is as fast, and the proof can leave the method open (`Bodies` in `bald-wasm-image-code`).
- **`remaining = rest` in a loop that returns early with `?` and cuts `&mut` parts** ("Internal error"). First find the sizes in a loop without borrows. Then cut the
  parts with `sizes.iter().map(|&size| { let (part, tail) = std::mem::take(&mut rest).split_at_mut(size); rest = tail; part }).collect()`.
- **Workers that consume a list of `&mut` parts:** make each a structure with the borrow, not a tuple, and use `par.into_iter(parts).map(..).collect()`.
  `zip` of such a list with others has no model.
- **A closure for `install_in` that writes through a captured `&mut`** loses the change in the model, which then doesn't compile. Move the vector in and return it.
- **`context` on an option of a `&mut` borrow** has no model that gives it back. Write `let Some(x) = .. else { bail!(..) }`.
- **A function that returns borrows of its arguments, called in a loop that adds them to a list** ("Unreachable" in `InterpAbs.ml`). Write its body in the loop
  (`patched` in `bald-wasm-image-data`). Opaque functions of other crates may still return borrows there.
- **`ExactSizeIterator::len`** has no model. Pass the number.
- **Roots in another crate** are translated from optimized MIR, where moves out of tuples can fail. Give each crate its own entry.
- **Private types named `Slice`, `Vec` or `Result`** clash with the library's in the generated Lean. Rename them.
- **`extend` of a vector of mutable borrows,** as in `v.extend(a.chunks_mut(2))`: write `for r in a.chunks_mut(2) { v.push(r) }`.

**Before the pin moves,** translate the catalog, `--reference` and `--control` with the old and the new fork. `scripts/compare-aeneas.sh` makes a
directory that these checks accept in place of the fork, and lists the Lean files that differ. Only the proofs of those can break.

**Functions that waited for a fix** and what helped, tried with e52ed488. "Translates" means that Aeneas reports no error: the proofs may
still need models.

| Function | What blocked it | What to do |
|---|---|---|
| `write_eh_frame` (88, 127) | The structure above. Loops and shared branches while `out: &mut ImageMut<'_>`, a borrow inside a borrow, was lent. Opaque `ImageMut` and `SharedMut` | Three cuts, at the records, the search table and its 64-bit form, each with a plain `&mut [u8]` or `out` alone. Include both types |
| `classify` of `bald-layout-dyn-imports` (123), `hinted_chunks` (79) | `map_par`, whose closure belongs to the trait | Include `bald_par::ParIteratorExt::map_par` |
| `diagnose_undefined` | An option of a borrow that two branches expand differently | Translates since e2526a50 |
| `settle_in_scan_order` | `let DrainState { chosen, .. } = &mut state` makes borrows of borrows. Then `&mut Chosen<'link>` in a loop | Take `state` apart by value. A loop may pass on a parameter `chosen: &mut Chosen<'link>`, but not keep a reborrow of it in a variable that changes |
| `layout` of `bald-layout-builtin-segments` (125) | 600 lines with many conditions and `?`: it never left Aeneas's first passes | With 9c3faf0c it does, but isn't finished after 50 minutes. Cut it into functions. `in_ld_relro` translates |
| `bin_impl` (83) | A structure with nested `&mut` for the closure `assign`, passed as `&mut dyn FnMut` | `assign` alone translates since e2526a50. The rest is open |

[Why these keep the meaning](#why-changes-to-the-fork-keep-the-meaning) of the program is explained below.

**Closures** can keep, receive and return borrows, including the tasks of a `bald-par` scope and
allocations in an arena. The fork's
[examples](https://github.com/kevinheavey/aeneas/blob/lean-fixes/tests/src/closure_borrows.rs)
cover the supported shapes. A function of your own that takes `impl FnMut` or `&mut impl FnMut`
gives the final state of the closure back if it only calls the closure, so the function can have its own theorem.
Its callers may pass closures that change captured variables. Four limits remain:

- A closure that returns a mutable borrow of its argument works with `Option::map` and
  `and_then`. With another generic function the generated Lean usually does not type-check.
- In a function that is generic over `F: Fn`, a closure must not return an iterator that holds
  another closure. Charon then keeps `FnOnce::Output` as an associated type, which Aeneas
  rejects ("could not find … Output"). Pass `&f` itself to `map`, as `group` in
  `bald-stable-buckets` does.
- A function with `'a: 'b` which turns an `&'a mut` borrow into an `&'b mut` one is rejected.
  Use one lifetime.
- A closure that changes what it captures works with `Option::map`, `Option::and_then` and
  `bool::then`. With `is_some_and`, `is_none_or`, `map_or`, `filter` or `unwrap_or_else`, the generated Lean does not
  type-check (mostly "expected a product type"). Write a `match`, or return the values and
  let the caller store them.

**Borrows as the elements of a mutable slice.** A function that gets `&mut [&mut [T]]` or `&mut Vec<&mut [T]>` and only writes through the
inner borrows translates, also in loops, with `iter_mut`, `get_mut` and `?`, and in a dependency:

```rust
pub fn store(rows: &mut [&mut [u32]], places: &[(usize, usize)]) {
    for &(file, at) in places { rows[file][at] = 1; }
}
```

In Lean `rows` is a `Slice (Slice U32)`, and `store` returns the new one. `src/OwnNestedBorrows.ml` in the fork does this by treating
the table as if it owned its rows (`&mut [[u32]]`). That means the same, for these reasons:

- Rust doesn't let a function move an inner borrow out of a borrowed table, and the pass gives up on a function that swaps, replaces,
  takes or stores one, or that passes the table to a function which might. So each place in the table holds the same borrow at the end
  as at the start, and only the values behind the borrows can have changed.
- The rows are mutable borrows, so no two of them overlap, and nothing else can reach them during the call.

The table may also be the `Self` type of a trait, such as `Rows for [&mut [Placement]]` in `bald-layout-bin-order`, and a generic
function may get it as `R: Rows + ?Sized`: since `R` is unsized, such a function can only change the table through the trait. A closure
that gets rows, as in `rows.iter_mut().for_each(|row| ..)` or `par.iter_mut(rows).zip(..).for_each(..)`, becomes one on the rows
themselves. In both cases every use of the implementation or closure has to be in a function that owns its table in this way.

Calls into the standard library need an entry in the list `keeps_places` of that file: add a function only if it can't move the elements.
`tests/lean_control/moved_borrows.rs` has a function for each forbidden case, and all of them have to be rejected.
`tests/lean_control/written_values.rs` runs functions that write through borrows and compares the result with the evaluated
translation. Add each new form there.

A function that is opaque might move the rows, so each of its callers fails with "Unreachable". Translate its body too, as for `append_tail` in
`finish_merge_dedup`, or let it take the table by value.

Still rejected: a function that makes the table itself, for example a local array of `&mut` slices or a `Vec` filled with them, and a
closure that captures the table. For those, write through a private trait:

```rust
trait Rows { fn put(&mut self, file: usize, at: usize); }
fn walk<R: Rows + ?Sized>(rows: &mut R, places: &[(usize, usize)]) {
    for &(file, at) in places { rows.put(file, at); }
}
```

`walk` translates, and a theorem about it can state what `put` does as a law. The implementation for `[&mut [u32]]` stays outside.

A method that returns part of a slice which its struct borrows (`&mut self.items[..i]` with `items: &'a mut [T]`) is rejected too.

`group` translates since the pin 3f1ae8db, but Lean rejects the result: the generated closure
over `impl Fn(&T) -> usize` has the parameters of its type in the wrong places.

**Rewrites.** Aeneas translates each of these and Lean accepts the result, on a small program with
the same shape. The first two were also tried on a copy of the function itself.
Use one only where stream 157 has found that the fork can't reasonably learn the construct. Otherwise
[fix the fork](lean-linker-roadmap.md#streams-75-to-95-prove-an-elf-link) and leave Bald's code as it is.

| Rust that fails | Functions | Write instead |
| --- | --- | --- |
| A branch after a condition that calls a function with a structure of borrows, such as `Resolution` | `outcome` in `bald-layout-dyn-imports` | End the function after the call, and put what follows into a function of its own. The second branch was the one that failed |
| A closure that changes a captured vector, as an argument of `or_insert_with` | `sparse_imports` | `or_insert` with a value that shows that the entry is new. Aeneas succeeds on the closure, but the Lean is ill-typed |
| `map_or` with a closure that assigns to a captured variable | The loop for placed sections | A `match` |
| `entries.iter().zip(symbols).enumerate()` with an `if` in the loop, where `entries` holds borrows | `Batch::write` | A loop over positions, with the two `if`s in inline helper functions |
| A loop that carries a slice or element taken from inside another shared slice | `resolve_phase1`, `record_and_dedup`, `dedup_comdats` and its `Lookahead` | Carry an index and read the element where it is used |
| A loop over structs with a `&'static` borrow deep inside ("Cannot split a shared loan containing nested borrows", "Could not match the contexts") | `files_operations` over `PatchFile`, whose `InputBytes` can be `Lent(&'static [u8])` | No change to the Rust: name the type that holds the borrow under `opaque`, and in no `include` |
| A loop that pushes elements with borrows from a slice into a vector | `drain`, `dedup_comdats` | Push positions, or take the vector by value and move its elements |
| A mutable loop over structs that have `&mut` fields | `bin_core` over `file_bins` | Own the data in the struct |
| A closure that only calls a method on a captured `&mut &mut T` | Argument parsers | Pass the value itself |
| An associated type with a lifetime, if it has a trait bound (`type Routes<'a>: Lookup`) or its value holds a mutable borrow. Others translate, such as `RelocScan::Section` | `bald-veneer-routes`, `Backend` | A lifetime on the trait: `trait Backend<'a> { type Routes: Lookup; }` |
| Recursion through a closure | `drain_pre::go` | A plain recursive function or a loop over chunks. Where the closure spawns parallel work, keep `go` opaque and prove one step |
| One lifetime for a `&mut` and for the borrows behind it, as in `rows: &'l mut [MaybeUninit<Row<'l>>]` ("Unreachable") | Tables that a function fills. A struct that has both, such as the input of `bald_wasm_image_sections::emit` | Two lifetimes: `rows: &'t mut [MaybeUninit<Row<'l>>]`. Take what is written as an argument of its own |
| A foreign type with a lifetime, such as `ImageMut<'_>`, whose method returns `&mut` ("Unreachable" in every caller). Aeneas has to assume that a type without a definition stores `&'a mut` | `clear_header_tail` | Nothing: put the type, and the types of its fields, in `include`. Its methods can stay opaque |
| Reading `self.b` while a value from a `match` still borrows `self.a` mutably ("Can not apply a projection to the ⊥ value") | `GotTable::add` | Read it before the `match`: `let b = self.b;` |
| A borrowed closure that itself borrows mutably, passed on to a function that takes `&mut impl FnMut`. The caller expects a function that the callee does not return | `split` in `bald-layout-bin-merge-scan` | Pass the outer callback on, and share a helper that does the closure's work |
| A closure that returns a borrow from an arena | `LinkStorage::with_arena` | A method of the storage |
| A branch that assigns two variables of an iterator struct | `InOrder::next` | A helper function that returns both |
| A function pointer with `&mut` parameters | None of the 22 | Take and return the value |
| A function pointer that returns a borrow | None of the 22 | A generic `F: Fn(&T) -> &U` |
| A loop with two parameters that share one named lifetime | `walk_shard` in `bald-resolve-comdat` | Elide the lifetimes |
| An `Option<&[T]>` matched in a loop | `file_mask` | A helper function that gets the slice and the index |
| A `match` arm that calls a method on an element of a slice ("Nested borrows") | `resolve_symbol` in `bald-resolve-walk` | A helper function |
| An `if` that stores a borrowed value in a struct behind `&mut`, with code after it ("Nested borrows") | `Cache::resolve` in `bald-output-apply-merge` | Return from each branch |
| `let Some(x) = rows[i] else`: the value is read by one index and its content by another ("Not allowed to expand enumerations") | `multi_names_at` in `bald-resolve-extract-chosen` | `let Some(&Some(x)) = rows.get(i) else` |
| A trait implementor that replaces a `&mut` borrow in one of its fields (ill-typed). Without that it works with `lean-fixes` | The recorder in `bald-resolve-extract-drain` | Pass what it changes as arguments of the method |
| A tuple parameter with both `&mut` and `&` borrows of one lifetime | `serial_step` | Separate parameters |
| A loop that passes on `&mut` to a struct of borrows and also changes what its fields borrow | `drain_with_threshold` | Pass the struct by value and build it from the same borrows each time. Give a shared borrow in it a lifetime of its own |

Small programs with the shapes of these rows translate with the fork's branch `lean-fixes`: `zip` with `enumerate` over borrows, `iter_mut().zip(..)`, a carried
slice, pushed elements, `InOrder::next`, `walk_shard`, `file_mask`, `resolve_symbol` and `Cache::resolve`. Try the original code before you rewrite it.
A long condition in an `if` can copy the rest of the function into each of its branches. Give the condition a name with `let` first:
that took `classify_executable` from 3,900 lines of Lean to 150. Error texts belong into `#[cold]` functions for the same reason.
"Cannot destructure a projected shared borrow" is the error for the two rows about loops.
Compile the generated Lean before you rely on a rewrite: Aeneas can succeed and give an ill-typed
result, for example for a generic function that receives a closure with a mutable capture.
A closure that runs for each element, such as the body of a parallel loop, is easier to prove
as a named function. `#[inline(always)]` keeps the machine code.
If a loop uses types that hold several borrows, atomics or `unsafe` code, make it generic over a
small trait instead of naming the types in `opaque`. Aeneas passes the trait as a record of
functions, so a theorem can state the laws that it needs and hold for every implementation
(`walk_shard` in `bald-resolve-walk`). The error for such types was "Could not match the contexts".

### Swapped values after a loop

Before the pin 4cd36cba, and in upstream Aeneas since October 2025, a wrong translation could pass Lean. If a loop updates two `&mut`
places of the same type and its function also uses a plain value from the loop, such as a count, the two final values could be swapped:

```rust
fn fill(a: &mut [u64], d: &mut [u64]) -> usize {
    let (mut n, mut ds) = (0, d.iter_mut());
    for a in a.iter_mut() {
        let Some(d) = ds.next() else { break };
        (*a, *d, n) = (1, 2, n + 1);
    }
    n // in the Lean code, `a` gets the contents of `d`, and `d` those of `a`
}
```

The pass that simplifies the outputs of a loop put them in one order inside the loop and in another one after it. Fork commit 4083f1ab
builds both lists in the same order. No proof about a catalog crate was affected: all 303 entries of 24 December translate the same with
6cd9c977 and with 6cd9c977 plus this fix. `tests/lean_control/written_values.rs` in the fork runs functions that write through borrows in Rust, evaluates their
translations, and compares. Add a case there with each change that concerns mutable borrows.

### Why changes to the fork keep the meaning

Our proofs trust the fork. Each change is listed with its argument and its tests in the fork's `tests/src`.
A test marked `known-failure` must still be rejected.

- **Hidden associated types** (`hidden_assoc_types.rs`). Rust gives a method that returns `impl Fn` an associated type. Charon
  replaces it by its value where the implementation is known. If no declaration of the crate mentions the type any more, it is an
  unused field of the trait, and the fork removes it. One use, for example in a function that is generic over the trait
  (`hidden_assoc_types_generic.rs`), keeps it and so the error.
- **Labels in loops** (`loop_label_arms.rs`, `loop_short_circuit.rs`). A flag says whether a path left the label. If all arms of a
  `match` but one leave, the code after it runs exactly when that arm was taken, so it moves into the arm. No code is copied or
  reordered. A flag gets a value on paths that never read it, and a value of a `Copy` type is remembered longer, which only
  matters for joining paths. The Lean code gave the results of the Rust code on 900 random inputs.
- **Labels in large functions** (`labels_with_joins.rs`). Paths join after each branching here, and a variable needs a value on all of them. So the fork
  gives a scalar, an option or the return value an initial value. rustc only accepts a function if each read comes after an assignment,
  so nothing ever reads that value. It also ignores the end of a lifetime inside the label, which does nothing at run time:
  drops are separate statements. The Lean code gave the results of the Rust code for 1,000 calls.
- **Byte strings as patterns** (`slice_patterns_twice.rs`). The fork replaces the comparison of two raw pointers by one of the slices they come from.
  If Charon copied the code, each copy has its own assignments of the pointers. The fork checks that nothing else uses them.
- **Values that borrow from `'static`** (`loop_static_borrows.rs`). A join copies the value inside a shared loan. That is safe if
  all of its borrows are shared and `'static`, since these never end and give nothing back. Other lifetimes and `&'static mut` are
  still rejected.
- **Vectors of mutable borrows** (`borrowed_elements.rs`). When the borrows end, the final elements go back to where they were
  borrowed. Aeneas composes this from one function for each library call, and the type of the call does not say what it does. So
  `push`, `pop`, `into_iter`, `next` and `mem::take` have a second model for such elements, in `BorrowedElements.lean`, with
  theorems about what goes where. The fork uses it only if the element type holds a mutable borrow. For every other library
  function the model lacks the second function, and Lean rejects the call. Cutting a buffer into pieces and writing through them
  gave the results of the Rust code on 300 random inputs.
- **Temporaries** (`branch_temporaries.rs`). A nameless reference that a block assigns before any other use is dead after its last
  use there. The fork ends it at that point, and gives it one name for each such block.
- **`vec![..]` of borrows** (`vec_of_borrows.rs`). The conversion from an array to a slice keeps the borrows. The fork records that
  as it does for a copy. That is only right for shared borrows, so mutable ones are rejected (`vec_of_mut_borrows.rs`).
- **Forgotten shared borrows** (`replaced_elements.rs`, `join_replaced_borrows.rs`, `borrows_inside_borrows.rs`,
  `early_return_borrows.rs`). Where paths join, Aeneas sometimes can't express from where a shared borrow comes, and the fork forgets
  it. What a shared borrow points to can't change, and ending it gives nothing back, so the Lean code has no trace of it. Only
  Aeneas's own check that the borrow is still valid is lost, and rustc has made that check. With mutable borrows inside, the same
  programs are still rejected (`replaced_mut_elements.rs`, `early_return_mut_borrows.rs`).
  The Lean code gave the results of the Rust code on 132 random inputs.
- **Local closures** (`loop_local_closures.rs`). If a closure captures variables mutably and is only called directly, its body
  replaces the calls, and uses the captured variables themselves. Nothing else can use them as long as the closure is alive, so
  this gives the same values in the same order. If a captured variable is reached through a reference that is assigned while the
  closure is alive, the closure would change the old target: such a closure stays as it is. Lean evaluates the test and gets the results of the Rust code.
- **Lifetimes of nested closures** (`closure_iterators.rs`). Charon leaves lifetimes of a closure type unnamed. The fork names one
  only if it occurs in no captured variable and no constraint, where any lifetime means the same.
- **Closures as `&dyn Fn`** (`dyn_closure_borrows.rs`). The object keeps the shared borrows that the closure captured, also those inside
  a captured value. A captured value with mutable borrows is rejected (`dyn_closure_mut_borrows.rs`).
- **Lifetimes in derived types** (`joined_nested_borrows.rs`). Charon leaves lifetimes unnamed in types such as that of `Flatten`. The fork
  names them in the output of a function if all borrows there are shared. A wrong name would change nothing in the Lean code.
- **Loops with several exits** (`loops_that_leave.rs`, `written_values.rs`). When a loop starts, the fork no longer replaces what it knows about earlier loops,
  and after a loop it gives new names to what came from inside it. Before, Lean rejected these programs, since an argument was missing.
- **Split iterators** (`zip_mut_iterators.rs`, `whole_iterators.rs`). The iterator is replaced by its parts, and `next` by what `Zip::next` and `Enumerate::next`
  do in the standard library. For slices the library has a second `Zip::next`, which leaves the parts in another state at the end. Nobody
  can see this, as only iterators without side effects are split and only if nothing else than `next` uses them.
- **Borrows that nothing uses anymore** (`iterators_in_exits.rs`). The fork ends them before the next loop, and inside a loop before branches
  meet, instead of at the end of the function. It only does so for references, options and tuples of them and slice iterators, which do nothing when they
  are dropped. If something did use such a variable later, the fork would report an error.
- **References that a loop's exits end** (`iterators_in_exits.rs`). If every exit ends the same reference, the fork ends it after the loop, which is the same moment.
- **What a loop leaves alone** (`loops_after_partly_ended.rs`). To see that a loop needs no more analysis, the fork compares what it knows before and after an iteration.
  It now also accepts forms that it could not compare before, if both sides are identical.
- **`map` with `collect`** (`map_collect.rs`). `collect` calls the closure once for each item, in order, as the loop that replaces it does. The
  capacity of the vector can differ, which the translation does not show.
- **Inlined calls with closures** (`closure_users.rs`). A call is replaced by the body of the function, with the closure as a variable of the caller. A `return` in
  the body leaves a block around it. The closure has no other user during the call, so the parameter can be another name for it. For
  `&mut dyn FnMut`, the type of the closure replaces the dynamic type. A call through the dynamic type would reach the same closure.
- **Callbacks that write to their arguments** (`callbacks_with_mut_args.rs`, `lost_callback_updates.rs`). The same inlining. A named function takes the
  place of the closure, and a function has no state. What it writes comes back from its own translation, not through the trait. If a function can't be
  inlined, calling such a callback is an error. The fork also leaves out unused implementations of `Fn` and its relatives for such callbacks.
  Nothing refers to them, and Lean rejected them.
- **Structures that one branch takes apart** (`partly_moved.rs`). The fork moves all fields into variables of their own
  first. A move does nothing at run time, and Rust only allows it for types without `Drop`. A structure that something uses as a whole stays as it is.
- **`as_deref_mut` on an option with a borrow** (`as_deref_mut.rs`). The result borrows the value behind the borrow, and gives back what was
  written there. An option that is `None` stays `None`.
- **Unchecked division** (`closure_users.rs`). Charon separates a division from the checks that Rust makes before it. The fork now writes both as Lean's
  usual `/` or `%`, which fail if the divisor is zero or the result overflows. So the translation can only fail more often, not less.
- **Structures behind a trait** (`kept_borrows.rs`, `replaced_borrows.rs`). A generic function can only change the structure with the methods of the trait. The fork checks
  that no method puts another borrow into a field, also not through a function that it calls. So at the end each field still holds the borrow
  from the beginning, and the values behind them are those in the final state. If the check fails, Lean rejects the result as before.
- **Two mutable lifetimes next to nested shared borrows** (`mut_regions_with_shared.rs`), as in `par.iter_mut(a).zip(par.iter_mut(b)).zip(par.iter(files))`. Each
  lifetime has its own backward function, and this already worked without the nested borrows. Shared borrows give nothing back. Mutable borrows behind
  mutable ones are still rejected.
- **Copies of shared borrows** (`loops_over_shared_fields.rs`, `copies_of_shared_borrows.rs`). A copy of a shared borrow gives new names to the copy and to the
  original. The fork takes the new names back at the end of a loop's iteration or of a branch if only one of the two is still used. Both names stand for the
  same value, and the final comparison of the paths still checks the result.
- **Closures in searches, adapters, `or_insert_with` and `retain`** (`search_closures.rs`, `lazy_closures.rs`, `map_entry_closures.rs`,
  `retain_closures.rs`; since eee0d719). The call becomes the loop or `match` that the library runs, with the closure's body in place of its call.
  The closure runs once for each item, in the same order, and not after the search ends. For `retain`, the vector is emptied first and gets the
  items back one by one; the closure can't look at the vector while it is borrowed, so it can't see this. The two helper functions `take_all` and
  `take_first` are defined in Lean, not assumed. A panic ends the function either way: Aeneas doesn't model what an unwinding `retain` leaves behind.
- **Loops over elements with borrowed fields** (`iterators_over_borrowed_fields.rs`, `iter_mut_escaped_field.rs`; since 38885ad3). If two paths don't
  join, the fork tries again without the calls that only keep shared borrows alive, and without the values of locals that have no value on the
  other path. Ending a shared borrow gives nothing back. Only a new assignment gives such a local a value again, so nothing reads the old one. The comparison of the
  paths still checks the result. Mutable loans, and borrows that leave the abstraction, are still rejected.
- **Closures on the rows of a table** (`closures_on_rows.rs`; since 189389ad). A function that only writes through the borrows in its table gets the rows as
  values. A closure that receives `&&mut [T]` now gets `&[T]` in the same way: behind a shared borrow nobody can replace the inner borrow.
- **Constants with borrows** (`borrowed_tables.rs`; since 189389ad). A loop that reads such a constant borrows it once before the loop. Its value is
  known before the program runs and nobody can change it, so it doesn't matter when it is borrowed. The elements of long tables are printed with `have`,
  into which Lean turns such a `let` anyway.
- **Optimized MIR** (`nested_writes_optimized.rs`; since 189389ad). Cargo gives us this for dependencies. It first copies the inner borrow of `rows[i][j] = x`,
  and Charon then indexes `rows` through a shared borrow. The fork puts the place back and indexes through a mutable borrow, after the reads that belong to the same
  assignment. In between it only allows statements that assign other locals, check something or compute the address of an element. If such statements stand
  between an addition and its overflow check, the fork joins the two again. The function then fails a little earlier, before statements that nobody sees.
  Where rustc passes a borrow itself in place of a reborrow, the fork puts the reborrow back.
- **`fold` and `position`** (`fold_closures.rs`; since 189389ad) become the library's loops, with an accumulator or a counter. The counter's addition is checked. If the
  closure only reads, Aeneas still uses the model of the method, so older proofs don't change.
  A `fold` over `filter_map` and similar adapters stays a call if the adapter's closure calls a function that takes borrows of any lifetime
  (`fold_higher_ranked.rs`): Charon's library shifts too many regions there (`shift_subst` in `Substitute.ml`). `--cli` found this in `warning_controls`;
  no entry of the catalogs has such a `fold`, so run `--cli` for every pin.
- **`vec![a, b]` in optimized MIR** (`vec_macro_optimized.rs`; since 92fc2af1). In a dependency, this allocates an uninitialized box, writes the array into it and
  moves the box. The fork turns it back into `Box::new` of the array, if the box has no other use. The box is allocated a little later, which nobody can see, since
  a failed allocation isn't modeled.
- **Literals that a function stores** (`static_borrows_in_structs.rs`; since 92fc2af1), as in `Section { name: b".text" }` or `names.push(b"a")`. Rust keeps such literals for the
  whole program. The fork now knows this too if they leave the function in a structure or through a mutable borrow, and not only if it returns them directly.
- **Translation in parallel** (since 92fc2af1). Without `-sequential` Aeneas translates several functions at once. Two of them could compute the same shared value at
  the same moment, and Aeneas then ended with `CamlinternalLazy.Undefined`, in 3 of about 1,200 runs of `replaced_borrows.rs` (with a delay of 50 ms in the computation, in 36 of 40, and in none after the fix). It now computes these values when
  it starts. The scripts for Bald's proofs use `-sequential`, so this only stopped the fork's own tests.
- **`size_hint`** of slices, chunks, windows and the bytes of strings, and of `copied`, `rev`, `filter`, `filter_map`, `take_while` and `once` (since e9982048). A theorem about a
  function that collects from one of these used to say nothing, since the hint had no meaning.
- **Loops that keep borrows of several lifetimes** (`loops_with_equal_parents.rs`; since e9982048). The fork compared two sets by how they are stored, so equal ones
  could differ, and the translation of a loop around a call with several lifetimes then stopped with "Unreachable".
- **Undone expansions and entries of maps** (`copies_of_shared_borrows.rs`, `entries_of_borrowed_keys.rs`). At a join, the fork drops loans of shared borrows
  that nothing borrows any more. A shared borrow gives nothing back, so no value depends on such a loan. In a type with several lifetimes, only the lifetimes of the
  dropped loan have to be shared.
- **`try_for_each`** (`try_for_each_loops.rs`). The library's own version calls the closure for each item, and returns the first failure. The loop does the same.
  The library takes the failure apart and puts it together again, but as a value of the same type, so this gives back the same value.
- **Values of a `break` out of several loops** (`break_values.rs`). The way out stores the value in an option, and the code after the inner loop takes it out
  again before it leaves the outer one. Lean evaluates the tests of these two points and gets the results of the Rust code.
- **Copied code after inner loops** (`copied_loop_tails.rs`). Charon copies the code after an inner loop into each of its exits. The fork leaves such a copy where Charon
  put it if the other exits don't have the variables that it needs. So this changes nothing in the program.
- **Options and results of mutable borrows** (`options_of_mut_borrows.rs`). The models return what the caller or the closure wrote as part of the option.
  Lean evaluates the tests of these two points and gets the results of the Rust code.
- **Tables in `for_each_par`** (`bald_par.rs`). The rule for `for_each` also holds here: `bald_par` only passes each item on to the closure.
- **`LazyCell`** (`lazy_cell.rs`). The translation of a closure is a function of its captures, so it gives the same value or fails
  in the same way whenever it runs. The model runs it at each read, and not at all if nothing reads the cell. For a closure that
  changes a captured variable, Lean rejects the result.

The next points are in the fork's commit 46696040, which is not pinned yet (see [what it can't translate](aeneas-gaps.md)).

- **Generic functions that get a mutable borrow** (`borrowed_params.rs`), such as `get_mut(at).context(..)?`. The call gets a copy of the function where `T` stands for `&'a mut T`. The
  copy has the same body, and the interpreter derives from it what the borrow contains in the end. Without a body, the copy is one more unknown function, and needs its own model.
- **Chains of iterator adapters with mutable borrows** (`adapters_of_mut_borrows.rs`). A loop over `iter_mut().filter(..)` and similar becomes a loop over the inner iterator, which does what
  the adapter's `next` does, in the same order. The fork does not split a `zip` with a closure that changes something: how often the library calls it
  depends on the implementation (`whole_iterators.rs` checks this).
- **Structures with a mutable borrow of a structure that borrows** (`owned_mut_borrows.rs`). If nothing replaces the inner borrow, the outer structure can own the inner one, and gives it back
  in the end. The control test `replaced_borrows.rs` has six structures that do replace it, and Lean has to reject each of them.
- **Trait methods whose outputs come in another order than in the trait** (`inferred_types.rs`). They are now put into the order of the trait. If two outputs had the same type, Lean
  accepted them in the wrong places before, so this was a wrong translation.
- **Labels, again** (`early_returns.rs`, `labels_with_joins.rs`). The fork removes labels that nothing reaches, and moves code that never continues a loop from the inside to right after it.
  Both leave the order of the statements on each path as it was. If only some paths assign a variable, the flag that tells them apart carries the value. In very large functions, the
  return value is kept in an option from the start. If it is empty at a `return`, the translation fails there, which is not possible in Rust. 720 calls gave the results of Rust.
- **Code that unwinds** counts as a failure. It only runs after a panic, which already is one.
- **Reading a field of another variant than the known one** counts as a failure, since it is undefined behaviour. Such paths come from flags whose values don't fit together.
- **Constants of a type with a lifetime** (`constants_with_lifetimes.rs`). Their value is the same for each lifetime, and the fork only accepts shared borrows in them.
- **Matched elements** (`matched_elements_in_loops.rs`). After `match x[i]`, a second `x[i]` is the same borrow if no statement in between could change `x` or `i`.
- **Joins of shared borrows** (`joins_of_shared_borrows.rs`, `loop_static_borrows_param.rs`). A value whose shared borrows ended can't be used any more, so the fork forgets it. A shared borrow gives nothing back.
- **Types that Lean can't infer** (`inferred_types.rs`) get annotations, and types such as our own `Bool` another name. This doesn't change what is computed.
- **Fewer evaluations** of loops only skip work whose result was thrown away. If a skipped comparison fails later, the function is translated again without skipping.

### Crates against the reference linkers

PE/COFF, Mach-O and WebAssembly each have their own catalog, mutation file and CI
job. Their proofs can use the definitions of a [reference linker](lean-linker-roadmap.md).
For example, `scripts/check-crates-aeneas.py --format wasm /path/to/aeneas [CRATE...]`
reads [crates-aeneas-wasm.toml](../scripts/crates-aeneas-wasm.toml) and
[crates-aeneas-wasm-mutations.tsv](../scripts/crates-aeneas-wasm-mutations.tsv).
The other formats are `pe` and `macho`. Three more catalogs use the same option
for parts of Bald: `args` for command lines of other formats, `elf` for fresh ELF links and
their command lines, and `relink` for incremental ones. Add new crates to one of these rather than to
`crates-aeneas.toml`. CI splits the larger catalogs into several jobs and checks the
smallest ones in one.
`--shard I/N` checks one of N parts of a catalog. To split another
job, add its shards to the matrix in [aeneas.yml](../.github/workflows/aeneas.yml).

`--shard` weighs the edits and proofs of each crate, and the modules of
`verification/` that these proofs import. Lean compiles about 480 of them for some
ELF crates, which takes 8 processor-minutes, so those crates share a shard.
Several shards share the edits of a crate if these would take more than 1000 seconds, now only `args`.
One of them proves the whole crate as shipped. The others prove only the modules that their edits rest on.

- A proof can import any module of `verification/`. The script compiles those once
  for both overflow modes. A module name must not exist in both directories.
- `uses` names earlier entries of the same catalog, whose translations and
  proofs the entry's modules can import. Two translations of one function are
  equal by `rfl`, unless its types are generated structures.
- `like = "OTHER"` names an earlier entry whose proof modules this entry lists too. Where they
  name the other entry's translation, they are checked about this one instead. So lemmas about
  a crate that both translate are written once: `macho-dylib` takes those about
  `bald-macho-read` and `bald-binary-read` from `macho-atoms` (`MachoRead*`). Such a module can only
  open namespaces that both entries have.
- `[models]` defines foreign items. All `anyhow` errors are the same value.
  `"fail"` marks an item that no proof reaches. The script refuses a theorem whose statement mentions a function that fails on
  every path because of such a model: "if it returns" would be true of nothing. For a theorem about a function that can reach one on some path, or
  something that Aeneas's library leaves out, see [runs without a meaning](#runs-without-a-meaning). The library lacks some unchecked accesses, and
  `size_hint` of a few iterators such as `StepBy` and `Chars`, where it always fails with `undef`.
  A gap that shows only with the instance that a theorem itself gives to a generic function is not found. An entry can instead leave foreign
  functions arbitrary by naming them under `functions`, so that its theorems hold
  for any of them.
- `opaque` names items of the crate itself whose bodies stay out of the translation, for
  `[models]` or `functions` to define. A model can call the crate's other functions.
- `arbitrary = true` does this for every foreign type and function without a model, instead of a
  list. Use it for a large function of which a theorem describes only some results: a proof that
  [reads the run backwards](../verification/aeneas/ParseRun.lean) never has to look at the others.
  An `impl_def` that depends on such an item gets binders for the parameters, as `impl_def` leaves out the variables of its section.
  The classes number what is arbitrary, and an edit of the Rust changes the numbers. `by_name` in [ByName](../verification/aeneas/ByName.lean) gives an example
  its instance by the names instead. Many older files still name `function7`, and break when a function comes or goes: the Aeneas version of 2026-12-30 took six with it.
  Five of these use `foreign_fn` in [ForeignFields](../verification/aeneas/ForeignFields.lean) for now, which does the same in a proof.
- `[NAME.models]` replaces shared models for one entry. The value `"arbitrary"` removes one.
- A mutation can edit another crate with `crate:path` in its `file` column.

[LinkBytes](../verification/aeneas/LinkBytes.lean) relates Rust's byte vectors to
the byte arrays of the reference. `Puts out s action` says that a writer appends
exactly the bytes `s` if memory suffices.
[LinkFields](../verification/aeneas/LinkFields.lean) does the same for
little-endian fields of any width: Rust's `from_le_bytes` reads what
`CoreLink.field` and `CoreLink.signed` read, `to_le_bytes` is `CoreLink.putFixed`,
and storing the bytes is `CoreLink.Patch.put`. The standard library calls that load
and store such a field are in [StubBytes](../verification/aeneas/StubBytes.lean)
and [LeFields](../verification/aeneas/LeFields.lean).

- [FieldAccess](../verification/aeneas/FieldAccess.lean): the little-endian reads
  and `put_at` of `bald-binary-read` do what `CoreLink.field` and
  `CoreLink.Patch.put` do for 16, 32 and 64 bits.
- [LebPut](../verification/aeneas/LebPut.lean): the LEB128 writers append what
  `CoreLink.putUnsigned` and `CoreLink.putSigned` produce.
- [WasmValues](../verification/aeneas/WasmValues.lean): packed value and global
  types are written as `valType` and `globalType` write the types they stand for,
  and renumbering a type index does what `renameValue` does.
- [WasmBytes](../verification/aeneas/WasmBytes.lean): numbers, blobs, names,
  section frames, memory types and address constants are written as the
  corresponding codecs write them, and the size field before a function body
  holds the shortest encoding.
- [WasmRoomSize](../verification/aeneas/WasmRoomSize.lean): sizes that leave room for
  growth are written as `CoreLink.padded`.
  [RoomReserve](../verification/aeneas/RoomReserve.lean)`.reserve_exact`: if `bald_wasm_room::reserve` adds room to an image that decodes to a module,
  the result decodes to the same module, but for custom sections named `bald.room`, and each function's body keeps its place in the
  code section (`Located`). It holds for every image and both overflow modes. [RoomRead](../verification/aeneas/RoomRead.lean) finds the
  sections, and [RoomWrite](../verification/aeneas/RoomWrite.lean) is about what is appended. The part without Rust is
  [WasmLinkFrames](../verification/WasmLinkFrames.lean), on what a file made of sections decodes to, whatever bytes spell their sizes, and
  [WasmLinkRoom](../verification/WasmLinkRoom.lean). That `reserve` returns a result is tested, not proved. No observation runs it as a whole, since Lean
  takes minutes for the zeros.
- [WasmFieldKinds](../verification/aeneas/WasmFieldKinds.lean),
  [WasmFieldWrite](../verification/aeneas/WasmFieldWrite.lean),
  [WasmFieldRange](../verification/aeneas/WasmFieldRange.lean) and
  [WasmFieldRead](../verification/aeneas/WasmFieldRead.lean): what Bald does for each
  relocation type agrees with the reference's `rule`, and so do the bytes
  and the range of its field.
- [WasmShorten](../verification/aeneas/WasmShorten.lean): `rewrite` replaces a
  module's fields in order and records how far each has moved.
  [WasmShortenFill](../verification/aeneas/WasmShortenFill.lean): with
  `--compress-relocations` that gives the bytes of the reference.
  [WasmOffsetPatch](../verification/aeneas/WasmOffsetPatch.lean): incremental links patch
  function offsets in data as the reference writes them.
  [What is left out](link-wasm-reloc.md#what-is-proved-about-bald) and why.
- [WasmPatchValue](../verification/aeneas/WasmPatchValue.lean),
  [WasmPatchLoop](../verification/aeneas/WasmPatchLoop.lean) and
  [WasmPatchContents](../verification/aeneas/WasmPatchContents.lean): the number that Bald
  looks up for each field of code and data, and the bytes of a whole body or segment,
  as [the claim about links](wasm-link-claim.md#balds-functions) wants them.
  [WasmPatchMention](../verification/aeneas/WasmPatchMention.lean) does the same for
  custom sections, and [WasmCustomGather](../verification/aeneas/WasmCustomGather.lean) says
  that each name gets one section, with each file's part at its place.
- [WasmBodyFill](../verification/aeneas/WasmBodyFill.lean),
  [WasmBodyShare](../verification/aeneas/WasmBodyShare.lean),
  [WasmBodyCode](../verification/aeneas/WasmBodyCode.lean) and
  [WasmBodySection](../verification/aeneas/WasmBodySection.lean): the code section, with its
  bodies where layout planned them, whether one thread or several write them.
  [WasmCodePlaced](../verification/aeneas/WasmCodePlaced.lean) and
  [WasmCodeStage](../verification/aeneas/WasmCodeStage.lean) conclude that each kept function
  has the body that the claim wants.
- [WasmSegmentJoin](../verification/aeneas/WasmSegmentJoin.lean) and
  [WasmSegmentGather](../verification/aeneas/WasmSegmentGather.lean): which data shares a
  segment, with each byte at its address.
  [WasmSegmentWrite](../verification/aeneas/WasmSegmentWrite.lean) and
  [WasmSegmentMove](../verification/aeneas/WasmSegmentMove.lean): the data section, with one
  segment for all data if the module is movable.
  [WasmDataPlaced](../verification/aeneas/WasmDataPlaced.lean) and
  [WasmDataStage](../verification/aeneas/WasmDataStage.lean) conclude that memory has what
  the claim wants when the module starts.
- [WasmLocations](../verification/aeneas/WasmLocations.lean): where each function's body went. The
  compact table, in which zero means that there is none, and the general one act as the same
  map from object and index to a start and its removed bytes. This holds for `insert`, `get`,
  `shift` and `unchanged_row`, for tables of any size, and for a start of zero.
  [WasmRaggedRows](../verification/aeneas/WasmRaggedRows.lean) is about the table of rows below it.
- [WasmTypeKeys](../verification/aeneas/WasmTypeKeys.lean): two function types
  get the same key exactly when they are the same type with the same indices.
  [WasmTypeGroups](../verification/aeneas/WasmTypeGroups.lean): `encode_group`
  writes a function type as `funcType` does.
- [WasmReachMembers](../verification/aeneas/WasmReachMembers.lean): the ordered walk of WebAssembly's garbage collector marks all that its queue
  leads to. [What it says and assumes](wasm-link-claim.md#what-stays). [WasmReachMarks](../verification/aeneas/WasmReachMarks.lean) has the law of
  `Reachable::insert` for all three forms of the marks. A loop that borrows a field of a structure and also passes the whole structure on gets each field as an argument
  of its own in Lean. The structure that it puts together again equals the first one by `rfl`.
- [PeWalkRun](../verification/aeneas/PeWalkRun.lean): the parallel walk of Bald's garbage collector for PE sections marks all that its start leads to.
  [What it says and assumes](pe-link-claim.md#what-stays). It is a way to prove parallel marking without an order of steps: `visit` and `expand` take
  the marks and the scope as traits, whose answers the proof leaves open, and [PeWalkMarks](../verification/aeneas/PeWalkMarks.lean) needs only that whoever
  sets a mark first queues the section, and that a mark is found set only if somebody set it.
- [PeNameChains](../verification/aeneas/PeNameChains.lean): `chains::end` and `Ends::follow` of `bald-pe-names` find the end of a chain of aliases, for keys and
  steps of any kind, and what they remember of names passed is right. A name that comes up twice leads to itself, and so has no end.
- [WasmTypeMerge](../verification/aeneas/WasmTypeMerge.lean): the output's type
  table gives every type the index that the reference's `intern` and `mergeFile`
  give it, and fails only past a million types.
- [WasmPlaceAll](../verification/aeneas/WasmPlaceAll.lean): Bald's data segments are aligned, one after another and apart, with merged
  strings in pools. [More](wasm-link-claim.md#where-bald-places-data).
- [WasmRange](../verification/aeneas/WasmRange.lean): `__start_x` and `__stop_x` are the first start and the last end of the section's segments. `ranges` takes
  the segments as an iterator and where each one is as a closure, so the proof needs nothing about objects or pools.
  [More](wasm-link-claim.md#the-stack-the-heap-and-the-names-of-these-places).
- [WasmReplayMeaning](../verification/aeneas/WasmReplayMeaning.lean): Bald reads files, and loads archive members, in the
  Lean linker's order. [What it says and assumes](wasm-link-claim.md#the-order-of-the-files). A structure that holds a `dyn Fn` lives in a
  higher universe, so [WasmReplay](../verification/aeneas/WasmReplay.lean) has its own `bind_ok`, and `folds` and `walks` for loops over slices.
- [WasmWins](../verification/aeneas/WasmWins.lean) and [WasmWinner](../verification/aeneas/WasmWinner.lean): Bald picks the Lean
  linker's [definition of each name](wasm-link-claim.md#the-definition-of-each-name). [WasmGroups](../verification/aeneas/WasmGroups.lean): COMDAT
  groups go to the first object with them. It has a general lemma for loops over `&mut` slices (`Upto`) and their `zip` with another slice (`next_pair`).
- [WasmPermute](../verification/aeneas/WasmPermute.lean): a permutation carried out in place by following its cycles, for any two slices.
  [WasmReorder](../verification/aeneas/WasmReorder.lean) and [WasmFirsts](../verification/aeneas/WasmFirsts.lean): the table of definitions
  follows. The second derives what `hashbrown` maps do from the model in the catalog (`inserts`, `finds`).
- [WasmNamed](../verification/aeneas/WasmNamed.lean): an interner over a `hashbrown` table, or several of them (`Made`, `Interned`). In the catalog's
  model an entry is only found by the hash that it was given. [WasmOffers](../verification/aeneas/WasmOffers.lean): lists put one after another in
  one `Vec`, and cut apart again.
- [WasmMeet](../verification/aeneas/WasmMeet.lean): the numbers of a file's names. A trait that is implemented for a structure with `&mut` fields has a wrong
  type in Lean. So `Numbers` has its state as an associated type and passes it on its own. A function that hands two `&mut` parameters on returns them in another
  order than one that is generic over the state, unless the state comes first.
- [WasmChosen](../verification/aeneas/WasmChosen.lean): the results about selection in one theorem, over two translations (`uses`).
- [WasmRounds](../verification/aeneas/WasmRounds.lean): invariants of a loop that is too large to translate, with one theorem for each step.
  [WasmSelected](../verification/aeneas/WasmSelected.lean): the result in the terms of the later stages.
- [WasmTypeWriters](../verification/aeneas/WasmTypeWriters.lean): table types are
  written as `tableType` writes them, and a file's moved type section as
  `funcType.vec` writes the renamed types. When only used types are kept, each
  one's bytes move to the index that the returned map gives.
- [WasmSections](../verification/aeneas/WasmSections.lean): final and `-r` links
  write the contents of their type, import, function, table, memory, tag,
  global and export sections, their element segments of functions and the parts
  of `dylink.0` with `bald-wasm-index-sections`. Each writer gives the bytes of
  the reference's codec for the rows it receives, and an initializer keeps its
  bytes apart from the indices that are replaced.
- [WasmElements](../verification/aeneas/WasmElements.lean): a passive element
  segment from an input is written as `elementEntry` writes it with the new type
  and items. A segment of nullable functions that lists only functions is
  written with bare indices, so its type becomes the one that is never null.

- [WasmLinkerOrder](../verification/aeneas/WasmLinkerOrder.lean): Bald runs the constructors that `Link.running` lists, by priority and
  then in the order of the files. The theorem takes any iterator of files and any closure that says what a symbol stands for.
  [WasmReachRuns](../verification/aeneas/WasmReachRuns.lean) is about the closure that `walk` passes: it finds a function for the symbols that `Link.lists` and
  `Link.runs` count (`runs_counted`). `Sources` lists what that takes from the reader of objects and from selection.
- [WasmLinkerBodies](../verification/aeneas/WasmLinkerBodies.lean): the body of `__wasm_call_ctors` reads back (`ops?`) as one call of each
  constructor and a `drop` for each result, and that of an exported command as what `Link.IsCommand` asks for. For another function that a linker writes,
  show with `Puts` that its bytes are the `Op.code` of some instructions: `ops_code` in [WasmLinkWritten](../verification/WasmLinkWritten.lean) says that these are read back.
- [WasmRuntimeCode](../verification/aeneas/WasmRuntimeCode.lean): `__wasm_init_memory`, `__wasm_init_tls` and the start function consist of
  the instructions of `Block.startOps`, `Block.threadOps` and one call for each part, for any numbers that fit in an address. `Does` says what one step appends,
  whether it returns a buffer, a success or a loop's next state. [WasmLinkPrepareBoot](../verification/WasmLinkPrepareBoot.lean) proves what these instructions do.
- [WasmRuntimeLoad](../verification/aeneas/WasmRuntimeLoad.lean): the same for the relocator and for a start function that clears memory. [WasmRuntimeValid](../verification/aeneas/WasmRuntimeValid.lean)
  proves that all of them are valid WebAssembly. For the types of another function that a linker writes, show `GoodCode` of its instructions, last to first
  ([WasmLinkValidCodes](../verification/WasmLinkValidCodes.lean)), and use `coded_valid`.
- [WasmParseSymbols](../verification/aeneas/WasmParseSymbols.lean) and
  [WasmParseRelocs](../verification/aeneas/WasmParseRelocs.lean): Bald reads the symbols and
  relocations of an object as the Lean linker does ([how](link-wasm.md#what-is-proved-about-balds-parser)).

The reference has only function types. Recursion groups, structs and
arrays have no theorem. The reader of type sections (`InputTypes::read`) does not
translate: Aeneas rejects closures over a generic `Reader`. The theorems start
from the types that it returns.

`bald_wasm_image_sections::emit` chooses the globals and exports from objects and options:

- [WasmExportAll](../verification/aeneas/WasmExportAll.lean)`.choose_exact`: each row of the export section has a reason (`Why`). It stands for memory, the table of
  functions, a symbol of the list of exports, the flag for initializing memory, a function of the linker's own, or a name that the runtime asks for. Its
  kind and index are what the tables of the link say, and the export of data is a constant global with the address. No symbol
  of the list is missing, nor memory, nor the functions that a loader calls. A name of the runtime is only left out for one of the reasons in `Omits`.
- [WasmTail](../verification/aeneas/WasmTail.lean): the sections with globals, exports and the start function have exactly the bytes of the Lean linker's codecs,
  and are left out if they would be empty. The caller has to show that sizes fit.
- [WasmExportClaim](../verification/aeneas/WasmExportClaim.lean)`.exports_right`: a module whose export section has these rows meets the stage
  [`Exports`](wasm-link-claim.md#stages) of the claim. So each export is what the inputs mean by its name, and no required one is missing. `Stands` and `Asks` say
  what Bald's tables have to mean for that. They are for selection and layout to prove.
  A patched Bald wrote out its tables for about 640 links of `wasm_link_claim.py`, `wasm_link_shared.py` and programs in C and Rust, and all of these conditions held.
  [WasmLinkExportRows](../verification/WasmLinkExportRows.lean) is the part without Rust. The claim spells names with one letter for each byte, so
  names that aren't ASCII go through `CoreLink.named`.
- [WasmGlobalsOwn](../verification/aeneas/WasmGlobalsOwn.lean)`.own_exact`: type and initial value of each global that the linker makes.
- [WasmGlobalsLive](../verification/aeneas/WasmGlobalsLive.lean)`.live_exact`: each global of the inputs that is kept, with its type and initial value. The value has the
  input's bytes unless it names a function, a global or a type.
- [WasmGlobalsAddress](../verification/aeneas/WasmGlobalsAddress.lean)`.addresses_exact`: one global for each address that position-independent code loads.
- [WasmElementSection](../verification/aeneas/WasmElementSection.lean)`.write_exact`: segments that fill tables. First come those of the inputs, then the functions whose
  addresses are taken (`offset_exact` says where they start), then a segment that declares all functions. It takes from
  [the writer of one segment](../verification/aeneas/WasmElements.lean) what a segment of an input becomes (`Copies`).
- [WasmSectionSteps](../verification/aeneas/WasmSectionSteps.lean)`.emit_laid`: behind a valid start of a file, `emit` adds globals, exports, the start function and
  elements in this order. `count_laid` adds the count of data segments. [WasmLinkAssembled](../verification/WasmLinkAssembled.lean)`.Laid.decode` then says what the whole file
  decodes to, from what the code and data sections read as.
- [WasmTableEntries](../verification/aeneas/WasmTableEntries.lean)`.entries_exact`: when the module starts, entry `k` of its own has function `k` of Bald's list, and no active segment
  goes elsewhere. If the table is large enough, each segment that fills a table fits in it (`WasmImportSpaces.table_size` has the size). The entries start at `__table_base` or at `--table-base`. Left out are modules with 64-bit memory that take `__table_base32` from a loader, which the claim doesn't know.
- [WasmGlobalSpace](../verification/aeneas/WasmGlobalSpace.lean)`.global_placed`: a global that Bald copies is the one of its file, and its number counts imports, the linker's own
  globals and those copied before it. `Reads` says what the reader of objects and relocations owe.
- [WasmSectionTidy](../verification/aeneas/WasmSectionTidy.lean): the globals that Bald makes itself (`made_valid`) and its two segments (`taken_valid`, `declared_valid`) obey
  the typing rules of WebAssembly, if functions are in range and the table is one for functions. [WasmLinkTidy](../verification/WasmLinkTidy.lean) has the part without Rust, also
  for other linkers.
- [WasmFileWhole](../verification/aeneas/WasmFileWhole.lean)`.file_encoded`: stage `Encoded` for Bald's file, given the start from `WasmPrefixSteps.emit_laid`, what the code and data
  sections read as (stream 135), and that custom sections are appended as such (stream 140). Links that stream more than 1 MiB of data to the file don't join
  the sections in memory, so the theorem doesn't cover them.

The theorems hold for whatever order `ExportOrder` gives, and assume nothing about what the tables mean. They say nothing yet about
globals whose initial value names something, or that no two exports have one name.
Charon and Aeneas take about two minutes for the whole function. This took functions of the size of one step each, and output buffers
that are arguments of their own: the struct of inputs had one lifetime for them and for its tables.

The entry `wasm-image-prefix` is about what `bald-wasm-image-prefix` writes before the globals. Each section has the bytes of the Lean linker's codec for these rows,
and is left out if it would be empty:

- [WasmPrefix](../verification/aeneas/WasmPrefix.lean): types, tables and memory.
- [WasmPrefixImports](../verification/aeneas/WasmPrefixImports.lean)`.write_exact`: imports of memory, tables, the loader's bases, functions and tags in the order that
  was chosen, and other globals.
- [WasmPrefixFunctions](../verification/aeneas/WasmPrefixFunctions.lean): the types of functions, first the linker's own, then those of the inputs around the stubs for weak
  functions, then wrappers of commands. Also the types of tags.
- [WasmPrefixLoader](../verification/aeneas/WasmPrefixLoader.lean)`.describe_exact`: `dylink.0` has the sizes, the needed libraries, the run paths, and whatever flags
  `tls_exports` and `weak_imports` give.
- [WasmLoaderAlign](../verification/aeneas/WasmLoaderAlign.lean)`.alignment_enough`: the alignment that `dylink.0` asks for is enough for each live data segment, for each
  common symbol of an object in the link, and for the word that marks shared memory as filled.
  [IterEnds](../verification/aeneas/IterEnds.lean) has the steps for chains of iterators: if a run came to the end of a chain, it came to the end of each part of it.
- [WasmPrefixTold](../verification/aeneas/WasmPrefixTold.lean): the same in the words of the claim, for a module with these sections. It counts as movable exactly if it imports
  `__memory_base` (`movable_ok`), its memory has the name that the options give (`memory_imported`), and a loader learns the libraries, the paths, the size of memory and enough
  alignment (`loader_told`).
- [WasmPrefixSteps](../verification/aeneas/WasmPrefixSteps.lean): when `dylink.0` is written, and the order of all of these after the header.
  By `emit_laid`, these bytes start a file that decodes to exactly these sections.
- [WasmImportSpaces](../verification/aeneas/WasmImportSpaces.lean): a module counts its imports of each kind apart. By `spaces`, those of one kind are Bald's list of it, if the
  chosen order has each function and tag once, and both in their order (`InOrder`). [WasmImportOrder](../verification/aeneas/WasmImportOrder.lean)`.merge_ok` proves that of the order that
  Bald chooses, whatever ranks it gives to the names. So the place in the list is the number that the claim asks for, and
  tables, tags and globals of the module's own come after.

Nothing says yet that these lists have the imports that the claim wants. No mutant is about `WasmPrefixLoader`, `WasmPrefixSteps` and `WasmImportSpaces`, since a run of them needs all options of a link.
`bald-wasm-partial-emit` has no theorem. Aeneas
stopped on both `emit` functions with "Not implemented", where it joins the two sides of a branch that hold shared borrows (`InterpJoin.ml`).
Cutting the first into functions was enough. The [linker comparison](link-wasm.md#linking) and the proved
[checker of whole links](wasm-link-meaning.md) cover the choice of rows on programs. `imports::run`,
which orders and merges imports, writes no bytes.

For the [unwind stage](lean-linker-roadmap.md#stages-of-a-fresh-link) of an ELF link, `--format elf` proves:

- [FramePc](../verification/aeneas/FramePc.lean): for each pointer encoding of an FDE that the
  reference's reader accepts, `decode_pc_begin_in` finds the same code address, and `range_extent`
  the same size. Only an empty range is reported as empty.
- [FrameHeader](../verification/aeneas/FrameHeader.lean): `bald_eh_frame_hdr::write` fills every field of
  a little-endian `.eh_frame_hdr` with the value that `Frames.encodeGroups` gives it, for any number
  of threads. The theorem takes the rows in the order of the reference's index, and offsets that the
  reference accepts.
- [FrameField](../verification/aeneas/FrameField.lean): `EhReloc::value` gives each x86-64 field the
  bits that `LinkLayout.Form` gives it, and refuses the values that the reference refuses. It also
  refuses an absolute sum outside 64 bits, which the reference wraps. `cie_pointer` counts back to
  the CIE as the reference does.
- [FrameCells](../verification/aeneas/FrameCells.lean): the cells of `Frames.encodeGroups`,
  without loops.
- [FrameCollect](../verification/aeneas/FrameCollect.lean): the steps of the collector for small links
  keep records without gaps, number the CIEs, and give each FDE an earlier CIE.
- [FrameGather](../verification/aeneas/FrameGather.lean) checks all of `collect_serial` in
  `bald-eh-frame-collect`, which small links use. By `collected`, the output has every FDE of the inputs in order and each CIE once. Each FDE names an equal CIE before it.
  The records lie one after another, then follow 4 zero bytes. A hash map is a list of its entries. `collect_serial`
  takes any type of key, so Aeneas does not see that the keys borrow from the inputs.
- [FrameParallel](../verification/aeneas/FrameParallel.lean) checks `collect_parallel`, which links with 65,536 records or more use. By
  `gathered`, it returns what `collected` says, whatever its workers do. The passes have a module each:
  [FrameCount](../verification/aeneas/FrameCount.lean) (the FDEs and CIEs of a section, and which CIEs are the first of their kind),
  [FrameFirsts](../verification/aeneas/FrameFirsts.lean) (the first CIE for each key),
  [FrameStarts](../verification/aeneas/FrameStarts.lean) (where each section starts, and the output record of each CIE) and
  [FrameRun](../verification/aeneas/FrameRun.lean) (the records of a section).
  [FrameShare](../verification/aeneas/FrameShare.lean) and [FrameWhole](../verification/aeneas/FrameWhole.lean) cut the output of
  `collect_serial` into what each section adds. The model of `bald_parallel_write::runs::collect` returns only if each run gives, and
  says that it gives, exactly the records up to the start of the next one.
- [FrameParse](../verification/aeneas/FrameParse.lean) and [FrameParsed](../verification/aeneas/FrameParsed.lean) check
  `walk::records`, which finds the records of one input section. By `records_exact`, if the reference accepts the section,
  the walk returns its CIE and in order exactly the FDEs whose functions the link keeps, or nothing if it keeps none. The
  reader and the CIE parser are their own translations, and this holds for every policy of GNU ld and ld.lld. Assumed:
  the answers of the input (`Asks`), that the section is below 4 GiB, and that the observer takes what it is shown (`Takes`).
  [FrameSerial](../verification/aeneas/FrameSerial.lean) joins it to the collectors: by `serial` and `parallel`, the output has
  every live FDE of these sections and no other.
- [FrameFile](../verification/aeneas/FrameFile.lean) says what `walk::records` gives for any input section, with several CIEs, such as those of C++ functions with an
  exception table, and any number of relocations. By `collects`, if the Lean linker reads the records of the section (`Frames.records`) and each FDE names its
  code, the walk returns these records in order, or an error if Bald cannot read a CIE (`Refused`), for example because it ends too early. An FDE stays if the link keeps the code of its symbol, unless that code
  is empty. This is for GNU mode on x86-64. Assumed (`Asks`): the answers of the input, and that no relocation has the type 0. The 12,103 unwind sections in the C, C++ and Rust
  libraries of an Ubuntu 24.04 machine have none, and 522 of them have several CIEs. [FrameMixed](../verification/aeneas/FrameMixed.lean) has the walk itself, and
  [FrameSizes](../verification/aeneas/FrameSizes.lean) the encodings that GNU ld converts in position-independent output, and which code is empty.
  [FrameMany](../verification/aeneas/FrameMany.lean) joins it to `collect_serial`: by `serial`, a small link keeps in order every FDE that these walks leave, and no other. Each comes
  after a CIE with the key of its own one, also if its section has several. By `parallel`, so does a large link (`collect_parallel`). `FrameMixed.owned` says that the walk gives each FDE the CIE that its pointer names. By `picked`, each record of the output, headers included, comes from a record of its section (`From`).
- [FrameAny](../verification/aeneas/FrameAny.lean) says the same of `parse_section`, the caller of that walk in `bald-eh-frame` (`section_exact`). Assumed (`Sound`): that the
  file's symbols and relocations are those of the Lean linker, and which sections global symbols name. By `FrameKeys.key_exact`, the key by which Bald merges equal CIEs has the bytes of the
  CIE and the place, type, target and addend of each relocation ([FrameKeys](../verification/aeneas/FrameKeys.lean)).
  [FrameAnyLink](../verification/aeneas/FrameAnyLink.lean) goes on to `collect_with_policy`: by `any_link`, it returns every FDE that the link keeps, for sections with any headers and links of
  any size, and `any_finds` gets what this needs from `section_exact`. Assumed: Bald converts no addresses. In GNU mode it keeps a section with a damaged CIE whole and
  writes no search table, as GNU ld does if a field is missing. The Lean linker refuses such a section (`FrameAnyLink.readable`).
  By `witness` in [FrameWitness](../verification/aeneas/FrameWitness.lean), all hypotheses of `any_link` hold together, those about other crates included, for a link of one file with one header and
  one frame description.
- [FrameDead](../verification/aeneas/FrameDead.lean) and [FrameDeadUses](../verification/aeneas/FrameDeadUses.lean) check `bald-eh-frame-live`, which tells the scan
  of relocations what it can skip in an input `.eh_frame`. By `dead_exact`, `dead_ranges` returns, in the order of the section, the records that only belong to dropped
  code: the FDEs whose code address has a relocation for a dropped symbol, and the CIEs that no other FDE uses. By `collected_exact`, `collected_ranges` does the same. By `fde_ranges_exact`, `dead_fde_ranges` returns only the
  FDEs. By `all_dead`, `all_records_dead` only says yes if every record belongs to dropped code. Assumed (`Given`): the bytes that `ObjectFile` returns, that the relocations
  are in order, and that every FDE has at least 12 bytes.
- [CieAgrees](../verification/aeneas/CieAgrees.lean): by `agree`, if `bald-eh-frame-read` reads a CIE, its encoding of code addresses is
  that of the Lean linker (`Frames.encoding`), for any letters. By `accepts` ([CieAccepts](../verification/aeneas/CieAccepts.lean)), it reads every CIE that the
  Lean linker accepts, which refuses damaged ones (`Frames.readable`). Bald also reads letters that the Lean linker does not know.
- [FrameSource](../verification/aeneas/FrameSource.lean) and [FrameSection](../verification/aeneas/FrameSection.lean) check
  `parse_section` in `bald-eh-frame`, which calls that walk. By `asks`, `Source` gives the walk the relocations of the
  table and the sections of the symbols that they name. By `parse_exact`, `parse_section` returns
  what `records_exact` says, for GNU ld and ld.lld, with and without a header. Assumed: the bytes and the relocation table that
  `ObjectFile` returns for the section, and that each relocation names a symbol with a section (`Sound`). Two functions stay foreign because
  such a section never reaches them: `sorted_relas` and `relocations_outside_records`.
- [FrameTrack](../verification/aeneas/FrameTrack.lean) checks the plan of a GNU link's `.eh_frame_hdr`, `Tracker` in
  `bald-eh-frame-plan`. By `tracks`, `observe` returns for each FDE that the walk shows it, and by `ends`, `finish` returns
  a plan of no more FDEs than that. `observe` need not return for others: its count can overflow, and `classify` panics
  on an unknown file. Assumed: `Box::default` holds the default value (`Boxes`).
- [FrameOutput](../verification/aeneas/FrameOutput.lean) and [FrameWholeLink](../verification/aeneas/FrameWholeLink.lean)
  check `collect_with_policy`, which calls `parse_section` for each input section in parallel. By `inputs`, these are the
  sections that the layout placed in `.eh_frame`, in the order of the link. By `whole_link`, it returns what
  `collect_serial` or, from 65,536 records on, `collect_parallel` makes of the CIE and the kept FDEs of each, and `finds` gets these
  from `parse_exact`. There may be up to 2^32 records. A section can be only an end mark, as that of `crtend.o`: if no record is left, the output gets one (`Sized`). Assumed: `par_flatten` joins its lists, and printing a warning returns.
- [FramePlan](../verification/aeneas/FramePlan.lean) proves that the plans of the sections then join. By `appends`,
  `HeaderPlanBuilder::append` returns if the counts add up to a `usize`. Assumed: a hash map can be made from finitely many pairs.
- [FrameReads](../verification/aeneas/FrameReads.lean) compares these FDEs with the records that the reference reads
  (`Frames.read`). By `reads`, they match one for one in each accepted section. By `link_live`, the FDEs that stay in all
  sections together are the reference's records whose code the link keeps, in the same order and with the same bytes.
- [FrameRecords](../verification/aeneas/FrameRecords.lean) joins these. By `gathered`, the collector
  returns one CIE and then those records, in order and without gaps, or nothing if there are none. By `records`, they meet
  most of what `FrameClaims.Records` asks for. What is left there is about the layout: both sections are loaded, `.eh_frame`
  has room and is below 4 GiB, and the index has one row for each record.
- [FrameCollected](../verification/aeneas/FrameCollected.lean): by `reference_records`, `collect_with_policy` returns the reference's
  records whose code the link keeps. `Read` says what this takes from the
  parser of objects and the layout: the bytes, relocations and symbols of each section, a placement for each, and that the reference's list of sections is Bald's.
  An input section can also be a bare end mark, as in `crtend.o`. By `finds_mark` of [FrameEnded](../verification/aeneas/FrameEnded.lean), it gives no records.
- [FrameRuns](../verification/aeneas/FrameRuns.lean) checks how threads share `.eh_frame` (`bald-eh-frame-runs`).
  By `in_order_exact`, `in_order` answers yes exactly if each record ends before the next one starts and the last
  within the section. By `run_exact`, a run then has room for exactly the bytes of its records, and all later records
  lie after it. By `accepted` of [FrameShared](../verification/aeneas/FrameShared.lean), the check accepts the records
  that the collector of small links places.
- [FrameFill](../verification/aeneas/FrameFill.lean) proves the loop of `write_run`, `fill`. By `fill_exact`, it
  returns; each record holds what its renderer wrote; and any other byte stays as it was or, if gaps are cleared,
  becomes zero. The renderer gets a slice of one record, so Rust's borrow checker keeps it from the others.
  This proof and FrameRuns take the offset and length of each record from a list.
- [FrameStores](../verification/aeneas/FrameStores.lean) proves what a record holds, from the values that `Fields` in
  `bald-output-eh-record` gives for its relocations. By `relocate_exact`, it is the input record with those values
  stored in order. By `fde_exact`, an FDE whose only relocation is that of its code address gets the bytes that
  `FrameImage.Wrote` asks for. Rewritten records (`bald-eh-frame-rewrite`) and basic-block relaxation change more bytes.
- [FrameRelocated](../verification/aeneas/FrameRelocated.lean) says the same for a record with any number of relocations, such as one with a
  personality routine or an exception table. By `fields`, each field has the bytes of its relocation, and by `others`, every other byte
  stays. No two relocations may write the same byte.
- [FrameTable](../verification/aeneas/FrameTable.lean): the table that `bald_eh_frame_hdr::write` returns has the form that
  [UnwindRead](../verification/UnwindRead.lean) asks for, so the unwinder reads the same rows, in every kind of output.
- [FrameRoom](../verification/aeneas/FrameRoom.lean) is about the room that the layout leaves for the search table in `.eh_frame_hdr`
  (`bald-layout-unwind`). By `table_size_exact`, a table for fewer than 2^32 functions gets exactly the bytes of its header and rows. By
  `settle_exact`, the number of functions that the layout settled on replaces that of the collector, and the table stays.
- [FrameAttach](../verification/aeneas/FrameAttach.lean) is about the function that makes this room, `attach_eh_frame`. By `keeps`, it changes the unwind records only
  as `settle` does, so the fragments and their size are those of the collector.
- [FrameRooms](../verification/aeneas/FrameRooms.lean)`.rooms` says which sections it makes, with the functions of `bald_layout_script_types::own_sections` that
  [OwnSeats](../verification/aeneas/OwnSeats.lean) proves: `.eh_frame` gets the size of the records and `.eh_frame_hdr` that of the search table, and without
  `.eh_frame` there are no records. It assumes that no section has the name `.eh_frame` yet and that its type isn't SHT_NOBITS.
- [PltRecord](../verification/aeneas/PltRecord.lean) is about the record that Bald adds for its own x86-64 PLT (`bald-plt-unwind`). By `described`, its bytes are the
  header of GNU as, unless an input has that one, the distance to the header and the instructions for this kind of PLT. By `decoded`, these are the instructions of
  [SystemLinkPltFrames](../verification/SystemLinkPltFrames.lean), which find the caller from everywhere in the PLT. By `relocated`, the record gets the distance
  to the PLT and its size, if both fit in 32 bits. By `settled`, they fit once `Plan::hints` asks for no other layout. Left out: a PLT that is not aligned
  to 16 bytes, and the PLT with IBT that follows LLD. By `placed`, `place` returns
  the final bytes, their place in the file and the row of the search table. `write_plan` stores them there (`FramePlans.plans`), and [the claim about unwind
  data](claim-stages.md#unwinding) holds with them (`FramePlt.owns`).
- [IpltRecords](../verification/aeneas/IpltRecords.lean) is about the words of `.igot` and their relocations (`Igot` in `bald-iplt-table`), for which the writer of the stubs and both writers
  of the relocations ask. By `record_exact`, the relocation is for the word that the stub with the same number jumps through, and gives the address of its resolver. By `runs`, a call to
  the stub then runs the function that the resolver chooses, as the claim about whole links says it. Assumed: the file has the stub and the relocation, and the list of resolvers has the address of
  the function at this place.
- [IpltSlots](../verification/aeneas/IpltSlots.lean) is about the table of indirect functions (`bald-iplt-table`), whose resolvers a static program runs
  before `main`. By `try_add_exact`, each target has one slot and each slot one target, in the order in which they were added.
  By `byte_offset_exact`, the offset of a slot does not overflow. Still to show: that the relocation scan adds every function that needs a
  resolver, and that the writer fills the slots in this order.
- [IpltJump](../verification/aeneas/IpltJump.lean): by `jumps`, a stub of an indirect function on x86-64 (`x86_64_iplt_jump`) is code that jumps to the address
  in its word, as the claim about whole links says it (`Layout.Jumps`), wherever the loader puts the output. By `disp32_exact` in
  [StubReach](../verification/aeneas/StubReach.lean), the check that Bald makes before it writes the stubs passes exactly if all of them reach all words. Left out:
  the stubs of `-z retpolineplt`, which the claim does not have. By `entered`, the claim's own test of a PLT entry (`Case.entry`) finds the word of such a stub. Not translated: `write_iplt`, which copies each stub to its place.
- [PltWriter](../verification/aeneas/PltWriter.lean) is about the writer of `.plt`, `.plt.sec`, `.got.plt` and their relocations on x86-64 (`bald_x86_retpoline::plt`), with IBT and
  without. By `written`, it stores the start of the PLT and the pieces of each entry, for any number of entries, and changes nothing else. By `present`, all of them are there at the end.
  By `called_exact` and `waits`, the claim's own tests (`Case.entry`, `Case.lazily`) then find the word of each entry, and that this word leads to the loader until the first call. By
  `contract`, these are the bytes of `DynPltX86`, whose theorems follow a call through them. The writer stores through a trait, `Image`. The proof assumes that `put` stores its bytes, as for a
  slice (`stores_slice`). Assumed too: the sections do not overlap in the file, and all code reaches all words, which `check_x86_64_reach` tests (`PltReach` below). By `witness`, the conditions on places can hold together. `written` and `present` hold for x32 too, with its smaller relocations. The rest is
  about x86-64. Not translated: `write_x86_64` in `bald-output-dyn-tables`, which reads the places from the layout, and its test that x32's numbers fit in 32 bits (see `four_value`).
- [PltCalls](../verification/aeneas/PltCalls.lean): by `delivers`, after `bald_x86_retpoline::plt::write` each call through the PLT of x86-64 runs the function whose dynamic symbol the entry has, as
  the claim about whole links says it (`Case.calls`), in every file that keeps these bytes. Assumed: the sections are mapped at their addresses, and the code is read-only and
  reaches the words; the dynamic section names the relocations, behind which no copies follow; functions are bound at the start, or the loader finds its two words of the GOT empty. By `example_calls` in
  [PltCallsWitness](../verification/aeneas/PltCallsWitness.lean), a small program with lazy binding meets all of this. [FileRows](../verification/aeneas/FileRows.lean) is about the claim's reader: by `tables`,
  it finds exactly the rows of the tables that the dynamic section names, and by `last`, a row of the PLT's table decides what the loader writes to its word.
  By `stub`, a call to a stub of `.iplt` runs the indirect function whose resolver the relocation of its word names.
- [PltReach](../verification/aeneas/PltReach.lean) is about that test, in `bald-output-dyn-tables`. If Bald goes on, the distances from both ends of the code to both ends of the words fit in
  32 bits, for `.plt` and for `.plt.sec` (`check_fits`), and it refuses no other link (`check_passes`). By `reaches`, this is what `PltWriter` assumes, if the sections have room for the entries.
- [PropertyFold](../verification/aeneas/PropertyFold.lean) is about the processor features, such as IBT, that a program promises to support (`bald-gnu-property-fold`). By `shared`, it has
  a bit exactly if each input has it in one of its notes. By `claimed`, with the bits that the command forces these are the features that the claim asks for (`SystemLink.features`).
  Assumed: the notes come in the order of their files, and say what the claim reads in each file.
- [PropertyMerge](../verification/aeneas/PropertyMerge.lean): By `merges`, sorting the words of all inputs by the class of their property (`Merged::add` in `bald-gnu-properties`) keeps exactly this fold for the
  features, whatever other properties there are. `merge` around it is not translated ("Cannot join branches with a non-fixed parent abstraction"). It reads the notes in parallel, puts them in the order
  of the inputs, counts those with code and adds the bits that the command forces.
- [PropertyRead](../verification/aeneas/PropertyRead.lean) is about reading them from an object (`read` in `bald-gnu-property-metadata`). By `words_read`, Bald keeps every property with a word,
  in order, from any section that is a sequence of well-formed notes (`Notes`), also several notes and those of other owners. By `features_read`, the feature bits among them are those that the Lean linker
  reads (`featureBits`), and by [ObjectFeatures](../verification/ObjectFeatures.lean), the object has a feature exactly if one of its sections does. This is GNU mode, for 64-bit little-endian sections that are aligned to 8 bytes. LLD mode also refuses a section with a partial note at its end. Of a malformed
  section, Bald reads nothing and warns, and nothing is proved. [PropertyReadExample](../verification/aeneas/PropertyReadExample.lean) has a section with two notes.
- [PropertyNote](../verification/aeneas/PropertyNote.lean) is about the note that Bald writes (`properties_note` in `bald-output-notes`). By `note_written`, it is a header and the merged properties in
  order. By `note_seen`, a loader reads the merged feature bits from it, as the claim says (`Case.promised`), if the file has the note where `PT_GNU_PROPERTY` and a `PT_NOTE` say. The program in
  [PropertyNoteExample](../verification/aeneas/PropertyNoteExample.lean) meets this. The entry `output-content` has the proof, since `output-notes` leaves the bytes of a property open
  for the proofs about headers. LLD mode writes fewer kinds of properties in the same form.
- [GotEntries](../verification/aeneas/GotEntries.lean) is about the words of the GOT for thread-local variables (`bald_got_types::words`). For each kind of entry this decides whether the
  linker stores a number or the loader writes one, and which. The writer of the GOT and the one of the relocations both ask it, so they can't disagree. By `thread_offset`, `index`, `own_index`
  and `descriptor`, the words then hold what the claim asks of such a slot (`Spots.holds`), in programs and shared libraries. Assumed: the file has these numbers and relocations, and the start of the
  block and the thread pointer are those of its thread-local segment. An optional name that nothing defines counts as address 0 in the code for the relocations and as missing in the code for the
  stored words; both give the same word. [GotWords](../verification/aeneas/GotWords.lean) has the claim's side, also for addresses: which relocation or number makes a word right. By `listed`,
  a relocation of the file fills its word unless a copy goes to the same address.
- [TlsRecords](../verification/aeneas/TlsRecords.lean) is about the relocations for thread-local entries of the GOT (`tls::Slots::records` in `bald-output-dyn-records`), on every architecture.
  For each kind of entry it says which of the two words get one, with which symbol, type and addend: `offset`, `negated`, `block`, `pair`, `single`, `descriptor`, `signed` and `nothing`. By `later`,
  a descriptor is left out of one round only if it is in the other. Assumed: the lookups of symbol and address return. The loop that writes them is not translated;
  [FlowSlots](../verification/aeneas/control/FlowSlots.lean) checks its compiled code.
- [GotStores](../verification/aeneas/GotStores.lean) is about the numbers that Bald stores in the GOT (`got::Slots::stored` in `bald-output-content-tables`), on every architecture. For each kind
  of entry it says which of the two words get a number, and which: `address`, `offset`, `negated`, `block`, `pair`, `single` and `left`. The quick ways to write many addresses use `target` and
  `value`. In a program at a fixed address on x86-64, the words then hold what the claim asks for (`address_held`, `offset_held` and `pair_held`). By `example_words` in
  [GotStoresExample](../verification/aeneas/GotStoresExample.lean), a file of 224 bytes has such words. Assumed: no target has a memory tag, and nothing changes these words later (`Put`). Not translated:
  the loops that put the numbers into the file, and the reserved words at the start of the GOT.
- [GotSpan](../verification/aeneas/GotSpan.lean) is about a shortcut of the same writer: if `GotTable::thread_offset_span` finds that the loader fills each entry with a distance from the thread
  pointer, Bald writes nothing. By `span_left`, `stored` has no number for any of these words either, if the question that `write` asks is right (`right`).
- [GlobalSets](../verification/aeneas/GlobalSets.lean) is about `GlobalSet` in `bald-layout-types`, by which the writers ask whether a name is in a list: names that the loader binds (`imports` in
  `GotStores`), those with a canonical PLT entry, exported ones. Whether Bald makes a hash set or a table with a byte for each name, the set has exactly the names of the list (`slice_has`, `indices_have`),
  and Bald gets one for every list of names of the link (`slice_made`, `indices_made`). The proofs that use such a set still assume its answers. In the model, `Arc` is the value in it.
- [GotFilled](../verification/aeneas/GotFilled.lean) joins `GotStores` with `TlsRecords`: on x86-64, each thread-local entry holds what the claim asks for, in programs, PIEs and shared
  libraries (`offset_filled`, `pair_filled`, `single_filled` and `descriptor_filled`). By `address_filled`, so does a word whose address moves with the file, by a
  relocation of its own or by the packed table, which counts on the stored number. Two crates write the numbers and the relocations, and they agree on who fills which word. By `example_filled` in
  [GotFilledExample](../verification/aeneas/GotFilledExample.lean), this holds for a small shared library. Assumed: the file has the numbers (`Put`) and the relocations (`Listed`), and both crates
  find the same variable (`Meant`) and module (`Same`). For the packed table: the loader reads it from the file, and it has the word (`Packed`). Entries with an addend are left out, because on x86-64 the claim has no slot for them.
- [PackedSlots](../verification/aeneas/PackedSlots.lean) is about the words of the GOT that Bald puts into the packed table of relocations (`GotSlots::site` in `bald-relr-collect`), on x86-64.
  By `partition`, each word whose address moves with the file has either an ordinary relocation (`GotRecords`) or a place in the table. By `example_partition` in
  [PackedSlotsExample](../verification/aeneas/PackedSlotsExample.lean), its assumptions hold for one word. Assumed: both crates know the same about the target. Not translated: the loops over the entries.
  That the encoded table gives back the same places is `ordinaryLoader` in [RelrLoader](../verification/aeneas/RelrLoader.lean).
- [GotRecords](../verification/aeneas/GotRecords.lean) is about words of the GOT with addresses in the file on x86-64 (`got::Slots::recorded` in `bald-output-dyn-records`). By `recorded`, a
  word gets a relocation of its own exactly if its target's address moves with the file, no relocation by name sets the word and it is not in the packed table; the addend is the target's
  address. By `moved`, the word then holds what the claim asks for (`Spots.holds`), if the file has this relocation or the packed table has the word. Not shown: that the scan sets the
  flags as the claim's `immobile` wants (123), that the loop in `write_relative` puts these relocations into the file, and which words the packed table has.
- [FrameSpans](../verification/aeneas/FrameSpans.lean) proves that the header plan counts FDEs at distinct addresses if
  it is certain. By `counts` and `covers`, the FDEs of a run start in increasing order inside one input section, in the
  span that the run gives; for GNU, their code does not overlap either. By `grows` and `pushed`, a span that takes in
  another one still holds its FDEs in order. `extend` checks the section of the span, so the hash map that finds it need
  not be right. By `distinct`, if `apart` accepts the sorted ranges of all spans, all addresses differ. It is not proved
  that `Tracker` in `bald-eh-frame-plan` starts a run when the symbol changes, that `classify` gives the right input
  section, or that `needed` in `bald-layout-settle` passes the range of each span.
- [FrameRelocs](../verification/aeneas/FrameRelocs.lean) checks which relocations `walk::records` gives to a record of
  an input `.eh_frame` (`relocs::inside`), and the check after its walk (`relocs::ordered_after`). By `shares_exact`,
  if the check passes, each record has all relocations inside it and no other, also if the table is out of order. By
  `in_order_passes`, a table in order passes. It assumes that the walk visits adjacent records from offset 0
  (`Walk`) and that `Source` gives the offsets of the table.
- [FrameCursor](../verification/aeneas/FrameCursor.lean) proves the same of `Cursor::take`, by which `Renderer` in
  `bald-output-eh-record` chooses the relocations that it applies to a record, whatever records it wrote before. The
  table must be in order; `Renderer` sorts those that the walk found out of order.
- [FrameCies](../verification/aeneas/FrameCies.lean) checks how `walk::records` finds the CIE of an FDE. By
  `owner_exact` and `find_exact`, it is the one at the offset that the FDE's pointer means, also through the shortcut
  for the first and last CIE. This takes the hash map to have each CIE at its own offset. By `keeps_owner`, an FDE
  still names its CIE after `retain_live_cies` drops unused ones, if `Vec::retain` keeps the order (`survivors`).
- [FrameRetained](../verification/aeneas/FrameRetained.lean) checks all of `retain_live_cies` (`bald-eh-frame-collect`), which GNU
  mode calls once it has dropped an FDE. By `retained`, the records that go are exactly the CIEs that no FDE names. The
  others keep their order and their fields, and the key of the CIE that each one names.
- [FrameLive](../verification/aeneas/FrameLive.lean): an FDE stays exactly if the section of its code's symbol is not
  dropped. The answer remembered for the last symbol changes nothing. It assumes the lookups of the input, which `FrameSource.asks` proves.
- [FrameTouches](../verification/aeneas/FrameTouches.lean) derives the field `touches` of `Unwound`, if the writer
  changes the image only through slices of its two output sections. `write_eh_frame` checks this for the records. The
  header's slice has the rows that the plan reserves, and generated PLT records go where the plan puts them;
  that these lie inside is assumed.
- [FrameClaims](../verification/aeneas/FrameClaims.lean) proves the claim of stage 88, `UnwindClaim`, by `claim`. Its
  assumptions, `Supplied`, are [listed here](lean-linker-roadmap.md#stream-10-rust-equivalence). There is no example yet for which they hold together.
  [`UnwindBald.claim`](claim-stages.md#unwinding), which has two, is meant to replace it.
- [FrameImage](../verification/aeneas/FrameImage.lean) joins these. By `image`, if the reference
  encodes some CIEs with their live FDEs, and Bald keeps that order, its `.eh_frame` and `.eh_frame_hdr` hold every
  cell that the reference writes. Bald keeps the order of the inputs, where the FDEs of a shared CIE are
  often apart. By `image_in_any_order`, each record is then as the reference writes it for that place, and the
  search table lists the same ranges in the same order.
  [Stream 10](lean-linker-roadmap.md#stream-10-rust-equivalence) lists what this assumes of the
  Rust between the proved functions.
- [FrameWalk](../verification/aeneas/FrameWalk.lean) proves which files the reference's own reader of unwind records,
  `Frames.Stream.read`, accepts, and what it returns for them.
- [FrameIndexed](../verification/aeneas/FrameIndexed.lean) joins the two. By `written`, if a file has the records and the
  header that Bald's writer makes, and program headers for both, the reference finds exactly one correct
  entry for each live function (`Frames.Audit.Indexed`). The reader knows only one CIE, that of GNU as for `zR`,
  and refuses a CIE that is directly followed by another or by the end. `Regular` states this.
- [FrameLoads](../verification/aeneas/FrameLoads.lean) derives the program headers that `written` needs
  from loads that keep clear of each other. [FrameStages](../verification/aeneas/FrameStages.lean) derives those from the
  claims of stages 85 and 89. By `mapped` in [FrameLoaded](../verification/aeneas/FrameLoaded.lean), those claims lead
  to `FrameIndexed.Loaded` if the first output section has room for the records and four zero bytes and the second one
  for exactly the rows. By `reaches`, all distances in the index then fit, unless the program is `Wide`.
- [FrameFieldStore](../verification/aeneas/FrameFieldStore.lean): `position` finds the fields that lie in their record,
  and `EhReloc::store` puts the reference's bits there. `wrote` derives `FrameImage.Wrote` for an FDE from what
  `FrameStores` says of the loop.
- [FrameWriteRun](../verification/aeneas/FrameWriteRun.lean) proves `write_run` in `bald-output-eh-record` as it ships, for an
  x86-64 link of any kind that deletes no code. By `run_exact`, each record gets its bytes at its place, and the rows of the table come in the
  order of the records. By `placed_exact`, a run leaves the records of `FrameImage.Placed` and the rows that the
  reference expects, or an error. By `runs_join`, the runs of several threads together leave what one run would. `Source` says what each record needs: `section_target` gives the relocation of its code
  address that address, and its other relocations have type 0. The parts are `Stores::store`
  ([FrameRender](../verification/aeneas/FrameRender.lean)), `Fde::finish` ([FrameFinish](../verification/aeneas/FrameFinish.lean)), the
  choice of relocations ([FrameTake](../verification/aeneas/FrameTake.lean)) and `render`
  ([FrameWriter](../verification/aeneas/FrameWriter.lean)). `Linked` says that the functions of other crates, which have
  translations of their own, are the shipped ones.
- [FrameWritten](../verification/aeneas/FrameWritten.lean) says what `render` writes for records with any number of relocations, such as those of C++ functions with
  an exception table, in every kind of output. By `cie_exact` and `fde_exact`, a record has its input's bytes, each field has the value that the Lean linker gives
  it, an FDE has the distance to its CIE, and the table gets the address of its code. By `written` ([FrameWrittenRun](../verification/aeneas/FrameWrittenRun.lean)),
  `write_run` leaves each of them at its place, or returns an error. By `witness` ([FrameWrittenWitness](../verification/aeneas/FrameWrittenWitness.lean)), all hypotheses
  of `written` hold together for a header and a frame description. By `reads_code`, the Lean linker reads that address back in the encoding of
  all usual compilers. The step for one relocation is in [FrameFields](../verification/aeneas/FrameFields.lean), for all relocation types that x86-64 has there except
  `R_X86_64_PC16` and `R_X86_64_GOTPCREL`. By `copied` ([FrameCopied](../verification/aeneas/FrameCopied.lean)), such a record is a copy of the input's in the
  sense of [the claim](claim-stages.md#unwinding), if all its references are distances or addresses of 32 bits. By `listed` ([FrameListed](../verification/aeneas/FrameListed.lean)), the claim finds the record of
  a function that `write_run` wrote, with its header and the address of the code. By `laid` ([FrameLists](../verification/aeneas/FrameLists.lean)), all records that `write_run` wrote
  are what a reader finds from the start of the section on, which `lists_of_filled` asks for. Assumed: no record gets another encoding than in its input, and in position-independent output no field holds an address itself.
- [FrameSplit](../verification/aeneas/FrameSplit.lean) and [FrameThreads](../verification/aeneas/FrameThreads.lean) prove `write_records`, which
  shares the records among threads. By `cut_exact`, the runs have all records in order, and each run its part of the section. By `records_exact`,
  every record then has its bytes and the table gets the rows in order, or some record could not be written. By `threads_exact`
  ([FrameThreadPlaces](../verification/aeneas/FrameThreadPlaces.lean)), that is what `placed_exact` says of one run. `Shared` lists the assumptions.
- [FrameSections](../verification/aeneas/FrameSections.lean) proves `write_eh_frame` in `bald-output-apply-eh` for a link without PLT records. By `placed`,
  the file gets what `write_records` and `bald_eh_frame_hdr::write` return, each in its section, and zeros after a table that is
  shorter than its room. Nothing else changes (`holds`). By `reached` ([FrameHeaderReach](../verification/aeneas/FrameHeaderReach.lean)), a header
  is only written if a signed 32-bit offset leads to each of its addresses. The same holds for a record and its code (`Reaches` in `threads_exact`). By `stored` ([FrameStored](../verification/aeneas/FrameStored.lean)), the file
  has what `FrameClaims.Stored` asks for, and all distances in it fit. By `completed`, `write_eh_frame` succeeds if they do. These are the parts `sound` and `complete` of
  `FrameClaims.Writer` for one call. `Settled` lists what they take from layout, and `Sourced` what they take from the collector. By `found`
  ([FrameServed](../verification/aeneas/FrameServed.lean)), the writer finds the bytes and the code address of each record that the collector kept. So by `joined`
  ([FrameJoined](../verification/aeneas/FrameJoined.lean)), `Writer` holds for a link with an index and at least one live function if layout passes on what `collect_with_policy` returned.
  [FrameHeadless](../verification/aeneas/FrameHeadless.lean) does the same without an index, and [FrameBare](../verification/aeneas/FrameBare.lean) for a link without records.
  [FrameOrdinary](../verification/aeneas/FrameOrdinary.lean) covers ordinary mode, where the reference checks the records but leaves them out of the program.
  By `gave`, each unwind section that the reference takes in a static link has readable records or is an end mark. `sizes` gets from this that the collector succeeds, in both modes.
  [FrameObject](../verification/aeneas/FrameObject.lean) has an object file of 688 bytes that the reference accepts. By `gathers`
  ([FrameCollectedWitness](../verification/aeneas/FrameCollectedWitness.lean)), the hypotheses of `reference_records` hold together for it. By `collected_written`
  ([FrameServedWitness](../verification/aeneas/FrameServedWitness.lean)), so do those of `found` and `threads_exact`, for the records that the collector returned.
  By `shipped` and `delivers` ([FrameShippedWitness](../verification/aeneas/FrameShippedWitness.lean)), `Shipped` holds for a stage that runs `write_eh_frame` on this
  link, and the stage writes the record and its index into a file of zeros as `FrameClaims.Stored` asks.
  There is no such example yet for `joined` and the other theorems that give `Writer` (`bare`, `marked`, `unindexed`, `ordinary`, `sizes`), nor for `shipped`, which takes the stages as given. So what they assume of the other
  stages could still contradict itself. [`UnwindBald.claim`](claim-stages.md#unwinding) is meant to replace them.
- [FrameInputs](../verification/aeneas/FrameInputs.lean): the FDEs that the reference takes from the inputs satisfy
  `Regular` when they all follow one shared CIE, as they do in Bald's output.
- [FrameCovers](../verification/aeneas/FrameCovers.lean): each of these FDEs lies in one live, executable
  section, which contains its whole range. This is `covers` in `UnwindClaim`.

For Mach-O, `--format macho` reads [crates-aeneas-macho.toml](../scripts/crates-aeneas-macho.toml)
and [crates-aeneas-macho-mutations.tsv](../scripts/crates-aeneas-macho-mutations.tsv):

- [MachoChainWords](../verification/aeneas/MachoChainWords.lean): `pack` and
  `pack_arm64e` give the reference's word for every pointer, and refuse
  exactly the targets that it refuses.
- [MachoChainLinks](../verification/aeneas/MachoChainLinks.lean): an addend
  stays in the word when the reference keeps it there, a stride is accepted
  when it fits, and a patch that takes a word apart and joins it with another
  stride gives the reference's word for the same pointer and that stride.
  [MachoChainAuth](../verification/aeneas/MachoChainAuth.lean): `decode_auth` reads the
  signing scheme that the reference reads.
- [MachoChainImports](../verification/aeneas/MachoChainImports.lean): an import
  record has the reference's bytes.
  [MachoChainFormat](../verification/aeneas/MachoChainFormat.lean): the table's
  format is the narrowest in which the reference can write every record.
- [MachoChainWhole](../verification/aeneas/MachoChainWhole.lean): the bytes of
  the whole table, and [MachoChainRead](../verification/aeneas/MachoChainRead.lean):
  the reference's reader finds the imports, page starts and pointers in them.
- [MachoChainedSegment](../verification/aeneas/MachoChainedSegment.lean): the page
  starts of a segment are the reference's, the image changes by exactly the
  reference's words, and following the chains gives back the pointers. Format 1,
  for arm64e on releases before macOS 12, is not in the reference's reader, so for
  it only the words and starts are proved.
- [MachoChainReplace](../verification/aeneas/MachoChainReplace.lean): the table that
  a patch makes when it adds imports is the reference's for the same segments and
  the longer list, so the same theorem reads it back.
  [MachoChainPatchRows](../verification/aeneas/MachoChainPatchRows.lean) reads the old
  records and changes their strength, and
  [MachoChainRelink](../verification/aeneas/MachoChainRelink.lean) links the pointers of
  a patched page as the reference does.
- What a patch does with the pages of a segment, from `bald-macho-incr-chain-pages`.
  [MachoPageChains](../verification/aeneas/MachoPageChains.lean): the iterator gives the starts of a
  page, from its word or from its list up to the marked end, and an error if the list leaves
  the record. [MachoPageGrow](../verification/aeneas/MachoPageGrow.lean): for any table, if `grow` gives a
  segment more pages, only its record changes. The positions of everything behind it move by
  the same distance, and a new record goes before those of later segments.
  [MachoPageKept](../verification/aeneas/MachoPageKept.lean): the old pages keep their chains and
  the new ones have none. The reference has no pages with several chains, so the
  theorems define them. They need a 64-bit host.
- `extend` in `bald-macho-incr-chain-imports` and
  `rechain` in `bald-macho-incr-tables` choose the inputs of the proved functions with
  hash maps and B-trees, which Aeneas does not translate.
- `build_impl` in `bald-macho-chained`, which numbers the imports, sorts the
  pointers and splits them among segments and threads, is not translated: it uses a
  hash map's entry API, a stable sort by key and Rayon. It writes no bytes itself.
  It gives the proved functions at most 2^24 rows, or fails.
- [MachoTrieWrite](../verification/aeneas/MachoTrieWrite.lean) and
  [MachoTrieNodes](../verification/aeneas/MachoTrieNodes.lean): the functions of
  `bald-macho-trie-node` write numbers, labels and nodes of the export trie as the
  reference spells them. [MachoTrieSizes](../verification/aeneas/MachoTrieSizes.lean): the
  size that each node reserves is the number of bytes it fills.
  [MachoTrieExport](../verification/aeneas/MachoTrieExport.lean): the flags and the
  payload of an export are the reference's `exportBytes`.
- [MachoTrieLayout](../verification/aeneas/MachoTrieLayout.lean): nodes stand one after
  another without gaps, and every edge holds its child's position.
  [MachoTrieWhole](../verification/aeneas/MachoTrieWhole.lean): the reference's `Trie.read`
  finds every name of the tree in such a file, with its payload, and no other name.
- These theorems take the tree and the order of its nodes as given. `build_trie` in
  `bald-macho-dyld` makes them. It writes no bytes, and is not translated because its loop
  changes nodes that hold borrowed labels, which Aeneas reports as nested borrows.
  `encode_exports_in` divides the names and the nodes among threads with Rayon. The part
  that each thread writes is proved.
- `bald-macho-trie-splice` writes a changed node with the proved `append_node`. The code
  that finds the changed nodes and moves their children is not translated: it recurses
  through boxed nodes in vectors, with closures and iterator chains.
- A patch looks up single names with `lookup` in `bald-macho-incr-exports`.
  [MachoExportFind](../verification/aeneas/MachoExportFind.lean): for any bytes and any name, it
  answers what a walk with the reference's readers answers, and only the nodes on the way matter.
  If the reference can read the whole trie, that is the export listed under the name. This needs
  a 64-bit host, exports without re-exports or resolvers, and edges of one node that start with
  different bytes. [LebReference](../verification/aeneas/LebReference.lean) shows for any crate that Bald's
  unsigned LEB128 reader finds the reference's numbers.
- What a patch remembers of slots and stubs, from `bald-macho-incr-slots-state`.
  [MachoLocalSlots](../verification/aeneas/MachoLocalSlots.lean): a slot joins the last run of its
  owner exactly if it comes next and the count has room, and removing owners keeps the other runs
  in order. [MachoSelectorSlots](../verification/aeneas/MachoSelectorSlots.lean): a lookup finds
  exactly the stub that starts at an address, and counting references succeeds exactly if each is
  to a stub and no counter overflows. [MachoSelectorRuns](../verification/aeneas/MachoSelectorRuns.lean):
  the runs list any addresses once each in increasing order, the iterator gives them back, and
  `parse` accepts exactly the tables of complete runs. The fork's models of `sort_unstable` and
  `dedup` are assumed.
  [MachoSelectorDelta](../verification/aeneas/MachoSelectorDelta.lean): for any number of changed, new
  and removed objects, `selector_edits` in `bald-macho-incr-next` changes each stub's count by its uses
  in the new objects less its uses in the old ones. The hash map that
  collects the changes is outside the theorem.
- What a refused patch puts back, from `bald-macho-patch-saved`.
  [MachoSavedRecords](../verification/aeneas/MachoSavedRecords.lean): `saved` keeps all that an edit may
  change, and after any number of edits `undo` gives the first records. That an edit changes
  only a member's name and hashes is a hypothesis. The type `Edit` ensures it.
- The parts of `__LINKEDIT`, from `bald-macho-linkedit`.
  [MachoLinkeditPlace](../verification/aeneas/MachoLinkeditPlace.lean): the tables follow one another, the
  strings start at a multiple of eight, and the signature at a multiple of sixteen. The offsets
  are refused exactly if they exceed 32 bits.
  [MachoLinkeditPlan](../verification/aeneas/MachoLinkeditPlan.lean): the jobs that the threads get write
  each new byte of the image once. The code that runs the jobs is not translated.
- [MachoSegmentCommand](../verification/aeneas/MachoSegmentCommand.lean), from `bald-macho-commands`: a
  segment command and its section records, for any number of sections. The size in a record leaves
  out the private tail. In a 32-bit image a number that needs more bits is refused. For 64 bits,
  these are the bytes of `segmentRecords` in the reference, which has no 32-bit images. The
  theorem assumes that the records' names were cut to 16 bytes.
- The libraries that an image loads, from `bald-macho-dylib-plan`: one for each install name, which of them are weak, and which
  are left out. [The claim about links](macho-link-claim.md#libraries) lists the theorems.
- The whole header, from the same crate. If `write_commands` succeeds, the file starts with the header and the load commands
  that its input asks for, and keeps all other bytes (`commands_written` in
  [MachoCommandWhole](../verification/aeneas/MachoCommandWhole.lean)). The modules before it have one theorem for each writer:
  [MachoCommandPuts](../verification/aeneas/MachoCommandPuts.lean),
  [MachoCommandSegments](../verification/aeneas/MachoCommandSegments.lean),
  [MachoCommandWriter](../verification/aeneas/MachoCommandWriter.lean) and
  [MachoCommandHeader](../verification/aeneas/MachoCommandHeader.lean).
  [MachoHeaderStage](../verification/aeneas/MachoHeaderStage.lean) goes on to
  [the claim about links](macho-link-claim.md#header-and-load-commands), and [MachoReadableStage](../verification/aeneas/MachoReadableStage.lean) proves that
  [the file can be read](macho-link-claim.md#reading-the-file). Both are about 64-bit images that dyld loads, without the
  options in `Plain`.
- [MachoRpath](../verification/aeneas/MachoRpath.lean), from `bald-macho-core`: the command for a run
  path of any bytes has the reserved size and the reference's bytes.
- The arm64 and x86-64 relocations, from `bald-macho-reloc-field`, `bald-macho-reloc-target` and
  `bald-macho-read`. [Mach-O relocations](macho-link-relocations.md#balds-own-code) lists the theorems,
  such as [`instruction_symbol`](../verification/aeneas/MachoRelocArm64.lean), and what has none.
- [MachoInputWhole](../verification/aeneas/MachoInputWhole.lean), from `bald-macho-input` and the crates that it reads with: the sections, relocations and
  symbols of an object are the ones that the Lean linker reads ([what differs](macho-link-claim.md#reading-objects)). The proofs read a successful run backwards
  ([ParseRun](../verification/aeneas/ParseRun.lean)): each step of the Rust has succeeded and so has each step of the Lean linker, so refusals need no theorem.
  [MachoInputOthers](../verification/aeneas/MachoInputOthers.lean) does the same for hints, options, data in code and platforms.
  Aeneas took too long for the whole parser in one function. Now each load command and each check has its own, which made parsing 0.4 % cheaper.
- [MachoCutSplit](../verification/aeneas/MachoCutSplit.lean), from `bald-macho-atoms` and `bald-macho-atom-cut`: the pieces that Bald cuts the sections of an object into are
  [runs of the Lean linker's](macho-link-claim.md#cutting-sections-into-pieces) (`read_split_ok`). For the cutting (`cut_ok` in MachoCutWhole) the offsets don't matter, and each step
  has a module: `order` and `number` (MachoCutNumber), `protect`, `retarget`, the two ways to give out relocations (MachoCutShare), `rebuild` and `place_symbols`. For the offsets, there is one
  about records (MachoCutRecords) and one about symbols (MachoCutSymbols). [MachoCutLoops](../verification/aeneas/MachoCutLoops.lean) has the general lemmas about loops over
  `iter_mut` (`Walked`). `number` stops at 2^24 pieces, so no theorem needs an assumption about their number.
- [MachoFatChoice](../verification/aeneas/MachoFatChoice.lean), from `bald-macho-fat`: which slice of a
  universal file a link takes, for any number of slices that lie in the file. The reference reads
  the same bytes for it.
- [MachoDylibKeep](../verification/aeneas/MachoDylibKeep.lean), from `bald-macho-dylib-plan`: which
  unused libraries go, and that the rows and numbers of the others still match. The update of the
  import map is outside the theorem.
- `bald-macho-opcodes` writes the opcodes for releases before chained fixups.
  [MachoOpcodeRebase](../verification/aeneas/MachoOpcodeRebase.lean),
  [MachoOpcodeBinds](../verification/aeneas/MachoOpcodeBinds.lean) and
  [MachoOpcodeWeak](../verification/aeneas/MachoOpcodeWeak.lean): the bytes of each
  stream, for any number of pointers.
  [MachoOpcodeReads](../verification/aeneas/MachoOpcodeReads.lean) and
  [MachoOpcodeBindReads](../verification/aeneas/MachoOpcodeBindReads.lean): the
  reference's reader finds in them exactly the pointers, imports and definitions that
  the writers were given. For the rebases this holds for 64-bit pointers, the only ones
  that the reference reads, and for the binds from library -3 on.
  [MachoOpcodeSorted](../verification/aeneas/MachoOpcodeSorted.lean): if the pointers and
  definitions are sorted by name, so are the names in the weak stream.
  [MachoTableReads](../verification/aeneas/MachoTableReads.lean) is about the callers in
  `bald-macho-dyld`: a reader finds the rows that they get, in whatever order. This entry has the
  writers too, since a type can only be shared by entries whose crate doesn't define it.
- The catalog's model of `<` on byte slices compares the first bytes that differ, then the
  lengths. A loop over the bytes needs no model, but made the weak stream slower to write.
- `encode_function_starts` in `bald-macho-dyld` is neither a fixup nor part of the trie,
  and has no theorem yet. The reference for it is `MachoLinkRuntimeStarts`.
- Aeneas rejects a loop that borrows an element which itself holds borrows ("Cannot
  destructure a projected shared borrow"). The loops of these crates pass the slice and the
  index to a helper function instead.

[MachoBytes](../verification/aeneas/MachoBytes.lean) relates writes into a Rust slice to
the byte lists of the Mach-O reference, and
[MachoWords](../verification/aeneas/MachoWords.lean) gives the words that its arm64
relocations store.

- [MachoStubReach](../verification/aeneas/MachoStubReach.lean): Mach-O import and
  selector stubs reach their slots from any address, at any offset of the output,
  and change no other byte. [LeFields](../verification/aeneas/LeFields.lean) reads
  back the words they write.
- [MachoStubTable](../verification/aeneas/MachoStubTable.lean): for addresses
  below 2^63, the arm64 and x86-64 import stubs are the bytes that
  `MachoLink.Tables.stub` lists, and both refuse the same slots.
- [MachoSelectorStub](../verification/aeneas/MachoSelectorStub.lean): the reference
  has no selector stubs, so each field holds what the reference's relocation
  would store there. The compact arm64 stub is refused exactly when one of its
  relocations is. The reference has no 32-bit ARM either, so the theorems for
  those stubs give the address that the instructions compute.
- [MachoThunk](../verification/aeneas/MachoThunk.lean): the reference has no branch
  thunks either. At any address, the words of a thunk are what the reference's
  branch or page relocations store, and `encode` refuses a thunk exactly when
  they do. A branch goes straight to its target exactly when its own relocation
  fits.
- [MachoSeal](../verification/aeneas/MachoSeal.lean): `encode` writes the bytes of
  `MachoLink.Tables.writeSignature`, and refuses what it refuses. It also refuses
  a limit past the end of the file.
- [MachoPageHash](../verification/aeneas/MachoPageHash.lean): if Bald's SHA-256 is
  the reference's, so is each page hash. `page_hashes` gives the reference's hashes on any number of
  [threads](#parallel-code), and hashing an edited range of pages again
  gives the hashes of the whole new file. Links hash pages in pairs, with the same results
  ([MachoPagePairs](../verification/aeneas/MachoPagePairs.lean)).
  [MachoZeroPage](../verification/aeneas/MachoZeroPage.lean) computes the
  reference's hash of a page of zeros, which Bald stores as a constant.

These parts of the three crates have no theorem:

- `bald_sha256::sha256` uses the processor's SHA instructions, which do not
  translate. Its tests check known digests and compare it with the scalar version.
- `bald_macho_thunks::route` writes `encode`'s bytes through `ImageMut`, a raw
  pointer, and finds the thunk in a hash map. The planner that assigns thunks uses
  hash maps too.
- The rest, such as `watched`, `zero_ranges` and `changed_hash_slots`, writes no
  output bytes. It chooses which thunks to reserve and which pages to hash or
  leave as holes.

For PE, `--format pe` reads [crates-aeneas-pe.toml](../scripts/crates-aeneas-pe.toml)
and [crates-aeneas-pe-mutations.tsv](../scripts/crates-aeneas-pe-mutations.tsv).
[PeBytes](../verification/aeneas/PeBytes.lean) turns a Rust buffer into the bytes
and memory of the [PE reference](link-pe.md), whose loader then reads what Bald wrote:

- [BaseBlocks](../verification/aeneas/BaseBlocks.lean): `.reloc` is byte for byte
  what the reference writes for the same fields, for any number of them, and a
  loader finds each field with its type. The only refusals are an address over
  32 bits, a type over four bits and a block over 4 GiB. It starts from sorted
  sites.
- [BaseSort](../verification/aeneas/BaseSort.lean): `build_reloc` writes those blocks for
  the sites in address order, whatever the schedule of its [parallel sort](#parallel-code).
  Sites with one address keep their order.
- [ImportTables](../verification/aeneas/ImportTables.lean): a loader reads the
  planned libraries, names, hints and ordinals back from the import table, and the same
  names from the slots, in all three ways to write it: a new table, one whose
  address tables are apart, and an overlay on a section with other contents. An overlay that fails
  changes nothing, and one that succeeds changes only its own parts. No plan
  makes the writers of new tables panic.
- [ImportPlanned](../verification/aeneas/ImportPlanned.lean) adds the planner (`planned_reads`): for a list of needed imports, the loader finds these and
  nothing else, each from its DLL, whose name may have other case, and each in the slot that the plan says. `aligned_reads` says the same after the table joined
  `.rdata` and moved a little to stay aligned (`align_tables`). They assume that names have no zero byte, that no symbol is listed twice, and that the
  image ends below 2 GiB. Detached address tables for ARM64EC are not covered.
  [ImportMixed](../verification/aeneas/ImportMixed.lean) proves the same for a table that has the rows of MinGW's older import libraries (`mixed_reads`): the loader reads those and goes on
  to Bald's (`behind`), and what is outside Bald's parts stays. It assumes that Bald's rows end before its slots, and those before the rest.
  [ImportLoaded](../verification/aeneas/ImportLoaded.lean) and [ExportLoaded](../verification/aeneas/ExportLoaded.lean) say the same of the finished file: if a section has the bytes
  of the table and the headers lead to it, [the claim's view of the file](pe-link-claim.md#stages) has the planned imports and exports.
  `planned_grants` in [ImportGranted](../verification/aeneas/ImportGranted.lean) says it in the words of [the PE claim](pe-link-claim.md#stages).
- [PeImportKey](../verification/aeneas/PeImportKey.lean): what Bald sorts the pieces of MinGW's older import libraries by. Between two pieces of a DLL are only pieces of
  the same one, by role: the front, the imports, then the end (`together`). It assumes that no name has a zero byte.
- [PeImportRole](../verification/aeneas/PeImportRole.lean): the DLL and the role of an object, by the symbols that it refers to and defines (`role_ok`), and the numbers that stand for the
  keys in the sort (`ranks_ok`). How `order` collects those symbols is not covered.
- [PeImportPieces](../verification/aeneas/PeImportPieces.lean): in Bald's order of sections the pieces of a DLL are next to each other, front, imports and end (`pieces`), and the imports have
  the same order in every table (`same_objects`). It assumes that all pieces come from archives, and that the sections of a table have one name.
- [ExportTables](../verification/aeneas/ExportTables.lean): a loader reads the DLL's
  name and each export's ordinal, names and address or forwarder back from
  the export table. [ExportRead](../verification/aeneas/ExportRead.lean) adds the planner (`table_reads`):
  the loader finds exactly one export for each entry that `plan_lld` or `plan_with` gets, with its number, name and target. It
  assumes that no name is listed twice, which only GNU mode allows, and that no exported address is zero or inside the table.
- [ChosenExports](../verification/aeneas/ChosenExports.lean): those entries are what [the PE claim](pe-link-claim.md#exports-that-are-asked-for-twice)
  leaves of all requests. There is one for each wish, with its name, target and number, and none for anything else, by the rules of
  LLD (`windows_ok`) and of GNU ld (`gnu_ok`). `windows_ok` assumes that the claim tells apart requests that Bald tells apart, which `plain_faithful` shows for requests without
  other names, as on x86-64. `gnu_ok` assumes that no request has `== name`.
  [ChosenAutomatic](../verification/aeneas/ChosenAutomatic.lean) adds definitions that nobody named, as `--export-all-symbols` does (`windows_all`, `gnu_all`). The first
  definition with a name gets it, unless a request has it that doesn't give way. LLD lets those give way that only an object made (`only_objects_ok`). It assumes that no request
  has another name in the table, and that one name leads to one symbol. Which definitions these are, `add_all_symbols` decides, and nothing is proved about that yet.
  [ChosenKillAt](../verification/aeneas/ChosenKillAt.lean) adds `--kill-at`. A name is cut as [the claim](pe-link-claim.md#exports-that-are-asked-for-twice) says (`cut_ok`), and of several
  that become one the first by spelling counts, whatever order the hash map has (`has_cut`). `windows_cut` and `definitions_cut` give `windows_all` what LLD's rules need, and `gnu_cut` has the
  rows for GNU ld. That `plan` calls these functions in this order is not covered.
- [AutoGnu](../verification/aeneas/AutoGnu.lean): if nobody names an export, `gnu_allows` in `bald-pe-auto-export` keeps back exactly the names and files that
  [the claim](../verification/PeLinkReserved.lean) reserves for the linker and the runtime under GNU `ld`'s name (`gnu_ok`). The names of files have no backslash, which Bald takes for a slash
  and the claim doesn't. Not covered: LLD's rule (`default_allows_for`), since Aeneas refuses `ends_with` with a string (reported to stream 157), and the options in `AutoExportFilter::allows`.
  [SplitChar](../verification/aeneas/SplitChar.lean) says what `splitOn` does with a character, for any proof about the claim's rules for text.
- [FastRelocs](../verification/aeneas/FastRelocs.lean): the short path for
  relocations that touch only their field writes the reference's value and
  records its base relocation, or changes nothing and leaves the field to the full path. The short form
  of loaded x64 fields is the one of their type. The callers choose the forms for DWARF, which
  the theorem describes but does not cover. SECTION fields of absolute
  symbols count `.reloc` once it exists.
  [FastFields](../verification/aeneas/FastFields.lean): the writers of one RVA or
  wrapping address do the same.
  [FinalSections](../verification/aeneas/FinalSections.lean): some debug sections are
  written again after `.reloc` is counted. Their SECTION fields do not
  grow twice, for any fields and any disjoint ranges in any order.
- [ResolvePeTarget](../verification/aeneas/ResolvePeTarget.lean): what a relocation of an object leads to is the place of the symbol, a number, or
  what a search for its name finds. [ResolveName](../verification/aeneas/ResolveName.lean) proves that search for any tables, as
  [PeLinkNames](../verification/PeLinkNames.lean) describes it. If the tables hold what they should, the result is
  [what the claim asks for](pe-link-claim.md#contents) (`target_right` in [ResolveMeant](../verification/aeneas/ResolveMeant.lean)). Lookups are arbitrary functions in
  the proofs. Dropped sections, addresses from an earlier link and error texts are left out.
- [StepCache](../verification/aeneas/StepCache.lean): the steps that a section's
  relocations share are never those of another section, even after the 32-bit
  generation wraps. A symbol keeps its first two types and refuses the
  others, which the caller puts in a hash map outside the proof.
  [SectionNumbers](../verification/aeneas/SectionNumbers.lean): a header number must
  fit 16 bits, while the field of an absolute symbol wraps. See also `FinalSections`.
- [GnuReach](../verification/aeneas/GnuReach.lean): GNU ld's overflow check refuses
  exactly the i386 and x64 fields that integer arithmetic puts out of reach, and
  its REL32 fast path stores the exact displacement or leaves the file alone.
- [FastThunks](../verification/aeneas/FastThunks.lean): the import thunks of
  x64, ARM64 and x86, and both forms of ARM64EC's check thunk, are fixed
  instructions with the values that the reference's relocations put in their
  fields. A refused thunk leaves the output unchanged.
- [DelayGranted](../verification/aeneas/DelayGranted.lean) is about the planner of delayed imports (`place`) together with the writers below. By `planned_grants`,
  the helper finds the imports that were asked for and nothing else, each in the slot that the plan says. It takes the groups that `group` of `bald-pe-import` makes, as
  translated there; `plan_for` only calls one with the result of the other. `/DELAY:UNLOAD` (`with_unload`) is not covered.
- [NeededImports](../verification/aeneas/NeededImports.lean) is about the list of needed imports (`Chosen` in `bald-pe-import-selection`). By `add_ok`, each row is a record of an
  import library, no symbol comes twice, and a function that is called by name gets a thunk. By `split_ok`, `/DELAYLOAD` splits the list by DLL.
  [NeededGranted](../verification/aeneas/NeededGranted.lean) shows that both planners may have such lists. Which names lead to an import (`import_of`) and which uses are looked
  at (`select_relocation_imports` in `bald-pe-write-symbols`) is not covered, nor are the sorts between, which only change the order.
- [ThunkJumps](../verification/aeneas/ThunkJumps.lean): the import thunks that `FastThunks` describes jump through their slots, as the PE claim reads code
  (`Output.through`). [LateCode](../verification/aeneas/LateCode.lean): the thunks and resolvers of delayed imports load the DLL of their slot (`Output.late`).
  Both are for x64, ARM64 and x86. They assume addresses below 2 GiB, and on x86 that absolute addresses have base relocations. What these patterns of instructions do
  is part of the claim, in [PeLinkMeaning](../verification/PeLinkMeaning.lean).
- [DelayTables](../verification/aeneas/DelayTables.lean): the reader of delay
  import directories, which is what the load helper sees, finds each
  library, its handle, its imports and the copy of its slots. Every slot starts at its
  thunk, and each thunk and resolver is the planned code with the values that the reference's
  relocations put in its fields, for x64, ARM64 and x86.
  [DelayLists](../verification/aeneas/DelayLists.lean): the exception rows are
  the bytes of the reference's `writeUnwind`, and the base relocations are
  exactly the fields that hold an address. `write` itself only allocates the
  buffers and calls the proved functions. What the resolvers' instructions do is not
  part of the theorem.

Smaller PE rules include the following.

- [ExtendedBits](../verification/aeneas/ExtendedBits.lean): the extended DLL characteristics hold
  exactly the bits asked for.
- [AutoBase](../verification/aeneas/AutoBase.lean): the automatic image base is a 64 KiB slot
  of GNU ld's range, chosen by the output's name. [SectionAt](../verification/aeneas/SectionAt.lean):
  the section search finds the first that holds the address.
- [PeOffsets](../verification/aeneas/PeOffsets.lean): `offsets_by_output` puts the contributions of each output section behind each other at multiples of their alignment, for any number of threads, and never fails if the sizes fit 64 bits.
  [PeAddresses](../verification/aeneas/PeAddresses.lean): output sections are in the given order, aligned and apart, also with a file mapping. 
  [PeAppend](../verification/aeneas/PeAppend.lean): what goes to the end of an output section, one thing or all of another section, is behind all that is there and aligned. All with the overflow checks on and off. [What they are for](pe-link-claim.md#places).
- [ModuleSizes](../verification/aeneas/ModuleSizes.lean): a module-definition file's sizes override
  only what they state. [ModuleNames](../verification/aeneas/ModuleNames.lean): the image and output
  names for any bytes.
- [GapPins](../verification/aeneas/GapPins.lean), [SlotReuse](../verification/aeneas/SlotReuse.lean)
  and [CommonArena](../verification/aeneas/CommonArena.lean): incremental links refuse a gap
  exactly when a pinned address is in it, reuse a slot exactly when it still fits, and keep common symbols
  aligned, inside the arena and apart from each other.
- [GapTake](../verification/aeneas/GapTake.lean): a section gets the first gap, in order of size,
  that holds it at the next aligned address, a quarter more room from 256 bytes on, and the
  rest of the gap goes back in order. This is for the sorted list of up to 64 gaps, not for the tree
  that replaces a longer one.
- [UnwindRows](../verification/aeneas/UnwindRows.lean): an incremental link reads back the
  exception records of exactly the functions that start in a range, from a table of any size.
- [IndexingOnly](../verification/aeneas/IndexingOnly.lean): only a ThinLTO link that stops
  after indexing passes its list and side outputs to the backend.
- [PseudoField](../verification/aeneas/PseudoField.lean): a 32-bit address may wrap only at the
  relocations that the table for MinGW's runtime lists, and gets its base relocation there.
- [ExceptionSort](../verification/aeneas/ExceptionSort.lean): `exceptions::write` in `bald-pe-image-metadata` always returns, puts the rows of
  the PE exception table in order and changes no other byte outside the room after it.
  [PeExceptionStage](../verification/aeneas/PeExceptionStage.lean): so [the exception stage](pe-link-claim.md#exception-rows) holds if the rows before were right.
- [ResourceFill](../verification/aeneas/ResourceFill.lean): a merged tree of PE resources has every entry that the writer got.
  [ResourceRead](../verification/aeneas/ResourceRead.lean): so Windows finds those resources with their data.
  [ResourceMatch](../verification/aeneas/ResourceMatch.lean): Bald reads the same resources from an object as the Lean linker.
  [ResourceStore](../verification/aeneas/ResourceStore.lean) is for writers that fill fields in later: it says which bytes still wait, so what is final needs no other argument.
- [HeaderWrites](../verification/aeneas/HeaderWrites.lean): if the PE header writer succeeds, every
  field of the options and every data directory is where the format puts it, for any sections
  and DOS program. The theorem does not say what the names of sections and the totals of
  code and data hold. So Windows reads [the directories](../verification/aeneas/PeDirectories.lean) and
  [the section table](../verification/aeneas/PeSections.lean) as planned. [LoadFlags](../verification/aeneas/LoadFlags.lean): `/DEPENDENTLOADFLAG`
  changes only its field.
- [OrderedDecode](../verification/aeneas/OrderedDecode.lean): an incremental link accepts saved
  TLS and CRT rows exactly when the bytes are the number and the encoding of valid rows, and then gets
  those rows. [OrderedRows](../verification/aeneas/OrderedRows.lean) proves that the writer
  stores that encoding for each row. The digest and the length around each block are not covered.
- [HeaderWidths](../verification/aeneas/HeaderWidths.lean): only i386 refuses stack and heap
  sizes, and only those over 32 bits.

For PDB files, mostly from `bald-pdb-msf-write`:

- [PageRuns](../verification/aeneas/PageRuns.lean): a stream gets the first pages that no
  free-page map uses, for any cursor and count.
- [PageFormat](../verification/aeneas/PageFormat.lean): the page size is the first whose
  directory fits and whose file, laid out by that allocator, is within LLVM's bound.
- [PageMaps](../verification/aeneas/PageMaps.lean): both copies of the free-page map mark
  exactly the file's pages as used.
- [MsfWrite](../verification/aeneas/MsfWrite.lean): the serial path stores any streams so that the
  directory names each one's size and pages, those pages hold its bytes, and the maps are
  right. [MsfCopy](../verification/aeneas/MsfCopy.lean) and
  [MsfFront](../verification/aeneas/MsfFront.lean) have its steps. The parallel path uses the same
  copy, but its cutting of the file into spans is not covered.
- [MsfRead](../verification/aeneas/MsfRead.lean), from `bald-pdb-msf`: from any file with that layout, in memory or not,
  the reader gets the same streams back. Streams of 4 MiB or more take a parallel path that is not covered, and
  neither is the check that no page has two owners.

For CodeView type records, from `bald-codeview-reindex`:

- [IndexCheck](../verification/aeneas/IndexCheck.lean): the tables of kept types pass exactly when every
  old index is in range and no two entries of a table name the same one, for tables of any size.
- [ReferenceRewrite](../verification/aeneas/ReferenceRewrite.lean): every reference of a record gets
  its new index, counted from the old record, and all other bytes stay as they were. The record is
  refused if a type is gone or a reference lies outside it.

The theorems on imports and delay imports assume that the plan is sound: its parts are inside the table and do not overlap,
strings have no zero byte, and addresses fit. Their planners are not
proved, but an `example` in each file shows a plan that meets the conditions.
[PeParts](../verification/aeneas/PeParts.lean) has the argument they share: parts that are
stored one after another and do not overlap are all there in the end.
To translate, a writer returns its errors as plain data, which only `Diagnostic::from`
formats.

The proofs of relocations and thunks are listed in
[PE relocations](pe-relocations.md#balds-own-code).
A root can name a function of a dependency by its full path, such as
`bald_pe_output_field::thunk::jump`, so one proof can cover two crates.

- [PeField](../verification/aeneas/PeField.lean) says what an edit of a field does,
  and which 64 and 128-bit sums cannot overflow.
- [PeRelocRule](../verification/aeneas/PeRelocRule.lean) turns the reference's
  rules into the numbers that Rust computes.

These parts of PE imports, exports and base relocations have no theorem:

- `bald-pe-write-exports` and `bald-pe-write-native-imports` write no bytes. They
  choose names and ordinals, or find spans, for the writers above, and work on whole
  `Prepared` links and hash maps.
- `bald-pe-image-relocations` runs sections in parallel through shared raw memory and
  looks symbols up in hash maps, which the fork cannot model. The proofs cover its cache (`StepCache`) and
  [each field that it writes](pe-link-claim.md#one-field), but not range thunks.
- The callers in `bald-pe-write-image`, `bald-pe-image-metadata`, `bald-pe-local-imports` and
  `bald-pe-arm64ec-import-layout` look up addresses and copy finished tables and
  thunks into place.
- MinGW's auto-import and pseudo-relocation tables (`bald-pe-auto-import-loader`,
  `bald-pe-pseudo-reloc`) are read by its runtime, which the reference does not describe.
  `PseudoField` covers only the narrow fields of relocations that the table lists.

#### Mach-O unwind tables and frames

The table of compact unwind entries, from `bald-macho-unwind-table`, for any
number of entries, pages and encodings. The entries' offsets must increase and stay
within the end of the code.

- [UnwindTable](../verification/aeneas/UnwindTable.lean): for any division of
  the entries into pages that hold them, the writer appends the reference's
  `table`.
- [UnwindRegular](../verification/aeneas/UnwindRegular.lean): `readUnwind`
  reads the entries back from what the regular encoder writes, and
  `regular_size` is the size of its table.
- [UnwindPlan](../verification/aeneas/UnwindPlan.lean): the compressed encoder's
  pages hold all entries and name their encodings, whatever its probe table and
  counts contain.
- [UnwindCompressed](../verification/aeneas/UnwindCompressed.lean): `readUnwind`
  reads back the entries left after folding, and every address finds the
  rules that it had before.

The entries themselves, from `bald-macho-unwind-write`. These theorems are about any link that Bald accepts:

- [UnwindImage](../verification/aeneas/UnwindImage.lean): the unwinder finds the record of each function in the finished image, as the stage `Unwinding` of
  [the claim](macho-link-claim.md#unwinding) asks (`unwinding`). The steps before owe what the compact records of the
  objects say (`Suits`, in [UnwindFits](../verification/aeneas/UnwindFits.lean)), and the records of the finished `__eh_frame`
  (`Framed`, in [MachoLinkFramed](../verification/MachoLinkFramed.lean)). Both hold on [real links](macho-link-claim.md#unwinding).
- [UnwindSuits](../verification/aeneas/UnwindSuits.lean): `Suits` follows from how Bald reads and cuts objects and where it puts the pieces (`suits`).
  [UnwindHeld](../verification/aeneas/UnwindHeld.lean) shows that Bald's code follows a relocation as the plain model of its objects says.
- [UnwindListed](../verification/aeneas/UnwindListed.lean): `frames` returns one record of `__eh_frame` for each address of a function, with its offset and length,
  if the reference can read the section, and each object's part by itself. For one part, [UnwindFrames](../verification/aeneas/UnwindFrames.lean) shows that
  `fde_offsets` lists what the reference reads there. [UnwindCommon](../verification/aeneas/UnwindCommon.lean) does the CIEs.
- [UnwindPruned](../verification/aeneas/UnwindPruned.lean): when Bald drops the records of dead functions from an object's `__eh_frame`, the section still consists of whole records.
  Each function's record leads to its CIE at the new place, and only the last record grows (`pruned`). This is about the parts in `bald_macho_unwind::prune`:
  [UnwindSpans](../verification/aeneas/UnwindSpans.lean) for the records that Bald finds and [UnwindPrune](../verification/aeneas/UnwindPrune.lean) for the others.
  On 2026-12-30, all 386 sections that Bald pruned in [the corpus](macho-programs.md) with `-dead_strip` met the conditions, but for 54 that kept nothing.
- [UnwindAccepted](../verification/aeneas/UnwindAccepted.lean): if the Lean linker reads an object's `__eh_frame`, Bald finds the same records there (`spans_read`).
  Both read on after a length of zero. [MachoLinkFrameReads](../verification/MachoLinkFrameReads.lean) says how the Lean linker goes from record to record.
- [UnwindWhole](../verification/aeneas/UnwindWhole.lean): `unwind_info` returns a table in which a lookup finds each function's own entry: that of its compact record,
  or else one that leads to its record in `__eh_frame` (`whole_run`). An entry without any rules only stands if there is neither.
- [UnwindFields](../verification/aeneas/UnwindFields.lean) and [UnwindPerson](../verification/aeneas/UnwindPerson.lean): the function, exception table and
  personality function of a compact record, from its relocations and the object's symbols. The symbols that Bald keeps for later records change nothing.
  [UnwindEntry](../verification/aeneas/UnwindEntry.lean) and [UnwindObject](../verification/aeneas/UnwindObject.lean) put a record's fields together, then those of all objects.
- [UnwindSort](../verification/aeneas/UnwindSort.lean), [UnwindAdded](../verification/aeneas/UnwindAdded.lean), [UnwindMerging](../verification/aeneas/UnwindMerging.lean) and
  [UnwindComplete](../verification/aeneas/UnwindComplete.lean): `complete_entries` sorts the entries, adds those of functions that only have a record in `__eh_frame`,
  and at each address keeps the one that counts.
- [UnwindMerge](../verification/aeneas/UnwindMerge.lean): kept and added compact
  unwind entries merge in the order of a stable sort, for any number of entries. The first entry at each address is a
  function if there is one.
- [UnwindFinish](../verification/aeneas/UnwindFinish.lean): of the sorted
  entries, those that `compact` keeps have increasing offsets, and up to the end
  every address finds the rules of the first entry at the last offset before it.
- [UnwindEncoding](../verification/aeneas/UnwindEncoding.lean): the reference's
  `load` finds the personality, the LSDA flag and the compiler's bits in an
  encoding, and its `lookup` in `__eh_frame` starts at the given record, or reads
  them all if the offset needs more than 24 bits.

The gaps between the objects' parts of `__eh_frame`, from `bald-macho-unwind`:

- [UnwindPad](../verification/aeneas/UnwindPad.lean): if the reference reads each
  part, then after the padding it reads the whole section, and every address
  finds the frame that it had, up to added `DW_CFA_nop`s. The first part that takes
  any space must have a record or 13 bytes, which is room for a CIE. The proof
  found that a part with only a terminator hid all the later ones.

The frames themselves, also from `bald-macho-unwind`:

- [FrameValue](../verification/aeneas/FrameValue.lean): for every encoding, section and
  offset, `read_encoded` gives the pointer that the reference's `Frames.value` gives, or
  both refuse. `symbol_offset` asks for a placement only if the symbol is in a section, and a
  symbol whose section was dropped has no offset, even in an image based at zero.
  [UnwindEnd](../verification/aeneas/UnwindEnd.lean): a function gets a second, empty row at its
  end, unless that needs more than 32 bits.

These functions of the same part have no theorem yet. Tests cover them:

- `complete_added` in `bald-macho-unwind-write` adds the entries of changed functions to an old table. Only its parts are proved.
- `symbol_at` in `bald-macho-input` finds the symbol at an address. `UnwindPerson` holds for any answers that it gives.
- `publish_table` in `bald-macho-incr-tables` copies the proved table into an
  image, and `pad_frames` in `bald-macho-incr-clear` pads a patched one. Both work on an
  `Overlay` of a mapped file. `pad_frames` writes the CIE that `UnwindPad` covers, but has its
  own loop to grow a record.
- [FramePair](../verification/aeneas/FramePair.lean) covers the relocations that
  `bald-macho-eh-prune` adds for a resolved frame pointer: the section that holds
  the target, for any number of sorted atoms, and every bit of
  the pair. The reference has no such relocations.
- `prune_eh_frame` in `bald-macho-eh-prune` decides which functions are alive, corrects the fields that have relocations
  and moves these. Aeneas refuses its closure over `&mut MachoObject`, which holds borrows (reported to stream 157). The bytes and
  records are proved (`UnwindPruned`). `resolve_cie_pointers` there stores the distance to a CIE that has a relocation. It translates.

### Option tables and response files

`scripts/check-crates-aeneas.py --format args` checks these. The older
[command-line suite](elf-command-line-interactions.md) of `check-aeneas.sh --cli` holds the
option tables themselves, and its theorems replaced several harnesses of
`bald-driver-options`: `CliShipped.countOperands`, `CliShipped.controls`,
`CliChoice.Extracted.resolve`, `cpu` and `joined`, `CliDriver.Extracted.selection`, and
`selectLibrary` and `rewriteQuestion` in `CliWidths.Check`.

- [ResponseWords](../verification/aeneas/ResponseWords.lean),
  [ResponseFiles](../verification/aeneas/ResponseFiles.lean),
  [ResponseQuoted](../verification/aeneas/ResponseQuoted.lean),
  [ResponseSplit](../verification/aeneas/ResponseSplit.lean),
  [ResponseReference](../verification/aeneas/ResponseReference.lean) and
  [ResponseMark](../verification/aeneas/ResponseMark.lean):
  [response files](response-replay-verification.md#what-is-proved) in each dialect.
- [OptionGroups](../verification/aeneas/OptionGroups.lean): an option takes the words it
  owns, or those that are left. The number that it owns is a parameter of this and the
  next two theorems.
- [LibraryPathScan](../verification/aeneas/LibraryPathScan.lean): the scan for LLD's
  search directories, which skips ahead to words that look like one, finds those of every
  search option in order and none that another option owns. It assumes that no option owns
  more than `max_operands`. A plain test checks that for every spelling in the tables.
- [EmulationScan](../verification/aeneas/EmulationScan.lean): GNU's emulation is the last
  that an option selects, and a final `-m` without a name differs from an empty name.
  What the words of the command select is an assumption (`Picks`). Until 2026-12-30 it was one about all
  texts, also those that are no UTF-8, which can't hold, so the theorem said nothing.
  `CliChoice.Extracted.from_group` gives what one option selects.
- [OutputConflicts](../verification/aeneas/OutputConflicts.lean): LLD's lines about
  conflicting outputs for every combination of options and any error limit. Plain tests check
  that the parsed settings reach it.
- [VersionHandoff](../verification/aeneas/VersionHandoff.lean): when a rejected link is
  offered to WebAssembly, and that only the native frontend gets the version banner.
  `CliInfo.Extracted.short` covers which inputs let `-v` continue.
- [NativeOptions](../verification/aeneas/NativeOptions.lean): whether an option word that is
  not UTF-8 is a library directory, a bad value or unknown, for a word of any length and any
  driver table.
- [NativeWords](../verification/aeneas/NativeWords.lean),
  [NativeReads](../verification/aeneas/NativeReads.lean) and
  [NativeLine](../verification/aeneas/NativeLine.lean): an argument of any bytes that is not
  UTF-8 has one word of text, in which the parser finds one native token
  ([NativePrefix](../verification/aeneas/NativePrefix.lean) and
  [NativeMarks](../verification/aeneas/NativeMarks.lean) say where). An option that takes the
  word, or any part of it that ends in the token, gets the bytes that it stands for and
  counts one token. A NUL is refused. Text comes back as it was, even if it looks like
  a token. A command line keeps its words in order, with one header where its reader looks,
  and a response file with such a name opens the bytes after its `@`.
  The theorems assume that `str::from_utf8` finds the `-o` of a word as text.
- [NativePositions](../verification/aeneas/NativePositions.lean) replaces
  `bald-native-argv::positional_paths_account_for_exactly_the_native_arguments`.
  `account` composes the extracted `Parse::prepare_word` and
  `Parse::positional_bytes` steps in two passes over a snapshot after its header.
  For any selection of positions in order, each at most once, the paths are the
  selected bytes and `Parse::finish` succeeds iff the selection includes every
  native position. This covers ordinary and quoted text and whole or joined
  native words with NUL-free payloads. `original` instantiates the four old words
  for arbitrary selections. `twins` gives the quoted and unquoted words the
  same display text and even the same address. The two mutations grant a
  literal native authority or count each registration twice.

  `Parse::positional_paths` now takes positions from
  `bald_native_argv::positions(&snapshot)` on the original slice, including
  its header, instead of strings from the prepared vector. The WebAssembly
  reader takes the corresponding tail and advances the two views together.
  No extra vector is allocated. Borrowed option handlers still use
  `NativeReads.Noted`. Their key is the end address and length since a
  registered suffix always ends where its word ends. The positional proof
  needs no property of those addresses. Rust still handles header removal,
  iteration, writing the borrowed views back and wrapping bytes in a host path.
- [NatvisNotes](../verification/aeneas/NatvisNotes.lean): a Natvis file goes without a
  dependency note exactly if its contents went into the relink key.

### WebAssembly inline operands

`scripts/check-wasm-spelling-aeneas.sh` extracts `flag_only` and `with_value`
from [spelling.rs](../crates/bald-wasm-args/src/spelling.rs) in both overflow
modes. The [table proof](../verification/aeneas/SpellTable.lean) checks
membership against a flat list of 98 flag spellings. For arbitrary normalized
keys, original tokens and values, [routing](../verification/aeneas/SpellValue.lean)
preserves ordinary operands. A flag with an inline value is rejected unless
the original token starts with `-e`. In that case the joined operand contains
every byte after the two-byte prefix, including any equals signs.

The native test also checks that the actual parser borrows the right slices
of the original input, including empty, Unicode and NUL-containing operands.
[Four edits](../scripts/wasm-spelling-aeneas-mutations.tsv) challenge the
flag list, prefix, suffix and ordinary operand.

### Dense integer ranges

`scripts/check-dense-aeneas.sh` translates the complete
[implementation](../crates/bald-ragged-table/src/dense.rs) in both overflow modes.
On a 64-bit host, [bounds](../verification/aeneas/DenseInit.lean) accepts
exactly the inclusive u64 intervals that fit the slot budget. Subtraction
precedes the increment, so the upper endpoint can be `u64::MAX` while a
full-width interval still fails. Initialization fills one hole per key.

[Isolation](../verification/aeneas/DenseHistory.lean) compares every reply and
the final state with a function on all u64 keys. Insertions require a key in
the original interval. Queries and removals allow any probe. Contents have
an arbitrary element type. The proof assumes successful allocation and
observes values and writeback, excluding capacity and destructor effects.

The [eleven Rust edits](../scripts/dense-aeneas-mutations.tsv) include the
original MEM10 budget boundary. Each must produce its predicted observation
and fail its named theorem when compiled against a fresh translation.

### ELF free rooms and TLS reservations

Run `scripts/check-spans-aeneas.sh /path/to/aeneas` to check the
[allocation proofs](link-allocation.md) against the production crate root
in both overflow modes. The suite includes the original X139 edit. It checks both borrowed cursors and the
next ordinary allocation after a successful template reservation.

### WebAssembly sections and memory layout

Run `scripts/check-wasm-aeneas.sh /path/to/aeneas` on the same build.
The [projection](../scripts/extract-aeneas-wasm.py) reads the Rust
operations from the workspace. It specializes the iterator argument to
a mutable slice, as in the original common-symbol tests. It also includes
the production alignment routines. The runner translates the code with
both overflow settings, audits the theorems and runs the
[examples](../verification/aeneas/WasmExamples.lean). Each of the
[nineteen faults](../scripts/wasm-aeneas-mutations.tsv) must give the
specified wrong result and break a particular theorem.

* [Name lengths](../verification/aeneas/WasmLength.lean) and
  [custom sections](../verification/aeneas/WasmCustom.lean) cover X83–X85.
  The decoder tracks the next byte on success, truncation and overflow.
  The name must fit entirely inside the selected payload.
* The [writer](../verification/aeneas/WasmFrames.lean) preserves the
  existing output and writes the section ID, five-byte length, optional
  padded data count and remaining bytes. The proof assumes valid bounds
  and enough capacity for a representable output length. The
  [room calculation](../verification/aeneas/WasmRoom.lean) selects the
  smallest candidate that fits and is monotone for u32 lengths on a
  64-bit host.
* [Stack placement](../verification/aeneas/WasmPlace.lean) and
  [heap selection](../verification/aeneas/WasmHeap.lean) cover X95–X96.
  [Published data](../verification/aeneas/WasmPublish.lean) covers X145
  from an accepted extent through an aligned reservation.
* [WAS6](proof-roadmap.md) checks independent maxima for common declarations.
  [Placement](../verification/aeneas/WasmLayout.lean) uses the least aligned
  address for every entry of an arbitrary sequence with valid sizes and powers.
  [Single allocations](../verification/aeneas/WasmWide.lean) check the full
  u64 size range. [Writeback](../verification/aeneas/WasmSequence.lean)
  also describes the cursor, diagnostic and all slot values after failure.
  It covers the mutable iterator in visit order. It assumes that the
  caller selected the desired symbols and order.

* [Unsigned field encoding](../verification/aeneas/WireEnd.lean) appends
  the shortest base-128 representation of any u64 without disturbing
  a prefix. [Every byte](../verification/aeneas/WireDigits.lean) has
  the required payload and continuation bit. The [round trip](../verification/aeneas/WireRound.lean)
  connects the two-byte-at-a-time writer to the X83 Rust decoder.
* [Memory types](../verification/aeneas/WireMemory.lean)
  use the actual encoder for flags, both page counts and the optional page
  exponent. The result applies to every descriptor with room to append.
  Allocation is assumed to succeed. The script audits theorem dependencies
  in both overflow modes.

### Atomic WebAssembly element binding

Run `scripts/check-wasm-bind-aeneas.sh /path/to/aeneas`.
[Bind.atomic](../verification/aeneas/BindPublic.lean) follows
`Expression::bind_with` on every decoded reference list. It reports
the first missing symbol or out-of-range type and returns the original
expression, including any earlier symbols. For a successful binding,
[Bind.publication](../verification/aeneas/BindOrder.lean) preserves
literal bytes, spans, operand kinds and type indices. Reading the
non-type operands back gives exactly the new symbol vector, in order
and with repetitions. The proofs also cover direct function indices.

The [scan](../verification/aeneas/BindScan.lean) resolves private
bindings. A [second pass](../verification/aeneas/BindWrite.lean) consumes
one per function or global, with a proof that the next symbol exists.
The callback models any fixed partial map that returns normally.
The proofs assume successful allocations. The parser and instruction
encoder are tested separately. A [native retry](../crates/bald-wasm-const-expr/tests/pipeline.rs)
exercises two failures before a successful bind and emit, including
the address of the old symbol buffer on both failures.

Charon retains an unused `MaybeUninit` type for the singleton vector.
The runner checks that it appears only in its declaration and audits
the dependencies of each theorem. [Fourteen Rust edits](../scripts/wasm-bind-aeneas-mutations.tsv)
each need both their predicted counterexample and a failure in the
targeted proof in each overflow mode.

### WebAssembly archive wrap resolution

Run `scripts/check-wasm-wrap-aeneas.sh /path/to/aeneas`.
[Wrap.history](../verification/aeneas/WrapHistory.lean) starts with the
ordered vector in `WrapNames` and follows `resolve`, every call to `next`
and `names`, exhaustion and `finish`. Availability can change on every
turn. The [step theorem](../verification/aeneas/WrapRequest.lean) passes
the unmodified request to the callback, even when an earlier selection
already supplies its alias. A missing symbol is selected exactly when
it names the real or wrapper alias of a prior selection.

The [parser](../verification/aeneas/WrapTarget.lean) removes one complete
`__real_` or `__wrap_` prefix and preserves every following byte.
The [search](../verification/aeneas/WrapSearch.lean) compares the full
suffix against previous selections. The model assumes strings fit
`usize` and successful allocation. Deduplication, archive extraction and
LLVM lie outside this boundary. A [native check](../crates/bald-wasm-names/tests/resolution.rs)
also compares callback addresses for 2,048 availability histories.
[Eleven Rust edits](../scripts/wasm-wrap-aeneas-mutations.tsv) exercise
wrong queries, prefix changes, ordering, exhaustion and publication.
Each has a predicted counterexample and must break its named theorem
in each overflow mode.

### Order of WebAssembly output segments

Run `scripts/check-crates-aeneas.py --format wasm /path/to/aeneas wasm-data-order`.
`grouped` in [WasmDataGroups](../verification/aeneas/WasmDataGroups.lean) is about the whole
of `by_output_segment`, for up to 2^32 - 1 data segments. The result has the elements of the
input. Its boundaries never decrease, and run from zero to the number of segments. Between one
boundary and the next, all segments have one name and are all thread-local or all not.
[WasmScatter](../verification/aeneas/WasmScatter.lean) proves this of any counting sort that
puts each element in its place, without Rust. The hash table is modeled as a list of entries.

[Stable.stable](../verification/aeneas/StableOrder.lean) proves that
`counting_order` returns a permutation of the input indices, ordered
by rank with ties in input order. Each ID lands after precisely the
smaller ranks and earlier ties. The inputs may have any length that
fits u32, ranks zero through four and arbitrary segment sizes.

For nondecreasing input the identity permutation already meets this
specification. Otherwise the [histogram](../verification/aeneas/StableCounts.lean)
and [exclusive prefix sums](../verification/aeneas/StablePrefix.lean)
give the first slot of each rank. The [scatter loop](../verification/aeneas/StableScatter.lean)
preserves all earlier placements on every write.
Eleven edits of the order of ranks and six of the grouping each have
a predicted wrong result and must fail in a specific proof, in both
overflow modes.

### WebAssembly compression coordinates

Run `scripts/check-wasm-compress-aeneas.sh /path/to/aeneas`.
[ShiftPoint.mapped](../verification/aeneas/ShiftPoint.lean) proves
the extracted `coordinate` for every u32 start and i64 addend on a
64-bit host. Take the start plus the signed addend and subtract the
sum of byte savings at original endpoints at or below that addend.
Growth contributes negative savings. The result is returned exactly
when it fits u64. Both i128 operations are
[in range](../verification/aeneas/ShiftMath.lean) even on failure.

The input is an ordered [table of cumulative savings](../verification/aeneas/ShiftEdits.lean)
with an i64 total at each step. The endpoints may coincide.
The [predecessor search](../verification/aeneas/ShiftSearch.lean)
takes the last qualifying total and returns zero for an empty prefix.
[Three i32 changes](../verification/aeneas/ShiftFixture.lean) always
fit this model. The proof starts from the table, leaving construction
from instruction encodings to the rewriter.
[Nine Rust edits](../scripts/wasm-compress-aeneas-mutations.tsv) each
require the predicted counterexample and a failure in the named proof
in both overflow modes. Clean examples cover both u64 boundaries
and duplicate endpoints.

### WebAssembly relocation overlaps and string addresses

Run `scripts/check-wasm-lookups-aeneas.sh /path/to/aeneas`. The
[projection](../scripts/extract-aeneas-wasm-lookups.py) extracts two
read paths. Each of the [14 Rust mutations](../scripts/wasm-lookups-aeneas-mutations.tsv)
must produce its predicted result and invalidate the named theorem
with overflow checks both on and off.

[FieldScan.indexed](../verification/aeneas/FieldScan.lean) proves that
`indexed_overlap` agrees with a linear scan over any list of fields
with widths 1 through 10 and representable ends. A pure lookup must
agree with the field map in the probed window. The window starts at
the saturating subtraction of nine bytes, so an operand at most five
bytes wide needs [at most 14 probes](../verification/aeneas/FieldWindow.lean).
[FieldDispatch.dispatch](../verification/aeneas/FieldDispatch.lean)
uses the extracted index policy. The index applies only above 128
rows with distinct starts. The fallback is modeled as the scan.

[PieceAddress.selected](../verification/aeneas/PieceAddress.lean)
proves `Strings::address` on any sorted piece table. It selects the
last start at or below the requested offset and preserves the
displacement, including [one past the end](../verification/aeneas/PieceLayout.lean).
Shared targets are allowed. Unknown keys, missing bases, empty
tables and offsets past the end yield no address. A single-key lookup stands in for the dense and sparse
indices. The key, index and both vectors are arbitrary. A hit requires
valid vector indices and room for each relocated address through
the end of the section.

### WebAssembly GC bitmaps

Run `scripts/check-wasm-marks-aeneas.sh /path/to/aeneas`. The
[projection](../scripts/extract-aeneas-wasm-marks.py) takes
`Reachable::from_bits` and the `Bits` arms of `insert`, `contains` and
`into_sorted_positions` from
[the worker bitmap implementation](../crates/bald-wasm-values/src/reachable.rs).
The other two representations fail in this projection. It retains both
the full-word range and sparse trailing-zero loops. Debug assertions
are disabled in both overflow modes.

[MarkEnd.layout](../verification/aeneas/MarkEnd.lean) composes those
operations for any number of objects and late roots. The joined rows
[cover](../verification/aeneas/MarkGeometry.lean) the words consecutively
from zero, unused high bits are clear, total logical width fits `usize`
and insertions are in bounds. Empty rows are allowed. The constructor
counts the set bits. Each [reply](../verification/aeneas/MarkReplies.lean)
is true exactly when the position was initially clear and has not appeared
earlier. Every lookup, even outside the rows, agrees with that union.
The resulting vector is strictly ordered by object and column. Each
live position occurs once, at the [rank](../verification/aeneas/MarkRank.lean)
given by the number of smaller live positions.

The Lean vector model erases capacity. A second extraction of the
same loop keeps the actual reserve expression and checks the room for
each push and complete batch before writing.
[MarkPublish.publish](../verification/aeneas/MarkPublish.lean) proves both
runs produce the same vector and exhaust the requested count.
[Mapped ranges](../verification/aeneas/MarkRange.lean) have an exact
size hint. As elsewhere, the proofs assume successful allocations and
representable byte sizes. The [native test](../crates/bald-wasm-values/tests/gc_layout.rs)
also measures allocation requests and checks zero reallocations across
all partial widths. The [16 Rust mutations](../scripts/wasm-marks-aeneas-mutations.tsv)
each have to produce the predicted wrong result and invalidate a named
proof in both modes.

### WebAssembly runtime options and backend readers

Run `scripts/check-wasm-runtime-aeneas.sh /path/to/aeneas`. The
[projector](../scripts/extract-aeneas-wasm-runtime.py) shares the output
policy extraction. It selects the backend fields, their readers and the
assignments that install a successful configuration in the argument
parser. It checks assignment order and carries the shared-memory flag
into link validation. The [phase proof](../verification/aeneas/RuntimeFinish.lean)
distinguishes an interface conflict, a link rejection and success. It
varies the output-mode history, threading, collection, reporting, stripping,
compression and merge and dynamic-export overrides. Memory and table
requests and the other link settings start at their defaults. The
projection assumes the unrelated backend checks succeed.

The [combined theorem](../verification/aeneas/RuntimeHistory.lean) tracks
accepted requests into the readers for collection, reporting, default
command dispatch, custom sections, metadata, startup TLS and all six ABI
slots. The [command proof](../verification/aeneas/RuntimeCommand.lean)
also covers explicit entries with a successful borrowed view. It searches
required and optional lists of arbitrary length. The
[metadata theorem](../verification/aeneas/RuntimeMetadata.lean) uses the
extensional set model for consistent, pure hashing, equality and borrowed
lookup. Stored strings must fit the native size.

The [argument tests](../crates/bald-wasm-args/tests/wasm_arguments/runtime.rs)
use the real parser and standard collections. Each of the
[21 edits](../scripts/wasm-runtime-aeneas-mutations.tsv) must exhibit
the predicted behavior change and then break its named proof in both
overflow modes.

### WebAssembly unresolved symbols and missing exports

Run `scripts/check-wasm-unresolved-aeneas.sh /path/to/aeneas`. The
[policy history](../verification/aeneas/UnresolvedHistory.lean) starts
from the production default. It tracks the winning operand and severity
independently of the two sticky permissions. The [resolver](../verification/aeneas/UnresolvedResolve.lean)
accepts exactly `report-all`, `ignore-all` and `import-dynamic`. An
invalid winner survives even under `--allow-undefined`. A later valid
operand restores the applicable reporting mode. Native tests check
pointer identity for equal spellings from distinct allocations.

The [export proof](../verification/aeneas/UnresolvedExports.lean)
continues with any ordered sequence of missing names and any earlier
error queue. A hard error or a promoted warning uses the inclusive
cutoff, retaining one extra entry at a positive limit. Zero means no
cutoff. The only space premise is that the retained queue fits in a
Rust vector. Quiet mode prevents promotion. The handler still calls the
warning sink, which then suppresses the message.

The [projector](../scripts/extract-aeneas-wasm-unresolved.py) keeps the
policy, the option readers and the body of `missing_export`. It supplies
only the fields these readers need. The two relaxed loads return their
observed bits, fixed across the run. The warning sink records at most
one call per name. Matching the exact format strings exposes the literal
and the name without modeling terminal I/O. Native tests check formatting
and suppression with real diagnostics. Each of the [14 edits](../scripts/wasm-unresolved-aeneas-mutations.tsv)
must first exhibit the predicted wrong answer, then break a specified
proof in both overflow modes.

### WebAssembly output modes, interfaces and diagnostics

Run `scripts/check-wasm-kind-aeneas.sh /path/to/aeneas`. The
[output flags](../verification/aeneas/KindFlags.lean) record whether
relocatable and shared output have been requested. The last PIE switch
wins. The [entry proof](../verification/aeneas/KindDefaults.lean) starts
with real defaults and covers any sequence of switches and any valid UTF-8
entry. The [interface check](../verification/aeneas/KindInterface.lean)
returns the selected memory, table and threading settings or the precise
ordered errors. The [name proof](../verification/aeneas/KindMemory.lean)
checks bytes before and after conversion to owned options. Native tests
check pointer identity. The [slot proof](../verification/aeneas/KindAddress.lean)
compares table coordinates and overflow decisions with natural numbers.

The [link validator](../verification/aeneas/KindJudgment.lean) checks all
thirteen conflicts and the successful output fields. Worker errors arrive
[between compression and the remaining rules](../verification/aeneas/KindChain.lean).
For a finite producer, [delivery](../verification/aeneas/KindPrefix.lean)
is unlimited at zero. A positive budget permits one extra read to decide
whether to emit the truncation notice. The [range probe](../verification/aeneas/KindHint.lean)
checks both size bounds, the actual line and the producer call count at
any index, including after exhaustion. The probe has its own extraction
roots to keep unrelated iterator overrides out of the translation.

The [projector](../scripts/extract-aeneas-wasm-kind.py) takes the four
production modules and adds concrete callers. In both overflow modes,
each of the [21 edits](../scripts/wasm-kind-aeneas-mutations.tsv) must
produce its specified wrong answer and invalidate the designated theorem.

### WebAssembly build-ID switches and headers

Run `scripts/check-wasm-identifier-aeneas.sh /path/to/aeneas`. The
[switch history](../verification/aeneas/IdentHistory.lean) distinguishes
absence, a bare switch and an explicit style. The last occurrence wins.
An unknown style or [malformed literal](../verification/aeneas/IdentLiteral.lean)
leaves the previous selection intact. Hexadecimal bytes pair from the left.
A final unpaired digit is its own byte. The
[digit theorem](../verification/aeneas/IdentGrammar.lean) recovers the
value at every input position. The first invalid pair can even cut
through a multibyte character. Native tests check its address as well.

The [section writer](../verification/aeneas/IdentSection.lean) appends
the identifier after a header of at most 20 bytes. It covers every payload
length and output prefix with space for the successful write. Both
[unsigned lengths](../verification/aeneas/IdentBytes.lean) use minimal
base-128 encoding. If the payload exceeds the u32 limit the prefix is
unchanged. The [extraction](../scripts/extract-aeneas-wasm-identifier.py)
covers style selection, literal parsing and section framing. The writer
accepts arbitrary identifier bytes. Computing those bytes is outside the
proof. Each of the [12 edits](../scripts/wasm-identifier-aeneas-mutations.tsv)
must exhibit its predicted wrong result and break the designated proof.

### WebAssembly memory limits and diagnostics

Run `scripts/check-wasm-limits-aeneas.sh /path/to/aeneas`. The
[public result](../verification/aeneas/LimitAccess.lean) follows
`MemoryConfig::limits` through either all five descriptor accessors
or `LimitErrors::diagnostics`. The [layout](../verification/aeneas/LimitLayout.lean)
uses natural numbers. The [equivalence](../verification/aeneas/LimitFits.lean)
allows every u64 layout base and heap size, absent or nonzero initial and
maximum requests, fixed growth, shared memory and PIC. It covers both
page sizes at both address widths. Shared PIC memory can grow to the
command line cap. A fixed zero-page image still follows the automatic rule.

[Diagnostic order](../verification/aeneas/LimitPublic.lean) matters on
rejected layouts. A heap error can leave a wrapped cursor. An explicit
initial request still controls the page-rounded lower bound for the maximum.
The byte check uses wrapping multiplication and the format check uses
saturation. The [two reporters](../verification/aeneas/LimitReport.lean)
stop on the first field error or collect all of them. A format error is
visible only when there are no field errors. At most eight entries are
pushed, assuming allocation succeeds.

[LimitClaim](../verification/aeneas/LimitClaim.lean)`.limits_sized` joins this to [the claim](wasm-link-claim.md#stages): the memory has room for the
initial heap, the requested size, and the maximum that the options ask for or wasm-ld would choose (`Sized`). It is also valid (`limits_valid`).
[WasmLinkLimited](../verification/WasmLinkLimited.lean) turns that into `Limited`, if everything with a fixed place is below the heap's start (`Below`). The caller has to show that, and
that options are read as the claim reads them (`Speaks`).

For every fitting layout the [encoder proof](../verification/aeneas/LimitWire.lean)
identifies the two translations of the descriptor by constructor and field.
The Rust writer appends the specified flags, page counts and optional exponent
after any prefix with enough capacity. The [longest descriptor](../verification/aeneas/LimitBoundary.lean)
attains the 22-byte bound with two maximum u64 page counts. Both encodings
have nine continuation bytes and one final byte.

The [operand history](../verification/aeneas/OperandHistory.lean) covers
arbitrary edits to all four numeric fields and the sticky fixed-maximum
switch. Only the last spelling of each number is parsed. The
[decimal grammar](../verification/aeneas/OperandDecimal.lean) excludes a
leading plus, checks the signed 64-bit range and converts to unsigned bytes
modulo 2⁶⁴. A bad spelling marks its own field and supplies zero to the
remaining checks. [At most five](../verification/aeneas/OperandMessages.lean)
of the six possible messages occur. A malformed maximum cannot also
conflict with fixed growth.

[Resolution](../verification/aeneas/OperandDelivery.lean) follows the
diagnostic iterator and preserves each offending spelling. The
[combined result](../verification/aeneas/OperandLayout.lean) distinguishes
operand errors, layout errors and a valid descriptor. The
[extraction](../scripts/extract-aeneas-wasm-limits.py) begins with classified
arguments and ends before formatting the typed errors. Each of the
[21 Rust edits](../scripts/wasm-limits-aeneas-mutations.tsv) must produce
its stated wrong output and break the corresponding proof with overflow
checks both enabled and disabled.

### WebAssembly memory claims and patch recovery

Run `scripts/check-wasm-reuse-aeneas.sh /path/to/aeneas` with the same
pinned build. Starting from `b3223f8a2d`, the [projection](../scripts/extract-aeneas-wasm-reuse.py)
keeps the production section search, map operations, byte order, relocation
tags and width selection. It exposes the private patch entry points and adds
wrappers for section lookup, default construction and range queries. Both overflow modes check
the proof dependencies and [fourteen Rust edits](../scripts/wasm-reuse-aeneas-mutations.tsv).

* WAS1 checks [offset translation](../verification/aeneas/ReframeRoute.lean)
  on any ordered, disjoint section list, including zero-length spans.
  The oracle uses a linear scan. Both the scan and the partition search
  agree with it. The [stride formula](../verification/aeneas/ReframeCutover.lean)
  is independent of either search and includes every endpoint of section
  15 from 124 to 128. The [two-section proof](../verification/aeneas/ReframeFixture.lean)
  uses actual ordered maps for fields and bodies. The general theorem assumes
  sorted unique keys and a valid map representation. For unchecked body
  additions the full relocated span must fit in the 64-bit address space.
  Checked payload and field operations include all overflow cases.
* WAS4 starts with the derived empty map. The [history](../verification/aeneas/ClaimHistory.lean)
  compares each answer and the final map with a list of accepted requests.
  It allows any number of requests that fits `usize`. Each request reserves
  at least one byte. A lookup below its exclusive end suffices because
  [insertion](../verification/aeneas/ClaimInsert.lean) preserves order and
  disjointness. The fork models the standard library by ordered entries.
  [Native tests](../crates/bald-wasm-replace-check/src/indices.rs) exercise
  reverse adjacent insertions across tree nodes.
* WAS7 proves an [exact round trip](../verification/aeneas/PatchRecovery.lean)
  whenever the encoded length fits `usize` and every field is valid.
  Invalid tags, overflowing offsets and fields past the body reject the
  patch. The proof compares the wire bytes and the decoded tags, offsets,
  indices and signed addends in order. It checks partial rows and either
  direction of a count error, including [every prefix](../verification/aeneas/PatchPrefix.lean)
  of a one-row frame. [Native tests](../crates/bald-wasm-partial-patch/src/reuse/tests.rs)
  cover the 28 valid tags at the body boundary. The proofs assume successful
  allocation and cover the codec independently of reuse-key selection.

Run `scripts/check-wasm-symbols-aeneas.sh /path/to/aeneas` for X62.
The [projection](../scripts/extract-aeneas-wasm-symbols.py) reads
`Variants` through its demand query, including the actual transition,
linear search and vector writes. A [single edit](../verification/aeneas/VariantStep.lean)
retains every previous entry except the new primary. Only a disposable
singleton can change class in place. For example, a weak definition
can promote a saved strong undefined call and restore demand. A strong
definition for that signature then clears demand.

The [history theorem](../verification/aeneas/VariantHistory.lean)
starts at the extracted default constructor. For any list of events
whose length fits `usize`, it compares all intermediate demand results,
the ordered rows and the primary entry with a list model. It assumes
successful allocation and takes the signature classes as input. The
[five mutations](../scripts/wasm-symbols-aeneas-mutations.tsv) exercise
weak definitions, search, merge, writeback and the demand query in both
overflow modes. Each must give its stated wrong observation and fail
the corresponding proof.

Run `scripts/check-wasm-width-aeneas.sh /path/to/aeneas` for X120.
The [archive scan](../verification/aeneas/WidthChoice.lean) follows
the actual reader, import shortcut, feature filter and width query.
It accepts an unspecified target, or a target matching the observed
width. Linking metadata preserves that observation. The proof allows
arbitrary limit bytes, any number of earlier function imports within
a single-byte count, and lists of feature names with arbitrary signs.
An enabled feature requires the exact name `memory64` and a plus sign.

The [projection](../scripts/extract-aeneas-wasm-width.py) erases error
text. Counts, name lengths, function type indices and memory flags in
these inputs use one-byte ULEBs. Entering the multibyte decoder, table
or global parser causes an Aeneas failure, which cannot establish the
success statements. Full module framing, truncation and linking symbols
have [native tests](../crates/bald-wasm-archive/tests/width.rs).
[Six changes](../scripts/wasm-width-aeneas-mutations.tsv) must each
produce a specified wrong result and invalidate the relevant theorem in
both overflow modes.

### Merged strings and constants

These are in the `elf` catalog, as `merge-eligibility`, `layout-bin-merge-names`, `layout-bin-merge-dedup`, `layout-bin-merge-equal` and `layout-bin-merge-finish`. The third translates
functions of nine crates together, since one table passes through all of them.

- [MergeEligible](../verification/aeneas/MergeEligible.lean): exactly which sections Bald merges.
- [MergeSplit](../verification/aeneas/MergeSplit.lean) and [MergeWide](../verification/aeneas/MergeWide.lean): `split`
  reports the strings or constants of a section in order, with their hashes. They cover the section, and
  each string ends at its first zero unit, for units of any size.
- [MergeParts](../verification/aeneas/MergeParts.lean): a section of 2 MiB or more is cut only between strings, and the scans
  of its parts together are a scan of the whole.
- [MergeFill](../verification/aeneas/MergeFill.lean), [MergeDeal](../verification/aeneas/MergeDeal.lean) and
  [MergeParallel](../verification/aeneas/MergeParallel.lean): several workers scan those parts and sort them into shards (`bucket`).
  On every schedule this gives a good scan of the section, as one worker does, and of the same fragments,
  since a section can be cut in only one way.
- [MergeBucket](../verification/aeneas/MergeBucket.lean) and [MergeOrder](../verification/aeneas/MergeOrder.lean): the
  counting sort by shard gives every fragment its own record, and `in_order` finds them in input order again.
  [MergeLength](../verification/aeneas/MergeLength.lean): a record has its fragment's length, also above 2,046 bytes.
- [MergeLongTable](../verification/aeneas/MergeLongTable.lean), [MergeHashed](../verification/aeneas/MergeHashed.lean) and
  [MergeExact](../verification/aeneas/MergeExact.lean): both loops give each fragment an aligned place in its shard, either of an
  equal fragment or a new one after all others. The size of a shard is only bounded by the check that Bald
  makes afterwards, and duplicates do not count.
- [MergeExpand](../verification/aeneas/MergeExpand.lean): a section's table has the result of each fragment in input order.
- [MergeStarts](../verification/aeneas/MergeStarts.lean): the compact table for lookups has the same results. If a
  lookup answers, the answer is right, whatever the radix index says. That it answers for each offset is not proved.
  [MergeRadix](../verification/aeneas/MergeRadix.lean): the compact index never needs more than 16 bits for an entry.
- [MergeClasses](../verification/aeneas/MergeClasses.lean): sections share a table exactly if they have one representative.
  After the garbage collector has dropped some of them, that is the first one left of the same class. That the
  sections of a class have equal bytes is in [MergeEqual](../verification/aeneas/MergeEqual.lean), for a hash table
  that calls `WholeKey::same` before it reports an earlier section.
  [MergeKept](../verification/aeneas/MergeKept.lean): Bald finds the scans
  of the sections that are left, exactly if only others were dropped. It always drops whole sections and never single fragments.
- [MergeGroups](../verification/aeneas/MergeGroups.lean), [MergeShelf](../verification/aeneas/MergeShelf.lean) and
  [MergeGrouped](../verification/aeneas/MergeGrouped.lean): the route for giant links, which sorts and places the records of many
  sections at once (`bald-layout-bin-merge-grouped`). Each fragment has a row of its own, and it
  rests in its shard as on the other route. The table compares whole second hashes here, so its keys differ (`PairOf`).
  A linker script's block takes several batches, whose tables carry over. `Stocked` says what a shard has after any number of them.
  [MergeRecorded](../verification/aeneas/MergeRecorded.lean): if `scan_group` gives a group, that has one record for each fragment of its sections, with its section, number and start, sorted by shard.
  [MergeBounds](../verification/aeneas/MergeBounds.lean): the batches of a link and the groups of a batch cover its sections, each one once.
  [MergeScanned](../verification/aeneas/MergeScanned.lean) proves the parallel scan of a batch (`scan_reusing_sound`), and [MergeCosts](../verification/aeneas/MergeCosts.lean) how many bytes its
  records can take. [MergeBatches](../verification/aeneas/MergeBatches.lean) has one batch in all shards, whose table [MergeTables](../verification/aeneas/MergeTables.lean) cuts
  into one for each section, and [MergeRoute](../verification/aeneas/MergeRoute.lean) adds it to the batches before. [MergeAll](../verification/aeneas/MergeAll.lean) then has the
  whole route, for a linker script's block (`dedup_in_batches_sound`) and for an ordinary link (`dedup_sound`).
  [MergeGroupedNames](../verification/aeneas/MergeGroupedNames.lean) puts its result together with the names of the inputs (`dedup_grouped_sound`). The shards write one table at the same time.
  `bald_par.settled` in [ParModel](../verification/aeneas/ParModel.lean) stands for what is in it after the join: any table that fits what every shard did.
- [MergeRows](../verification/aeneas/MergeRows.lean) puts these together: two rows either do not overlap or
  share a place and have equal bytes.
- [ShardRegions](../verification/aeneas/ShardRegions.lean): `lay_shards` puts the shards of a name one after another, each
  aligned. An empty shard gets no place, so `Laid` says nothing about it. `place_name` puts them behind the other contents of the
  output section, or before those if it would pass 4 GiB, and `rebase` adds the base of a row's shard.
  [ShardNames](../verification/aeneas/ShardNames.lean) and [ShardBases](../verification/aeneas/ShardBases.lean): the lengths come from the shards, and a
  table gets the bases of its own name, if no two names share an output section.
  [ShardPlaces](../verification/aeneas/ShardPlaces.lean): `place_shards` does both for all names, and `rebase_tables` moves every row of every table once, on any schedule.
  [NamesApart](../verification/aeneas/NamesApart.lean) proves that they don't, as long as no section is SHF_GNU_MBIND.
- [SectionKept](../verification/aeneas/SectionKept.lean): Bald reads a loaded section without SHF_COMPRESSED as the file has it, never from `decompressed`.
  [MergeStageGrouped](../verification/aeneas/MergeStageGrouped.lean) says what the shards of the grouped route leave (`Shelves`), and `shelves_of_routed` that they do.
- [MergeSections](../verification/aeneas/MergeSections.lean) goes back from the shards to one section on the ordinary route: each
  row of its table has the place that `merge_shard` gave the fragment, for tables that compare bytes or hashes, and for those
  that are only made when a relocation needs them. [MergeStageSections](../verification/aeneas/MergeStageSections.lean) makes the `Pool` of a name from this.
- [MergeStageCut](../verification/aeneas/MergeStageCut.lean): the reference may divide each section that `is_mergeable` accepts, and the
  scan of Bald's file cuts the part in the reference's edited copy.
- [MergeStageRuns](../verification/aeneas/MergeStageRuns.lean) goes from the results of `merge_names`, `dedup_named` and `finish_merge_dedup` to
  `Merged`, for every route that leaves what `RouteLeaves` says (`merged_of_results`). `leaves_of_deduped` in
  [MergeHandedRows](../verification/aeneas/MergeHandedRows.lean) proves that of the ordinary route, on both ways to compare strings, and `leaves_of_groups` in
  [MergeGroupedRows](../verification/aeneas/MergeGroupedRows.lean) of the route for giant links. If Bald compares hashes, no two strings of the link may share them (`NoCollision`).
  Until 2026-12-30, `rows_inside` and `handed_of_deduped` assumed that every list of fragments that fits a scan has the hashes of its strings.
  No link meets that: the records drop 11 bits of the second hash, so other lists fit, too. Now one list for each table is enough (`Cuts_`).
  Until the same day, all theorems from `finish_ends` to `merged_of_calls` assumed that no table is left for later. From 65536 strings on, Bald leaves the tables
  of sections that are not loaded for later, and almost every object has such a section, `.comment`. Now the names say which tables are ready: `merge_names` notes
  whether a section of the name is loaded, and `dedup_named` makes the tables of those names (`RouteLeaves.ready`).
- [MergeStageCalls](../verification/aeneas/MergeStageCalls.lean): the same from the calls of the three functions (`merged_of_calls`). It assumes of the scans only what `Scanned_` says about the
  headers that `read_header` returns, and of the parts of the reference what `PartAt` says. [MergeCallsExample](../verification/aeneas/MergeCallsExample.lean) meets all of it with an object of two equal constants.
  `merged_of_grouped_calls` has the calls of a giant link, and [MergeGroupedExample](../verification/aeneas/MergeGroupedExample.lean) meets its assumptions.
  [MergeStageHeaders](../verification/aeneas/MergeStageHeaders.lean) has what both need of `merge_names`.
- [DecidedMerge](../verification/aeneas/DecidedMerge.lean): `Walk::decide` sends a section to the merged strings and constants only if it has whole read-only entries and no relocations, by its
  own header and bytes, and the options allow it. [CollectedInputs](../verification/aeneas/CollectedInputs.lean): `collect_merge_inputs` lists these sections, file after file, each once. This is about the
  call before garbage collection, which leaves none out.
- [MergeStageParts](../verification/aeneas/MergeStageParts.lean): a section of one of Bald's files that is merged is the part of the reference with its number, with the same bytes, size, flags, unit and alignment
  (`part_known`), and no other section has that number (`section_once`). The reference edits its copy of the file first, and every such edit checks that the sections keep their alignments
  (`Edited.Moved.aligned`). [MergeFilesExample](../verification/aeneas/MergeFilesExample.lean) meets the assumptions with a whole object.
  Every section that can be merged has a scan (`cut_exists` in [MergeCutExists](../verification/aeneas/MergeCutExists.lean)), so `grouped_of_files` asks for none.
  `files_of_headers` in [MergeStageFiles](../verification/aeneas/MergeStageFiles.lean) starts from the calls of `read_header`, which returns the flags, size, alignment and bytes of the section it was asked for
  (`read_header_sound` in [MergeHeaderRead](../verification/aeneas/MergeHeaderRead.lean)).
- [MergeShard](../verification/aeneas/MergeShard.lean): `merge_shard` goes through all sections of a shard. In the end the
  table of each output name has every fragment where its result says. This holds for any table whose steps are
  `Honest`. [MergeReal](../verification/aeneas/MergeReal.lean): the two that Bald uses, `ExactMerge` and `HashedMerge`, are. The model of
  `hashbrown`'s table is a list of entries, and a lookup may give any of them that fits.
- [MergeDeduped](../verification/aeneas/MergeDeduped.lean): `dedup_named`, which is `dedup_frags` after the names are known. If it returns a result, all
  its shards have merged all tables, each from empty tables and with the limits that `countable` checks (`named_sound`).
  [MergeNamed](../verification/aeneas/MergeNamed.lean) has one shard and [MergeJoined](../verification/aeneas/MergeJoined.lean) the parallel maps around it.
  [MergeNamedRows](../verification/aeneas/MergeNamedRows.lean): each row of a table has the place where its shard keeps the same bytes. This
  holds for tables that compare bytes (`exact_named`) and for those that hash, whether they are expanded here or by `finish_merge_dedup` (`hashed_named`).
  `NamesFit` says what this needs from `merge_names`.
- [MergeNamesJoin](../verification/aeneas/MergeNamesJoin.lean): `merge_names` gives every merge input the number of its output name, whose alignment
  is at least as large, and no two numbers have the same name (`names_read`). The name has the flags of all its inputs, and its alignment is that of one of them. It counts the fragments and bytes of all inputs that represent others.
  [MergeNameIndex](../verification/aeneas/MergeNameIndex.lean) has the lookup, which compares the first 16 names one by one and keeps the others in a map.
  [MergeNamesFit](../verification/aeneas/MergeNamesFit.lean) derives `NamesFit` from this.
  [MergeNamesEnds](../verification/aeneas/MergeNamesEnds.lean) proves that `merge_names` returns if `read_header` does and the counts fit (`merge_names_returns`). `read_all`, which cuts the chunks and starts
  the workers, has a model. [MergeHeader](../verification/aeneas/MergeHeader.lean) proves what `read_header` returns (`read_header_ends`): a power of two as the
  alignment, and no more bytes than the size that it counts, also for a decompressed section. The choice of the name (`name_of`) is left out.
- These functions also return, on what the stage gives them. For the scan, the sort and the class tables the theorems above say so.
  [MergeProbe](../verification/aeneas/MergeProbe.lean) proves that a probe of the hash table ends, since a free slot is always left,
  and [MergeDedupEnds](../verification/aeneas/MergeDedupEnds.lean), [MergeExactEnds](../verification/aeneas/MergeExactEnds.lean),
  [MergeLengthEnds](../verification/aeneas/MergeLengthEnds.lean), [MergeShelfEnds](../verification/aeneas/MergeShelfEnds.lean),
  [MergeStartsEnds](../verification/aeneas/MergeStartsEnds.lean) and [MergeShardEnds](../verification/aeneas/MergeShardEnds.lean) cover the
  two loops, the lengths, the grouped route, the tables for lookups and a whole shard. The model of a result word says what it ends up as, so the loops return for some words, not for all.
  [MergeShardRuns](../verification/aeneas/MergeShardRuns.lean) finds one array of words for which all shards return, if each table
  has a window of its own in it (`shards_end`), and [MergeShardWindows](../verification/aeneas/MergeShardWindows.lean) gets these windows from the scans.
  [MergeResultStarts](../verification/aeneas/MergeResultStarts.lean) covers `result_starts`, which lays them out, and
  [MergeReady](../verification/aeneas/MergeReady.lean) puts this together: all shards return if each table has a good scan and
  each new table takes all fragments (`every_shard_ends`).
  [MergeRealEnds](../verification/aeneas/MergeRealEnds.lean) proves this for the merges that `dedup_named` runs, which also keep a list of
  writes (`hashed_shards_end` and `exact_shards_end`). The table of `merge_exact` needs that no two fragments of a shard start at the same place
  (`share_distinct`).
  [MergeNamedEnds](../verification/aeneas/MergeNamedEnds.lean) then proves that `dedup_named` returns for some result words, however the shards
  are scheduled (`named_returns`). It assumes at least two shards, fewer than 2^64 / 96 fragments, and a scan that estimates every shard or none.
  They need limits on the number of fragments and on the end of a shard. Bald checks these once per link: `countable` refuses merged sections whose
  shards could count past 2^63, and the grouped route takes at most 128 MiB, except for blocks of a linker script, where it calls `countable` too. [MergeLimits](../verification/aeneas/MergeLimits.lean) derives the limits from that.
  [MergeBudget](../verification/aeneas/MergeBudget.lean) derives that the regions of a name in all shards need less than 3 · 2^62 bytes, with their
  alignments (`budgeted`): only a shard with a fragment has a region, so its alignment is paid for by that fragment.
- [FinishWhole](../verification/aeneas/FinishWhole.lean): `finish_merge_dedup` as a whole (`finish_ends`). It returns. Every merged name gets a section of its own with its name, alignment
  and flags, its shards lie one after another there, and every input gets the section of its name and the rows of its table with the bases of their shards.
  The steps are in [NameSections](../verification/aeneas/NameSections.lean), [FinishSteps](../verification/aeneas/FinishSteps.lean),
  [ShardTails](../verification/aeneas/ShardTails.lean) and [FinishRows](../verification/aeneas/FinishRows.lean).
  [FinishReturns](../verification/aeneas/FinishReturns.lean) and [TailPlaces](../verification/aeneas/TailPlaces.lean) prove that they return. A placement
  moves only if its section has contents that go behind the merged ones, and then once (`append_tails_moves`).
  [FinishWitness](../verification/aeneas/FinishWitness.lean) shows that its assumptions hold for a small link.
  Writing that example showed that `get_default_sec` had a model from `[models]` that always fails, so that nothing could meet the assumptions.
  Look at the models that an entry shares before you assume that a function returns.
- [MergeStageNames](../verification/aeneas/MergeStageNames.lean) puts the output names of a link together. `rests_of_names` gives the field `rests` of `Computed`
  for all tables of either route, if the shards and the output sections are as `Names` says. `names_of_placed` proves its other fields from `place_names`, which
  `finish_merge_dedup` calls for all names at once.
- [MergeStage](../verification/aeneas/MergeStage.lean) reaches [stage 84](link-reference.md#the-stages-of-bald) from there. Its `Computed`
  lists what the callers of these functions still have to do right.

[What they assume](lean-linker-roadmap.md#stream-10-rust-equivalence) is in the roadmap. They use
[PartialLoop](../verification/aeneas/PartialLoop.lean), whose `Gives m p` says that whatever `m` returns has the property `p`. A loop then
needs an invariant but no measure. It says nothing about a function that fails or runs forever.
[LoopEnds](../verification/aeneas/LoopEnds.lean) has `Ends m p`, which says that `m` returns such a value. Its loops need a measure too.

The Rust was changed for this. Whole links run about as many instructions as before: from 0.8% fewer with 64 MB of debug strings to
0.2% more with 60,000 distinct strings, and within 0.1% for three C++ programs:

- The two loops take their hash table and list of writes as private traits, because Aeneas rejects `entry` and
  a loop that pushes borrows. Give each constant parameter its own table type: with one type for both values of `CHECK_ALIGN`, rustc no longer
  inlined the probe, and the loop took 65% longer. `ExactTable::place` borrows the end of the shard. When it took the place of a new
  entry instead, every probe loaded and rounded the end, and a link with 60,000 repeated strings ran 0.8% more instructions. When it
  also moved the end, the probe was not inlined, and that link ran 7% more.
- `bucket` gave each worker a vector of `&mut` slices, which Aeneas rejects. The loop of one worker now writes through a private
  trait, and only `fill_all`, which cuts the slices and starts the workers, has a [model](../scripts/crates-aeneas-elf.toml) instead of a translation.
  The runs are in an array, not a vector, so the loop checks one bound less. The sort runs 4% fewer instructions than before the change.
- The closure of `scan_group` is a method of a small struct (`Recorder`). The scan runs 3% fewer instructions.
- The table for giant links has no lifetime any more. It never held a borrow, and Aeneas rejects a slice of tables that have one.
- `dedup_frags` calls `dedup_named` after `merge_names`. The closure of a shard owns its tables and gets the writes back, because Aeneas rejects a
  struct that borrows them. `ExactMerge` and `HashedMerge` choose the loop with an `if` instead of a function pointer. This costs nothing: six links ran 0.002% to 0.018% fewer instructions.
- `merge_names` is split into the header of one input (`read_header`), a chunk and the join of the chunks. Aeneas rejects `slots[k] = value` in a
  loop if the values are borrows and the loop can return early, but takes it in a function of its own (`store`). The split
  costs no instructions: between none and −0.017% on six links.
- `LinkStorage` has methods for what `with_arena` closures did, and `in_order` returns a struct instead of a closure.

`seconds` in a catalog entry is the time that a crate added to its CI job in a measured run. Only crates with much slower
proofs than their size suggests need it. `--shard` estimates the others from their edits, proofs and imports.

`zeroed` in a catalog entry lists structures that Rust can allocate zeroed. The script derives `Inhabited` for them, so that
a model of the allocation can fill it.

### Patterns for symbol names

The entry `symbol-pattern` of the `elf` catalog proves that Bald reads and matches a pattern of GNU ld as the Lean linker does, for version scripts, dynamic lists and options that name symbols.
Both follow glibc's `fnmatch` in the C locale, also where a class is broken.

- [SymbolClass](../verification/aeneas/SymbolClass.lean) and [SymbolClassStep](../verification/aeneas/SymbolClassStep.lean) read one member of a class: a range, `[=a=]`, `[.a.]` or a name such as `[:alpha:]`.
  [SymbolClassLoop](../verification/aeneas/SymbolClassLoop.lean) puts them together. The Lean linker reads a class once, while Bald reads it again for each character. `class_read` says that the answers are the same.
- [SymbolGlob](../verification/aeneas/SymbolGlob.lean) and [SymbolGlobLoop](../verification/aeneas/SymbolGlobLoop.lean): `glob_match` goes back only to the last star. `glob_exact` says that it finds a match exactly if there is one.
- [SymbolStars](../verification/aeneas/SymbolStars.lean) and [SymbolStarSplit](../verification/aeneas/SymbolStarSplit.lean): for patterns with only stars, Bald looks for the first place of each text between them.
- [SymbolUnescape](../verification/aeneas/SymbolUnescape.lean): a pattern whose wildcards are all escaped is a name. Removing the backslashes keeps it valid UTF-8, which `String::from_utf8` needs.
- [SymbolPatternRead](../verification/aeneas/SymbolPatternRead.lean) has the results (`pattern_exact`, `owned_stands`, `quoted_stands`). They say what `Pattern::parse` and `Pattern::matches` answer if they return.

The models of `str::from_utf8`, `slice::split`, `memchr3`, `memmem::Finder` and the ASCII classes are in the catalog. They are assumed. `slice::split` runs its test on the whole slice first, so a test that changes its
state would need another model.

### Command lines of an ordinary ELF link

The entry `args` of the `elf` catalog proves part of stream 90's
[claim](link-reference.md#the-stages-of-bald), that Bald reads a command as the reference does.
`parse_options` and the handlers `bald-args-parse-a` to `-c` are not translated. They reach the state of every
format, and Charon alone writes 2 to 7 GB for each handler. The options that name inputs, search directories,
the output, its kind, the entry, the dynamic linker, forced names, kept sections, stripping and the build ID, and those
that only choose a setting or give a name to keep, are therefore in a small crate, `bald-args-plain`. Its `step` handles one option. Its `words::read` reads a line from the
start and stops at the first word that needs another handler. `parse_options` calls `words::start` before its own loop. This
function prepares the new state and, for the driver that follows GNU ld, calls `words::read`. The loop then has nothing left to
do for a covered line.

- [CommandWords](../verification/aeneas/CommandWords.lean): each word selects the same option as in Rust, and
  [CommandRead](../verification/aeneas/CommandRead.lean) says what the reference does with it.
- [CommandInputs](../verification/aeneas/CommandInputs.lean): Bald's flat list of inputs, with a number for each
  group, says the same as the reference's nested one. This covers `--push-state`, groups and `--start-lib`.
- [CommandState](../verification/aeneas/CommandState.lean) says when both programs agree (`Carries`), and
  [CommandOptions](../verification/aeneas/CommandOptions.lean) keeps that true for the options that `step` handles itself.
- [CommandTables](../verification/aeneas/CommandTables.lean) has the tables of `Setting::parse`, `Named::parse`, `Choice::parse` and
  the names after `-m`. [CommandSettings](../verification/aeneas/CommandSettings.lean) reads their rows with the reference.
  [CommandNamed](../verification/aeneas/CommandNamed.lean) shows that `set` then keeps both programs alike, and
  [CommandKeywords](../verification/aeneas/CommandKeywords.lean) shows it for the words after `-z`.
  [CommandNumbers](../verification/aeneas/CommandNumbers.lean): Bald reads each number that the reference accepts, decimal or
  hexadecimal, and gets the same value.
- [CommandIdentity](../verification/aeneas/CommandIdentity.lean): Bald reads each `--build-id=0x...` that the reference accepts, and
  gets the same bytes.
- `--package-metadata` only keeps its text. `describing` says which note the reference makes of it. That `parse_package_metadata` makes the
  same one, after the last word, has no theorem.
- [CommandRequests](../verification/aeneas/CommandRequests.lean): `request` notes the options about warnings and about names to
  export, including the files of `--version-script`, `--dynamic-list` and `--export-dynamic-symbol-list`,
  and `--defsym NAME=NUMBER`, for which `options` gives the claim's definitions. After the covered words,
  `settle_front` in `bald-args-parse-a` passes everything on to the diagnostics, the version script, `DynamicList`, the list
  of definitions and the settings for formats. [CommandSettle](../verification/aeneas/CommandSettle.lean) covers
  its loop, `bald_args_plain::settle`: after a success, `defsyms` has every `--defsym NAME=NUMBER` in order, which is what
  `options` promises, and each version script and list of names was read once, in order. What reading a file does
  (`Files`), and what goes to the diagnostics, stay without a theorem. `--defsym` with another expression still goes to the other
  handlers. `excluded_names` shows that `exclude` splits the list of `--exclude-libs` like the reference, by
  [CommandArchives](../verification/aeneas/CommandArchives.lean) and [NameFields](../verification/aeneas/NameFields.lean).
  One word can hold many names, so the claim asks that the whole command fits into memory, with two bytes more for each word.
  `Hint::parse` has 116 options that only tune the linker or choose its messages, such as `--no-warn-common`. The reference ignores all but the 16 in
  `hinted`, which ask for a report, for an error, or for a library's own needs. `set_hint` shows that both programs then hold the same settings.
  `settle_front` also passes on what they ask of the messages.
- [CommandTaken](../verification/aeneas/CommandTaken.lean): `words::read` reads every covered line that the
  reference accepts to its end, whatever its length, and both programs then hold the same inputs and options.
  [CommandLine](../verification/aeneas/CommandLine.lean) defines the covered lines.
  [CommandStart](../verification/aeneas/CommandStart.lean) computes the first state from the `Default` impls.
- [BaldStageCommand](../verification/aeneas/BaldStageCommand.lean): `readied` gives the state from which `words::start`
  reads, and `command` joins these. `settles` gives the kind
  of output, and `builds` shows that `build_elf_args` cannot fail and hands the options on (`Kept`). An incremental
  link gets a search table for unwind records that nobody asked for. `options` is the claim's `SameOptions`,
  for a command after its response files are expanded. `archives` covers a `-static` before every input: where Bald
  then refuses shared libraries, even after `-Bdynamic`, the reference does too. Only `-shared`, `--dynamic-linker`
  or `--no-dynamic-linker` lifts that, but not `-I`.
- [CommandPlain](../verification/aeneas/CommandPlain.lean): only an entry option changes the start.
  `finish_job` says what the reference settles after the last word.
- [CommandSpelled](../verification/aeneas/CommandSpelled.lean): the reference reads `-L/usr/lib` and `--output=x`
  like two words. In Bald, `halves` splits such a word and `glued` reads the option. For short options the theorems cover this
  for `-L`, `-l`, `-e`, `-u` and `-m`. Bald takes a few words such as `-library`, `-lto-O2` and `-eh` for long names, which
  `clash` leaves out. `bald_args_words::double` finds the long name behind one dash, as in `-gc-sections`. `read_double` and
  `read_pair` for the reference, and `word_double` and `word_split` for Bald, show that both programs then do the same as with two
  dashes. So no other theorem has to know the short spelling of these 159 names, or of `-b` for `--format` and `-F` for `--filter`.
  `-R` and `--just-symbols` are `--rpath` here: `before_symbols` ends the covered part of a line before the first one that names a file. The
  reference looks for such a file, too, and refuses it. `spell` decides
  whether a line is covered. `clang_spelled`, `gcc_spelled`, `rust_debug_spelled` and the theorems beside them
  use it to show that the whole commands that Clang 18 and GCC 13 run on Ubuntu for a static program and a PIE, and Clang for
  `rustc main.rs` with and without `-O`, are covered.
- [CommandFiles](../verification/aeneas/CommandFiles.lean): `expand_input` says which files one input stands for. That is
  one file, or the files that a library script such as glibc's `libm.a` names, with a number for each GROUP. A name can stand
  for another script. Bald finds a
  file for every name that the reference reads, and never another one (`Opened.unique`). `Search` says what the theorems need
  to know about the caller of `find` and `find_script_input`: its directories, and that its lookups take what
  [CommandLookup](../verification/aeneas/CommandLookup.lean) says. A script can add directories with `SEARCH_DIR`. They come after the usual ones
  and count for the script itself, the scripts that it names and all later inputs, so `Searches` has a search for each list of added directories, and
  `Chain` hands the list from one input to the next. With `-nostdlib`, scripts add none. Inside `--whole-archive` a GROUP is no bracket: every member is loaded at once, so a second pass finds nothing. Like GNU ld, the reference passes over files for another machine
  ([LinkReferenceSuits](../verification/LinkReferenceSuits.lean)): an object, an archive by its first member, a script by its
  `OUTPUT_FORMAT`. The driver test compares 284 searches with GNU ld and Bald, and 195 with
  `--sysroot` or an unusual name after `-l`. `--sysroot` is any directory: marked names, the usual directories and absolute names in
  scripts below it get its spelling in front, byte for byte.
- [LibraryJudge](../verification/aeneas/LibraryJudge.lean) in the entry `library-target`: `bald_library_target::suits` gives every
  file the verdict of the reference (`judged`), whatever its bytes are. The first member of a thin archive is another file, or a
  member of one ([LibraryThin](../verification/aeneas/LibraryThin.lean)). `Reads` says what the reader of the
  file has to do, and `Beside` which file it opens for a member. `takes` decides for each path: it passes over a path without a file,
  and takes a file with fewer than 20 bytes, which a later stage refuses (`takes_table`). `Lookup` in `CommandLookup` only assumes what `bald-input-libsearch` finds at a path (`Finds`), and that it follows `takes`.
- [CommandOpens](../verification/aeneas/CommandOpens.lean): `opened_arguments` gives the claim's `Arguments` for these lines.
  `tree` makes the groups from the numbers in Bald's list. Every library script that the reference reads is covered.
  A script with a GROUP inside `--start-group` is left out (`Flat`).
- [CommandClaim](../verification/aeneas/CommandClaim.lean): `arguments` is stage 90 of Bald as one function, and `claim` is
  `ArgumentsClaim` for the commands that `Handled` allows: those with covered words. All claims are about links of a size that Linux and the memory allow
  (`BaldStage.Sized`): paths have at most 4096 bytes, and each file and the command fit into memory. That the machine is x86-64 follows from the link of the
  reference (`Equivalence.native`). The reference puts
  the objects between `--start-lib` and `--end-lib` into an archive before it edits them (`StaticLink.gathered`), so a command that
  it links has the tree of inputs that the claim needs ([CommandGathered](../verification/aeneas/CommandGathered.lean)). `whole` gives the claim itself once `Handled` holds for every command that both linkers know, which `CommandComplete` proves.
  All of this is about a driver that keeps `Driver`: the parser's first state, the search for libraries and the reader of scripts. [CommandDriver](../verification/aeneas/CommandDriver.lean)
  shows that there is one (`driver_possible`). That Bald's own search and reader keep it is assumed. Until 2026-12-25 nothing could keep it, because it promised a search
  for files larger than the address space, and the theorems said nothing.
  [CommandApplied](../verification/aeneas/CommandApplied.lean) applies `claim` and `arguments_claim` to one real command, `ld -static -o out c.o lib.a`.
- [CommandAsked](../verification/aeneas/CommandAsked.lean): the same for the options of every kind of x86-64 output. `asked` turns the state of the
  parser into the [settings](claim-stages.md#arguments) of the claim for system links, and `options_claim` shows that they are those of the Lean linker for all
  commands of `Handled` and a `Driver`. `options_whole` gives `Settings.Claim` if `Handled` holds for all of them. [CommandWitness](../verification/aeneas/CommandWitness.lean) has a command for which all hypotheses hold.
  [CommandExample](../verification/aeneas/CommandExample.lean) runs the translated parser and its last steps on real commands with `run_def`, so it has the states that the theorems
  about them assume (`Carries`, `CommandEnd.Ready`), and the options in the end. `agrees` goes from the relation `Carries` to the 43 conditions, and
  `settings_made` says what options the reference makes of a job. This is about the parser's state. The `LinkArgs` that `ElfBuildStates` makes of it
  are only tested, by `argument_stage.py`, apart from the fields in `BaldStageCommand.builds`.
- [CommandComplete](../verification/aeneas/CommandComplete.lean): `arguments_claim` is **`ArgumentsClaim` for the parser, without the condition `Handled`**.
  `complete` shows that every word which the reference reads is in Bald's tables, unless its option is in `unshared`, defines a name as another one, or asks for zstd
  (the static stages refuse the last two). It goes through the 1000 or so names of options once, as tables that Lean's kernel evaluates
  ([CommandRows](../verification/aeneas/CommandRows.lean)), and once by cases for their values ([CommandFits](../verification/aeneas/CommandFits.lean)).
  An option that is noted in `Job.given` stays there ([CommandGrows](../verification/aeneas/CommandGrows.lean)), so what the claim says about the end of the line holds after each word.
  GNU ld fails for `--fatal-warnings -soname a -soname= --no-fatal-warnings`, because the empty name counts when it is read. Bald only warns, since it
  goes by the end of the line, as both do for ignored `-z` words.
  A new option in the reference fails here until Bald's tables or `unshared` have it. `settings_claim` says the same for the options of all kinds of output,
  where `Paged` and `Simple` name the commands that are left out.
- `read` in the crate `bald-library-script`, proved in the entry `library-script`, reads such scripts for the driver that follows GNU ld.
  `bald_library_script::gather` calls it for a script and the files of each `INCLUDE`, and `parse_with_memory_and_dirs` sends all others to the general parser. The reference reads a library script
  with a small grammar of its own ([LinkReferenceLibraryScript](../verification/LinkReferenceLibraryScript.lean)) and refuses what GNU ld reads in
  odd ways, such as `a.o,b.o` (one name) or a name that starts with a digit (GNU ld drops the digit). `ScriptLists.read_run` shows that Bald reads
  each script for x86-64 that the reference reads, with the same commands in the same order: `INPUT`, `GROUP`, `OUTPUT_FORMAT`, `OUTPUT_ARCH`, `TARGET`,
  `SEARCH_DIR`, `INCLUDE` and an `ASSERT` of a number other than zero.
  [ScriptWords](../verification/aeneas/ScriptWords.lean) has the words, and [ScriptResolve](../verification/aeneas/ScriptResolve.lean) says which files
  `ScriptSource.resolve` opens for them. GNU ld reads a script with all files of `INCLUDE` before it opens the files that they name.
  [ScriptGather](../verification/aeneas/ScriptGather.lean) says what the reference reads (`Gathers`), and
  [ScriptWalk](../verification/aeneas/ScriptWalk.lean) that `gather` gives Bald's reader the same commands and directories in the same order
  (`gather_run`), if the reader keeps one part and reads one file as `Keeps` says. [ScriptReader](../verification/aeneas/ScriptReader.lean) proves that for
  Bald's reader, `parts::Reader`: it keeps each file with the number of its GROUP (`keeps`). Two steps are left to the caller, `Files`: to add the directory
  of a SEARCH_DIR, and to open the file of an INCLUDE. The structure `Scripts` in [CommandFiles](../verification/aeneas/CommandFiles.lean) assumes that
  they do so, and that the second uses `find_from_here` (`Includes.reaches`). Bald counts groups with 32 bits and gives up after the last number. So the theorems are about scripts of at most
  1 MiB (`BaldStage.Sized.scripts`), and the reader starts with room for all parts of 1000 of them. `gather` leaves scripts with more than 1000 files or more
  than 64 inside each other to the general parser. The reference refuses a link with more than 1000 scripts, so the claim does not depend on what Bald does beyond its limits.
  The Rust test `library_scripts` compares `bald-input-library-script`
  with the general parser on 400,000 texts, and the driver test compares random scripts with GNU ld and Bald.
- [CommandHanded](../verification/aeneas/CommandHanded.lean): `handed` says what `build_elf_args` computes and what it only moves. So `LinkArgs`, read
  with `told` as the example `show_options` reads them, ask for the same as the state of the parser (`told_same`). `Settled` has what no covered word
  changes, such as the order of the sections. `Passed` says what the driver
  does between the two functions.
- [CommandFinish](../verification/aeneas/CommandFinish.lean): `entry_added` says when the parser adds the entry point to the undefined names, and that
  nothing else changes. `finished_agrees` goes from the last word to `LinkArgs`. It assumes that the driver's earlier steps keep the options (`Finished`).
- [CommandSteps](../verification/aeneas/CommandSteps.lean): `finish_view` says that `bald_args_finish::finish` keeps the options of a GNU ELF command that
  needs no script (`Simple`), whatever the functions of `Rest` return. `View` has these options. `CommandEnd.end_agrees` joins it with `finished_agrees`.
- [ScriptRanks](../verification/aeneas/ScriptRanks.lean) in the shared entry `input-rank`: `EntryRanks::next` gives the names in a script their
  ranks. Neighbours share a rank exactly if they are in one GROUP (`ranks_alike`), and a script inside a group passes
  its own rank on (`next_outer`). For the inputs of the command, `scan_ranks_count` in
  [InputRanks](../verification/aeneas/InputRanks.lean) says the same.
- [LibraryReference](../verification/aeneas/LibraryReference.lean) in the entry `input-selection`: `find` gives the
  library that the reference gives, for `-lNAME` and `-l:FILE`. If that is not a shared library, a search
  for archives alone gives the same file. The reference refuses a shared library in a static executable.
- [ScriptPlaces](../verification/aeneas/ScriptPlaces.lean) in the same entry: `find_script_input` looks for a relative name in a
  library script next to the script, then for the name as it is, then in each directory (`places_in_order`). `find_from_here` looks for the file of an
  `INCLUDE`, in the same way but not next to the script (`here_in_order`).
  `script_directory` gives the directory that the reference names (`directory_exact`). As in GNU ld 2.44, it ends before all
  slashes in front of the script's name, and for a script in `/` it is the working directory. The driver test compares
  the paths of 128 files, with their spelling, with both GNU ld and Bald.
- [LibraryDirs](../verification/aeneas/LibraryDirs.lean) in the same entry: `x86_64_dirs` has the usual places of libraries in the
  order of the reference (`system_dirs`). The reference had left out three of GNU ld's until these were compared, so
  `CommandClaim` had assumed a search that Bald does not make. Now `Driver` gives Bald's search `x86_64_dirs` itself.
  `directory` tells the search which directory is next: those of the command, then the usual ones, then those of scripts, and
  nothing after the last one (`directory_order`). `Driver` takes the order from it (`Listed`).
- [SysrootMarker](../verification/aeneas/SysrootMarker.lean) in the same entry: `sysroot_marker` gives the length of a leading `=` or
  `$SYSROOT`, which are the bytes that the reference replaces by the directory of `--sysroot` (`marker_exact`). Bald asks it
  for `-L`, inputs and names in scripts, which used to compare the bytes in two places, one of which lost names that are not UTF-8.

The covered words are listed in the tables `scopes`, `sections`, `removals`, `kinds`, `operands`, `settings`, `names`, `choices`,
`requests` and `askers`. `keywords`
lists those of `-z` without a value (`Keyword` adds `max-page-size=` and `stack-size=`), `targets` those of `-m`, and `bases`
the two options for the address of the output. To cover another option without a value, or with a value that Bald keeps as it is,
add a row to `Setting` or `Named` in Rust and to its table, and a case to the four theorems about it. `Choice` is for options
that take one of a few words. `--build-id=uuid` only notes that the ID is random, and `Selection::resolve` draws it. An empty `-soname` keeps
an earlier name in GNU mode, and `name_library` notes the warning for `settle_front`.
`--icf` with its mode in the next word still goes to the other handlers. `level` has the numbers after `-O`, which
the reference only reads and ignores, like GCC's `-plugin` and `-plugin-opt=`. Bald notes the plugin, for inputs that need LTO. The theorems do
not say that it leaves the plugin alone without such inputs. After `-O0`, Bald merges strings only in GNU mode, which is the one covered here. [Stream 10](lean-linker-roadmap.md#stream-10-rust-equivalence) lists what connects
the theorems to a whole command.

The Rust test `both_routes_read_every_word_alike` in `bald-args-parser` sends every option name that Bald knows
through `words::read` and through the general handlers, with several values and next words, and compares the parser's state.

* Aeneas cannot translate a loop over `&[&str]` that also changes a structure with borrows of the same lifetime.
  `read_line` therefore gets the words through a private trait, `Line`.
* It mixes up the results of a generic function if the type argument contains a borrow. `words::plain` stays
  generic over the iterator for this reason.
* Kernel reduction cannot compare a Rust `str` with a literal. `pick_text` moves the question to a table of Lean strings.
* An enum's `Default` or `PartialEq` impl from another crate stays foreign unless `include` names it.
  `crate::_::default` matches only impls in the crate's root module.
* Aeneas prints the type of a function argument without its parentheses. A model that starts with `: TYPE := ` replaces the type.

### Headers of an ordinary ELF file

`HeaderClaims.claim` proves `HeaderClaim`, [stage 89](link-reference.md#the-stages-of-bald), for the translated
writers of notes, headers, section names and section headers. It covers x86-64 files without a linker script, in
GNU mode only (`Described.gnu`). Links in LLD mode, which plain `bald` uses, state wider alignments and make
the file longer for them. `Supplied` lists the assumptions:

* `Ready`: what the layout has to settle, in `Given`, `Rowed` and `Labelled`. For example, the table has room
  for exactly `count` rows and the spare ones, no more than 1170 rows are needed, and one loaded section with the
  name `.note.gnu.build-id` starts with the build ID. The RELRO range has its first page for itself and starts at
  bytes of a LOAD. `HeaderImage.within` proves from this and stage 85 that every header ends inside the file.
* `Shaped`: Bald plans the section names and headers with `section_names`, `headers`, `count` and `file_size`, for a
  file that is not too large. `HeaderPlan.gives` proves from it what the writers need.
* `Known`: the note has room for an ID of the size that the options ask for, and input sections have 32-bit numbers.
* Bald runs the functions in the order of `Made`: if they can make a file, it writes one that they make. And `write_build_id` changes only the ID.

`HeaderClaimExample` shows that these hold together for a link of two objects.

Nothing is said about the contents of the symbol tables, which the reference does not have. The parts are:

* `HeaderRows.headers`: `write_elf_headers` makes one `PT_LOAD` for each segment of the layout, `PT_TLS` and
  `PT_GNU_EH_FRAME` if the layout has them, and otherwise only rows that ask the kernel for nothing.
* `HeaderBytes.wrote`: the file starts with these bytes, and the rest does not change.
* [UsualFile](../verification/aeneas/UsualFile.lean)`.written` says the same for every kind of output, with the type of the file, and `read_back` that the claim's reader finds these headers in the finished file.
* `SectionNames.names`: each section header names a string that ends with a zero byte.
* `SectionRows.table`: the header table has an empty row, a row for each output section with its offset and
  size, the symbol tables and the names.
* `SectionBytes.wrote`: the names, zeros as padding and the table fill the end of the file.
* `SectionPlan.planned` and `sized`: the plan puts the table behind the names, and the file ends with it.
* `NoteBytes.written`: every note goes to the start of its section, or behind the bytes of the inputs there. The header
  for a build ID comes last.
* `HeaderNote.noted`: the note that the reference links has the same bytes. The reference checks its own object with
  `noteReads` before it links it, for x86-64.
* `HeaderRead` and `HeaderStage.table`: the reference reads the same headers back.
* `HeaderStage.leaves` and `headed`: the writers succeed for any symbol tables, and leave what `Headed` asks for.
* `HeaderImage.identified`: the reference can read the finished file, and finds the build ID in it.
  [LinkFinishRead](../verification/LinkFinishRead.lean) says when it can read a file.

`dynamic_links` and `relations` choose `sh_link`, `sh_info` and `sh_entsize`, which loaders ignore. The proofs
only assume that they return, and that `add_property` adds the size of the property. The records are `repr(C)`, and
the models of `ehdr_bytes`, `phdr_bytes` and `shdr_bytes` state their layout. Rust tests compare it. `write_notes`
itself does not translate because `ImageMut` holds a pointer: it copies each piece of `notes` to its place.

### The ELF driver

The driver of a fresh link does not run the [stages](link-reference.md#the-stages-of-bald) one after the other. It can mark
live sections while it binds names and scan relocations while it places sections. It lays the image out again until
sizes settle, and several threads write the file. It also has a route with one worker pool and one with two.
These modules prove that every route gives what the stages give in their order:

- [LinkSchedule](../verification/LinkSchedule.lean): a program as a table of words of calls, and all its executions, with any
  interleaving of parallel work. If each word keeps the contract of its function, no call starts before the calls
  that it needs.
- [LinkRoutes](../verification/LinkRoutes.lean): the Rust functions that do the work (`Calls`), what each needs, and the
  stages that they make up (`Stage`). `result` proves that a run of the driver returns what `Stage.link` returns, and
  fails only if that fails or a call outside of the stages does. `possible` proves that each value a call takes exists by then.
- [LinkRoutesMir](../verification/LinkRoutesMir.lean): the words and the contract of each function. `starts` and `driver`
  apply the theorems to them. `exits` lists where the driver leaves the covered links.
- [DriverPaths](../verification/aeneas/control/DriverPaths.lean): checks that these are the words of the compiled code, and that the
  list of exits is complete. [DriverGraph](../verification/aeneas/control/DriverGraph.lean) reads them from the control flow.
- [BaldDriver](../verification/aeneas/BaldDriver.lean): the same functions as `BaldStage.Stages`, so the join applies to the driver. `driver_equivalent` has no example yet.

`scripts/check-aeneas.sh --control` runs the check as `driver_routes`.

* The check finds a site by the name of the called function, a closure by a piece of its source
  ([driver.manifest](../verification/aeneas/control/driver.manifest)), and a result by following it to the test that looks at it.
  So it has no block numbers or digests, and an edit that only moves code needs no change.
* If the driver makes its calls in another way, the check prints the words that differ. Change the table if the new order is right.
  The proofs in `LinkRoutesMir` then say whether it still respects what each call needs.
* Without arguments, `DriverPaths` checks everything. With arguments, it checks the functions whose names contain one of them.
* One thread writes the input sections and also the notes that Bald makes itself, which the claims give to the
  headers. `Content` keeps the two apart.

### Calls found by name

Functions that start threads or do I/O do not translate. [CallPaths](../verification/aeneas/control/CallPaths.lean) reads their
control flow instead. It checks that all paths of a function make exactly the listed calls, in this order and with these arguments.
[GcCalls](../verification/aeneas/control/GcCalls.lean) uses it for section GC ([gc.manifest](../verification/aeneas/control/gc.manifest)),
[DispatchCalls](../verification/aeneas/control/DispatchCalls.lean) for the choice between nothing to do, a patch and a full link
([dispatch.manifest](../verification/aeneas/control/dispatch.manifest)), and
[TransactionCalls](../verification/aeneas/control/TransactionCalls.lean) for the order in which a link publishes, records and takes back
its output ([transaction.manifest](../verification/aeneas/control/transaction.manifest)). `scripts/check-aeneas.sh --control` runs them
as `gc_calls`, `dispatch_calls` and `transaction_calls`. To write a new view, leave `words` empty: the check then prints the paths that it finds.

* If two tests read the same value, `known` names them and `together` lists the outcomes that they can have together. Other paths
  cannot be taken and are left out, so a wrong list hides a real path. `faults` exchanges the outcomes of a test, and the check
  must then fail.

* An argument is followed back to a parameter, the result of a call, or what a structure holds. So the list says, for example, that
  `mark_roots` gets `pre.pinned` and that `finish_marks` gets the same groups to which the group for markers was added. `f#2` is
  the result of the second call of `f` in the order of the blocks, and `[a | b]` a variable that is set in several places.
* A new call to a function of section GC has to be added to a view, or to `aside` if it does not matter.
* It leaves out paths on which a call fails, and links where a script defines a symbol as an alias of an input's (`alias_edges`).
* That the listed order is what the theorems need is by reading, as is what the closures given to iterators do unless they have a view.

## What connects the proofs to Rust

* For [ordinary symbol binding](link-binding-mir.md) the functional
  backend translates the production function and its dependencies
  into Lean. A refinement theorem connects its return value, callbacks
  and state update to the contract used in the standalone proofs.
* The [executable reference linker](link-reference.md#from-translated-rust-to-loaded-bytes)
  connects a fold of the generated selector to both relocation paths
  and the loader's byte reads. The fresh path combines typed control
  flow with the functional translation of the Rust checks and stores.
  The replacement path uses the functional backend for the symbol
  and name readers, target resolution, and the writer. See the
  [lookup assumptions and external models](link-reference.md#reading-and-resolving-a-replacement-target).
  Run the focused check with
  `scripts/check-aeneas.sh /path/to/aeneas --reference`.
* [Sorted index lookup](link-closure-mir.md) and both
  [movement thresholds](link-adoption.md) have functional proofs too.
  The movement caller uses the control checks below.
* [Selective repair](link-demand.md) connects these contracts to the
  final set of adopted objects. It adds functional proofs for SIZE
  writers, ordinary and exported symbol rows, old symbol eligibility
  and the size-change predicate. Control checks cover reader selection,
  cache tracking and publication.
* [COMDAT](link-comdat.md) and [cache filtering](link-prefilter.md)
  combine proofs of the signature comparator and pinned-entry update
  with checks on the surrounding callers and callbacks.
* [Free room placement and cursor reservation](link-allocation.md) have
  arithmetic proofs and the free-list caller has control checks. The
  [cache stamp](cache-wire.md) proof covers the 40-byte writer loop and
  comparison given arbitrary metadata and read outcomes.
* The [replacement version encoder](dyn-writer.md#replacement-encoder)
  has a functional proof over arbitrary version lists.
  [RequiredVersions](../verification/aeneas/RequiredVersions.lean) and
  [WeakVersions](../verification/aeneas/WeakVersions.lean) prove which versions it is given. In the
  [version manifest](../verification/aeneas/control/imports.txt), a `+` prefix on an alias requests a table
  of typed writes as well as the control graph.
* The [version layout](dyn-layout.md) checks cover assignment, strength
  and provider selection. The [writers](dyn-writer.md) of the version tables have functional proofs.
* Both [GNU hash](dyn-index.md) entry points, the bucket and bloom
  dimensions, the total table size and the writer of the table have functional proofs.
* The [x86-64 relocation](dyn-emit.md) checks prove field equations
  for 16 successful constructor paths. [PltWriter](#small-crates-from-one-catalog) proves the writer of the
  [x86-64 PLT](dyn-plt-x86.md).
* The [writer decisions](dyn-flow.md) cover GOT insertion and selection,
  fast and ordinary TLS records, section dispatch, imports, IFUNC, COPY
  and PLT. A separate replay compares 115 native executions.
* [TLS layout](dyn-tls-layout.md) has functional proofs for the
  x86-64 section scan and the reservation predicate. Additional checks
  connect the template, program header and TP/DTP fields to the writers.
* [Placement](dyn-place.md) proves the segment and page calculations,
  all 18 script operators and both alignment policies. The caller checks
  cover section placement, segment accounting and script convergence.
* [Operator parsing](dyn-script.md) proves the result of the Rust prefix
  scan for arbitrary input bytes and a given discard callback result.
  A separate theorem connects complete tokens to the standalone parser.
* [Program headers](dyn-headers.md) compare 13 compiler layouts with
  both ABI tables. Functional proofs cover the PT_PHDR decision after
  interpreter filtering, four record sizes across 21 ELF targets and the
  debug-section room calculation. Separate proofs read the reservation
  sum and the GNU and LLD iterator chains from the compiled writer.
* [Relocation records](dyn-wire.md) prove both ELF32 conversions,
  including the first failing field, record stride and architecture
  accessors for the 21 loader fixtures, AMDGPU and x32. The caller checks
  cover cursor updates, implicit addends and byte swapping.
* [Section merging](dyn-merge.md) proves the prefix test, incremental
  slot arithmetic and trap exclusions. Lean also checks section name and
  rank switches, canonical byte strings, ordering, padding and placement.
* [Shard merging](dyn-shard.md) proves the shard index and ownership word.
  The two occupied-slot predicates use typed control flow. Path checks
  cover the order of slot reads, writes and bitmap updates during growth.
* [Backend selection](dyn-backend.md) proves the target predicates,
  type codes, TLS rules, authenticated packing and fallback updates.
  The [scan checks](dyn-scan.md) cover all 21 scanner choices, GOT
  reservations and IFUNC decisions. The [PLT checks](dyn-scratch.md)
  derive the scratch sizes from typed arithmetic and follow the
  guards that control which bytes are copied.
* [PLT instruction fields](dyn-plt-arch.md) include functional proofs of
  patchers, writer closures and address arithmetic. Separate operand and
  branch checks cover the callers, templates and remaining architectures.
* [Archive extraction](dyn-archive.md) proves group flag updates, scan
  order, visits, sweeps and definition encoding. The control checks
  follow seed filtering, serial commits, worker claims and atomic
  publication to both the name and its optional plain alias.
  [Restarts](dyn-restart.md) have functional proofs for each decision. RestartCalls finds the calls that start another attempt by name.
* [LTO resolution](dyn-lto.md) proves the nineteen decisions between
  joins in `resolve_one` against the extracted Rust branches and ABI
  constants. The predicates and lookup results are inputs at each cut.
* [Provider selection](dyn-select.md) proves the Rust import-type mapping
  and checks retained providers, weak references and version filters.
  [Relocation order](dyn-order.md) uses `-focus-function` to translate the
  actual sort key inside `records`. Lean proves the word reads, symbol
  lookup, category, secondary fields and checked reservation arithmetic.
  Separate graph checks cover the sort strategy and the writer's calls.
* For [dispatch](link-dispatch.md), [transactions](link-transaction.md),
  [cache I/O](link-partial.md) and [publication](link-rollback.md),
  the fork reads Charon's unstructured representation of whole Cargo
  packages. The [patch commit](../verification/aeneas/control/patch-commit.manifest)
  and [movement](../verification/aeneas/control/movement.txt) manifests
  select bodies, including closures and promoted constants. Selection
  must be unique. Branch directions, variant names, case labels and
  targets come from the typed graph.
* [Lean views](../verification/aeneas/control/Observe.lean) mark calls,
  assignments and branches as events, correlate repeated tests, and
  select loop or function boundaries. The search rejects an incomplete
  reachable state set. The library proves that successful search gives
  exactly the normal return traces under that view. The executable checks
  compare the resulting sets in both directions against the tables used
  by the proofs. The independent rustc text reader also replays all
  19 dispatch and 21 transaction tables.

In a [manifest](../verification/aeneas/control/headers.txt), prefix
a function alias with `+` for typed writes or `?` for both writes and
typed Boolean branches. Prefix a struct alias with `@` for its size,
alignment and field offsets on the extraction target.

A function pattern can end with a space, `@` and a literal source fragment.
For example, `prepare::{closure*}::{promoted_const} @Magic::NMagic` finds
the promoted constant for the interpreter predicate. The runner passes the
fragment to the fork's `-control-source` option. Charon must supply matching
source text and the combined selector must identify exactly one local body.
Use a distinctive fragment when sibling closures have the same signature.
The generated code still includes compiler-assigned names. See
[renumbering](#renumbering-proofs-after-an-unrelated-change) for shifted
blocks and locals.

The control checks concern call order and observable branches. They rely
on the supplied event meanings, operand labels and call contracts. They
do not prove branch feasibility, the arithmetic inside an operand label,
or the effects of the operating system. Aborts, unwind paths and executions
that never return are outside those trace tables. [Program digests](../verification/aeneas/control/control.sha256)
make changes to the emitted code visible even when the event language is
unchanged. Review changes in the Rust bodies and the corresponding views
before updating a digest.

## Renumbering proofs after an unrelated change

Blocks and locals are numbered in source order, so any edit to a function
moves the numbers that its proofs cite. When `control.sha256` no longer
matches, run

    scripts/renumber-aeneas-proofs.py PATH_TO_BUILT_AENEAS_FORK

rather than editing the numbers by hand. For each changed program it
regenerates the version that the recorded digest describes, aligns the two,
and rewrites the proofs in place. It exits with 1 and leaves the digests
alone while something needs a decision: a block or local that is gone, a
branch that leads somewhere new, a number that could belong to either of two
functions, or a deliberate break (`rejectChanges`, `edit`, `redirect`) whose
target changed. Edit those declarations and run it again. A second run does
not renumber a file twice. `--patch` does the same for the patch manifests,
which have no digests.

- **Lean is still the judge.** The tool only proposes numbers, so run
  `check-aeneas.sh FORK --control` afterwards.
- **Deliberate breaks** mostly guard themselves: `Observe.change` refuses an
  edit whose place is missing or already has that value. A `redirect` at the
  wrong block could still be rejected for another reason, which is why the
  tool insists on a decision there.
- **Baselines.** Usually the commit that recorded a digest regenerates it.
  `a8a817898` recorded one for code that had already moved on, so the tool
  then tries the commits before it that touched the package's dependencies.
  A shallow clone may need `git fetch --deepen=500`.
- **Not covered.** A function that moved to another crate counts as gone and
  new. Counts, as in `decisions "settled" fn_assign 9`, are left for Lean to
  reject. When `general` grew by five blocks, these also stayed: the
  cases and tags of the abstract graph in `GlobalGraph`, the block numbers in the
  `*Route` files that follow that graph, the start and first local passed to
  `collectAt`, and the last block passed to `sensitive` (too low a limit shows
  as fewer rejected deletions).

We replayed twelve past repairs (2026-12-23). Of the lines in the control and
patch proofs where only numbers had changed, the tool reproduced all but 14.
Four followed a function to another crate, two were counts, one was in a
bare list of blocks and seven were in code that had changed.
[The alignment and rewriting](../scripts/renumber_control.py) has
[tests](../scripts/test_renumber_control.py).

## Borrowed Rayon scopes (2026-12-20)

The callbacks in `link_inner` and `write_inner` now take a borrowed
`Scope<'borrow, 'scope>` by value. We generated the ELF driver and output
programs on both revisions. After accounting for the scope parameter
types, their outlives bounds and the compiler's numbered lifetimes, the
programs matched byte for byte. `Dispatch`
checked all 12 tables and `Headers`
checked the same reservation, emission, visibility and allocation rules.
Only the two program digests changed.

## x32 output (2026-12-20)

The [architecture proofs](dyn-wire.md) distinguish ELF address width
from GOT slot width on x32. For every relocation type and both linker
modes, [`x32_sites`](../verification/aeneas/DynBackendRefines.lean)
proves agreement with x86-64 SIZE classification and excludes a wide
absolute site from RELR packing. [The caller checks](../verification/aeneas/control/BackendRoutes.lean)
follow the wide case to `R_X86_64_RELATIVE64` and check the record
fields. [The PLT proof](dyn-plt-x86.md) holds for x32 too, with relocations of 12 bytes.

## AMDGPU output and cleanup (2026-12-20)

The [device ABI checks](dyn-wire.md) cover the new target and its
relocations. Two later changes affect the output and runtime programs.
In `write_inner`, the small-image test changes whether the mapping is
discarded in the background. The allocation blocks and typed writes
checked by `Headers` are
unchanged. In `run`, the device test after commit rejoins before
`start_sweep`. It moves subsequent event labels by eight blocks in
the Aeneas program and six in rustc MIR. Both readers still recover
the same [transaction traces](link-transaction.md).

## Building the tools in a cloud session

### Saved bald Cloud image

On the Debian trixie x86-64 image, run these commands at the root of Bald.
Keep the tools outside the checkout. Repeat the two shell settings in each
new shell.

```sh
scripts/setup-aeneas.sh --cloud "$HOME/aeneas"
source /workspace/tooling/bald-env.sh
export PATH="$HOME/aeneas/.cloud/lean/bin:$PATH" CHARON_TOOLCHAIN_IS_IN_PATH=1
scripts/check-crates-aeneas.py "$HOME/aeneas" bumpalloc-classes
```

Run the setup command again to resume or verify a warm build. See
`~/aeneas/setup-logs/` for apt, Charon, opam and Lake. For the ELF catalog
entry that checks `GroupTells.tracked_loads` in `GroupLinks.lean`, run

```sh
LEAN_NUM_THREADS=3 scripts/check-crates-aeneas.py --format elf --clean-only "$HOME/aeneas" resolve-extract-pipeline
```

This passed in 37 min 29 s in both overflow modes, including
`resolve-scan-order` and `resolve-lazy-shard`. Remove `--clean-only` to run
the 51 ELF mutations for this entry as well. Those were not run here.

The [CI action](../.github/actions/aeneas/action.yml) can use a GitHub Actions
artifact. Cloud builds from the fork and its Charon pin, using the same locked
Cargo build and OCaml 5.3.0. It installs the nightly in the image's Rustup home.
It verifies the two executable versions and the patched Charon library with
`check-aeneas-build.sh`. The saved session has no sudo, and the opam and
Mathlib cache hosts were inaccessible. The setup uses the following sources.

- Debian's signed trixie index for user-local opam and its tools. The image
  supplies GCC, make, GMP headers, pkg-config, jq, zstd and Rustup.
- A [subset of opam-repository](../scripts/setup-aeneas-opam.py) at a fixed
  Git commit. For archives hosted on erratique.ch and gitlab.inria.fr,
  the script pins upstream GitHub tags and Debian sources by SHA-256.
  It omits installation of Menhir's generated manual, absent from Debian's
  source archive.
- Lean's Linux release from GitHub, checked by SHA-256 and against both
  toolchain files. Lake builds the imported modules from the Git revisions
  in the fork's manifest, including the Mathlib and Batteries modules imported
  directly by Bald. Building Aeneas alone missed `Mathlib.Tactic.IntervalCases`
  in `Straight.lean`.

The tool pins are fixed. Debian bootstrap packages follow trixie updates.
Use a fresh directory when changing the OCaml package selection. A Lean
upgrade needs a new release checksum in [the Cloud setup](../scripts/setup-aeneas-cloud.sh).

Tested on 2026-12-26 with Aeneas `189389ad97`, Charon `bea3fcc27f`,
`nightly-2026-11-25`, Lean 4.36.0 and Mathlib `fc4f59e577`. I built the tools
in stages in a fresh saved session, then ran the commands above against that
directory. Allow hours for the first build. Lake alone took about 2 hours
23 minutes alongside other builds on four cores. The warm setup took 9.3 s
and Lake reused its 3,943 jobs. The proof took 87 s. Lean checked
`ClassBucket.least_sufficient_bucket` in both overflow modes and rejected
both `DRV6` and `BucketPower` in each. Opam warns that the fork's package
metadata lacks a maintainer. This does not prevent installation.

### Other Debian or Ubuntu sessions

`scripts/setup.sh` installs elan and the pinned Lean, but not Aeneas, Charon or
mathlib. Build those in the background with

```
scripts/setup-aeneas.sh ~/aeneas
```

It follows [the steps of CI](../.github/actions/aeneas/action.yml) and takes about
20 minutes on four cores. Then check one crate, or one format:

```
scripts/check-crates-aeneas.py ~/aeneas binary-read
scripts/check-crates-aeneas.py --format macho ~/aeneas macho-stubs
```

For quick work on a proof, add `--clean-only --keep DIRECTORY`. That leaves the
translation and the compiled modules in `DIRECTORY`. Then run Lean on the one
module you are editing, and the whole check once it compiles.

- With `AENEAS_CARGO_TARGET_DIR`, give each full run of `check-crates-aeneas.py` another `--keep` path. An edit in a
  dependency of the crate stays compiled there, and Cargo takes it for current if the next run has the same path. The
  observations then fail for the crate as shipped (`did not evaluate to true`).
- After the pin in `scripts/check-relr-aeneas.sh` moves, run the setup again.
- All checks call `scripts/check-aeneas-build.sh`, which also asks both tools from which
  commit they were built. A fork can be at the pin and still hold older tools: on 2026-12-25
  such a build made one correct proof fail, and entries had to be checked again.
  It also compares the fork's patched copy of Charon's OCaml library with the pinned commit's: a plain `dune build` keeps an old copy, and
  on the same day such a build translated `Result::Ok`, used as a function, as `Err`, which Lean accepted.
- If a step fails, its log is in `~/aeneas/setup-logs`. A second run continues.
- The session needs network access to GitHub, crates.io, static.rust-lang.org,
  opam.ocaml.org, releases.lean-lang.org and cache.mathlib.org.
- The script runs `make check-charon` before `dune build`. It prepares the
  `charon` OCaml library, without which dune fails with
  `Library "charon" not found`.

The WebAssembly program checks also need the apt packages `wasi-libc`,
`libclang-rt-18-dev-wasm32` and `libc++abi-18-dev-wasm32`, the three wasm32
Rust targets that they name, and Node 24.

## Digest updates and stale pins (2026-12-19)

Two problems caused the control check to fail on main from 2026-12-18.

- **Renames.** Moving `GotEntry`, `GotTarget`, `AuthEntry`, `IpltTable`,
  `IpltSlotId`, `CacheOutputIdentity` and `PopulatingMap` into their own
  crates changed 12 programs. Generating the same files at the merge base
  and mapping the old paths to the new ones made every file match byte for
  byte, so only the digests changed. Check a refactor the same way: generate
  at both commits, normalize the moved paths, and expect no other
  difference.
- **A real code change.** `bald_layout_script_pass::assign` gained
  `if short_table { header_floor = real_headers.min(phnum); }`. That
  inserted three blocks and one local before the segment-floor update, so
  `PlacementScript.lean`'s pinned writes from block 426 on pointed at the
  wrong rows (`decide` refuted `tests data_fn_assign`). The pins moved to
  blocks 429–437 and locals `_622` on. A theorem about the shipped
  function replaced both checks later (HeaderRounds).

`backend` imports the `DynWireMir` that `wire` compiles, but both ran in the
same parallel wave. `backend` could start first and fail with "unknown module
prefix". The `wire_and_backend` group now runs them in order.

Adding two orphan-diagnostic closures in `prepare` moved the interpreter
predicate from closure 16 to 18. The source-qualified selectors generated
the same Lean as explicit selectors at each revision. The reservation
calculation moved six blocks and its checked temporaries moved by 18.
The [scan checks](dyn-scan.md) also changed for deferred references and
imports from kept non-allocated sections. The additional control program
for `bald-layout-shape` connects consumed TLS sites to the warning
decision. The functional backend translates `Locations::push` to check
that the limit on displayed locations preserves that decision.

The runner waits for extraction and the independent octet build separately.
Bash disables `errexit` inside a function used as the left operand of `||`.
That previously allowed a failed selector or digest comparison to be masked
by successful compilation of the remaining modules. Either failure now
stops the run before the dependent proof groups start.
