# From ordinary ELF symbol requests to relocated targets

An unchanged caller can need a new target even if every byte in its object
is identical. An extracted archive member can satisfy another pending
request as a side effect. A competing group can discard the section that
used to define the name. Removing one edge can detach an entire cycle of
functions. Checking a list of changed definitions alone misses these cases.

[LinkPlan.step_targets](../verification/LinkResolveTargets.lean) applies to
every accepted patch or fallback in the executable Lean revision model.
Take an extraction trace, a surviving reference reachable from the roots
(or retained with GC off), its name, and either a strong demand for that
name or the existence of a surviving definition. The theorem derives a
**unique winner by position**. At a PC32 or PLT32 call with addend −4 the
decoded destination is that winner's current address. At an absolute
64-bit pointer with zero addend the eight output bytes give the same
address. No input identifies the winner or supplies the computed live
set. [Correct.targets](../verification/LinkResolveTargets.lean) also works
with the certificate produced by [audited](../verification/LinkAudit.lean)
for an accepted real image. These claims concern relocation fields. They
assume the site's role as a call or pointer and the supplied placement.

## Proof structure

* [select_exact and select_closed](../verification/LinkResolveArchive.lean)
  characterize an arbitrary number of archive pulls. The first eligible
  strong reference in demand order pulls the first provider in index
  order. A weak definition can satisfy it. Each pull removes a member
  from the pool and appends its references. The finite pool bounds the
  number of steps even through cycles. On termination every strong
  demand with a provider among the original objects is satisfied before
  group elimination. The trace relation checks the positions of both
  the demand and its provider independently of the executable scans.
* [Run.same](../verification/LinkResolveOrder.lean) says when the order of
  the pulls does not matter. If each name that a loaded object still wants
  has one provider in the archives (`Alone`), any order loads the members
  that the reference loads. `order_matters` has two providers of one name,
  and there another order loads fewer members. `Run.ordered` adds that if
  the members then come in the order of the archives, GNU ld also loads
  them in that order. `Queued.same` and `Queued.ordered` say the same for a
  linker that works through a queue, if the queue starts with every open
  demand and gets those of each loaded member. Bald's drain has this form
  until it notices a name with two providers or finds its members out of
  order. Its [steps](aeneas.md#small-crates-from-one-catalog) are proved one
  by one. That the loop around them is such a queue is not proved yet.
* [Agreed.same](../verification/LinkResolveAgreed.lean) also allows names with
  several providers. Any order loads the reference's members if, for each name
  that a loaded object still wants, one loaded member has it, and GNU ld's
  scan reaches that member first. The scan goes from the object that wants the
  name to the end of the pool and then around from the start.

  All of these are about one search (`select`) of one pool, after every named
  file. That is the reference's result for one archive. With several it
  searches one after another in the order of the command and repeats a group
  until nothing is added (`finish` in
  [LinkReferenceMixedGroup](../verification/LinkReferenceMixedGroup.lean)).
* [Agrees.exact](../verification/LinkResolveArchives.lean) covers these
  repeated searches (`Links`). They load the members that another linker
  loaded in any order, if those agree with the order of the visits
  (`Agrees`): each member was loaded for a name that no other loaded file has
  up to the end of its unit, and the visits reach a loaded provider before any
  member that was not loaded. A unit is a group, or one file outside of a group.
* [Uncontested.agrees](../verification/LinkResolveContest.lean) gets this from
  Bald's rule for the first provider of a name (`ScanOrder::key`).
  [Claims.exact](../verification/LinkResolveClaims.lean) gets it from a queue in
  which each name of several archives has an owner, as in
  `bald-resolve-extract-chosen`, if Bald reports no contested name. If it does,
  Bald starts again and takes the references in the order in which GNU ld visits
  their providers (`settle_in_scan_order`).
  [Replay.exact](../verification/LinkResolveReplay.lean) proves that such a run
  loads the reference's members, in the same order. The first two leave
  out tentative (COMMON) definitions, and archives with a name in two members. The replay has both. A name in two
  members goes to the next one behind the member that wants it, and then around, as in `later_provider`. The model has no
  owner for a name. It says instead what `after_provider` and `admits` check before Bald loads a second member with a name. It also has
  no record of names that were already defined when the scan passed them (`skipped`), which in random links mattered only for a name with a weak, a COMMON
  and a strong definition. The claims leave such links out (`Overtaken`).
  A named file defines a name there only once it is read, so a library or an object may come behind an archive that has the same name.
  Bald leaves out a reference if such a file comes before the provider's turn (`read_first`, `group_shadow`). `hidden` and `grouped` in
  [LinkResolveShadows](../verification/LinkResolveShadows.lean) show that the replay does so too, and `between_replay` has a small link of that kind. So do the theorems
  about Bald's own loop (`scan_loads`, `tracked_loads`). They assume that Bald leaves out the right references (`Late` and `rows` in
  [ScanReplay](../verification/aeneas/ScanReplay.lean)), and `members_exact` still asks that a named file comes before all archives with its names (`Command.early`).
  [finish_passes](../verification/LinkReferenceArchives.lean) says that
  `finish` makes these searches, if the group has no group in it. The
  reference reads the files again for each stage and numbers them anew.
  [catalogue_same](../verification/LinkReferenceReading.lean) says that this does
  not change which members are loaded.
  [command_links](../verification/LinkReferenceStages.lean) joins the stages:
  the files that the reference selects for a command in GNU ld's order are
  those that `Links` loads, if no group is in another. This holds for both
  readings of a static link, `.reference` and `.runtime`.
* [Request.loads](../verification/SystemLoads.lean) says the same for the Lean linker with the system stages, so also for links with shared libraries: `Request.choose` loads the
  files that `Links` visits, in that order. The libraries of `--as-needed` that the link does without are no inputs of `Links`, as they are none of Bald's scan. A group counts as one unit.
  [search_links and run_without](../verification/LinkResolveSearch.lean) have the general reasons: one search asks for each candidate
  whether a missing name wants it, the other asks for all missing names which member comes next, and a file that is never loaded changes nothing. The assumptions (`Firm`) leave out
  - tentative definitions, two libraries with one SONAME, and names that the command asks for between its inputs
  - a library of `--as-needed` that stays, if a hidden reference asks for one of its names, or if another library names it as a dependency and some library asks for one of its names
  - a file that loses a COMDAT group with a name that nothing so far defines.

  [loads](../verification/SystemLoadsExample.lean) shows that they all hold for a link with an object, an archive that is searched twice, and three libraries, of which the link does
  without one. Bald's files still have to say what the Lean linker reads in them (`Says`).
* [losers_exact](../verification/LinkResolveCorrect.lean) says a section is
  masked exactly when it belongs to a group preceded by another group of
  the same signature. Every member of a losing group is removed before
  strength is compared. [lookup_ordered and accepted_exact](../verification/LinkResolveContract.lean)
  characterize the winner and acceptance using the ordered survivors.
  A strong definition wins over weak ones. With only weak definitions the
  earliest wins. Duplicate strong definitions and unresolved strong
  references reject a strict link. A missing weak has no winner and
  projects to zero in the standalone static address model.
* [live_exact](../verification/LinkResolveSections.lean) proves both
  directions of equivalence with finite paths from roots, including
  cycles and disconnected graphs. The graph algorithm terminates by
  consuming edges. For reuse, agreement on roots and on outgoing edges
  of old live nodes suffices to ignore changes in dead regions.
  [active_iff](../verification/LinkResolveTargets.lean) derives these
  paths directly from surviving sites and positional winners.
* [slot_reuse_exact](../verification/LinkResolveVisibility.lean) separately
  treats a resolved ordinary definition in LLD mode. For the same name,
  a binding remains equivalent under **every** earlier loader result
  exactly when its local value and interposability agree. This captures
  changes to visibility and symbolic binding even at a fixed address.
  It takes effective visibility, script exclusion, dynamic-list membership
  and earlier lookup as inputs. The static revision theorem does not
  extend to arbitrary DSO loading.

## Connection to Bald and limits

[LinkResolve](../verification/LinkResolve.lean) models regular native
inputs followed by one indexed archive, ordered by the chosen demand
policy. It consumes symbol rows in effective load order, globally unique
section IDs, interned name keys and group membership. The
[object reader](../verification/LinkObjects.lean) uses the definition value
as a section offset. The layout supplies the base. The native selection
fixtures use distinct marker words as values so that equal-rank winners
are observable independently of their addresses.

[prefix_exact](../verification/LinkResolveContract.lean) proves the
corresponding first-weak and first-strong summaries and accumulated strict
collision flag agree with the ordered specification for lists of any
length. The [MIR binding proof](link-binding-mir.md) connects these
summaries to the ordinary Rust selection transition. It assumes effective
load order. [ReferenceState](../verification/aeneas/ReferenceState.lean)
covers the undefined references that arrive between definitions.

The walk of a shard is proved in [bald-resolve-walk](../crates/bald-resolve-walk/src/lib.rs),
in GNU and LLD mode:

* [SymbolStep](../verification/aeneas/SymbolStep.lean): what one symbol does to the
  global of its name.
* [ShardWalk](../verification/aeneas/ShardWalk.lean): the shipped loop over all files and
  symbols gives each global exactly the symbols with its name, in order. Without
  `--allow-multiple-definition` it reports exactly the globals with a second strong definition.
* [SymbolWalk](../verification/aeneas/SymbolWalk.lean): the result of any number of steps,
  also if files are not visited in load order.
* [ShardWinner](../verification/aeneas/ShardWinner.lean): after the loop, every global has the
  definition that the reference linker picks, unless the reference has two strong ones. Bald
  reports exactly those names. With `--allow-multiple-definition` it reports none, and picks the
  same strong definition as the reference: the one loaded first.

The theorems say what the loop returns, not that it never panics. They assume:

* **For each name** (`Named`): both linkers list the same definitions, each in its own order.
  `loaded_before` orders the weak ones as they were loaded, and with
  `--allow-multiple-definition` the strong ones too. The alignment of a tentative
  definition is a power of two.
* **For the table** (`Lawful`): the loop is generic over a trait that numbers a symbol and
  finds the global of that number. The laws say that both results depend only on the place
  of the symbol, and that a global changes only when the loop changes it. A table that has to
  know more about a visit can choose any relation that `resolve_symbol` is proved to keep
  (`LawfulFor`, `Steady`). The
  [real table](../crates/bald-resolve-walk/src/region.rs) keeps them:
  [ShardTable](../verification/aeneas/ShardTable.lean) proves that for the functions that number a
  symbol and spell its name, and [FirstWrites](../verification/aeneas/FirstWrites.lean) for the
  uninitialized memory of the globals. In their models, a read of memory that nothing wrote fails,
  and a slot takes only the number that it should get. `Region` itself borrows its globals mutably and
  does not translate. Its methods only hand their arguments on, which tests cover.

A GNU unique definition counts as a strong one. In LLD mode that is wrong if the name also has a weak
definition: LLD keeps the first of the two. The reference refuses such a link in LLD mode, and the
proofs leave it out (`Plain`), as they do unique symbols with `--allow-multiple-definition`. Bald
follows LLD there. What a report prints, and the cases in which `Clashes::report` stays silent, such as two equal absolute
definitions, are not proved either.

### Which code chooses the archive members

Bald took the 280 links that `verification/link_reference_covered.py` makes in both modes in December 2026. This is the code
whose result it used:

| Links | GNU mode | LLD mode |
| --- | --- | --- |
| 210 freestanding | none, no archive member is named | the same |
| 4 freestanding (rustc) | serial steps of `drain_with_threshold` | `bald_resolve_extract_onepass::decide` |
| 66 with a C library | `settle_in_scan_order` | `bald_resolve_extract_onepass::decide` |

In GNU mode 42 of the 66 start with `settle_in_scan_order`. The other 24 take it after a first drain, which called `speculate` in 8.
No link reached `bald_resolve_extract_unordered::drain` or `lld_order::settle`.

What the scan meets in these 66 links, counted with a changed Bald in GNU mode on 2026-12-25:

| | Links | References with a turn |
| --- | --- | --- |
| Any reference that waits for an archive | 30 | 17,053 |
| A name that two members of one archive define (`dup`) | 4, all `g++ -static` | 24 |
| `later_provider` gives another member | 0 | 0 |
| `GroupPasses::allows` skips the visit | 0 | 0 |
| A COMMON symbol | 0 | 0 |
| A reference that `take_late_references` put aside | 0 | 0 |

`Replay` is written by hand after `settle_in_scan_order`, and [ScanStart](../verification/aeneas/ScanStart.lean) proves that the Rust
takes its steps and loads the reference's members ([with these assumptions](lean-linker-roadmap.md#stream-10-rust-equivalence)). Its parts stand for these functions. The rows that name a proof have one about the Rust:

| `Replay` | Rust |
| --- | --- |
| The queue, and that the earliest item comes first | `Waiting::push`, `pop` and `discard_current` ([ScanTurn](../verification/aeneas/ScanTurn.lean)) |
| `Due` and `Due.next` | `Visit`, `ScanOrder::next_visit` and `next_sweep` ([ScanVisits](../verification/aeneas/ScanVisits.lean)) |
| `Seeds`: the first turn of each reference | `wait_for_first_visits` ([ScanFirst](../verification/aeneas/ScanFirst.lean)) |
| `drop` | `has_turn` ([ScanDrop](../verification/aeneas/ScanDrop.lean), except for COMMON symbols), and `serial_step` where it loads nothing |
| `drop` for a COMMON symbol, which can wait again | `wait_for_strong` |
| `load` | `serial_step` ([ServeScan](../verification/aeneas/ServeScan.lean)), `OrderedRecord::record` ([ScanRecord](../verification/aeneas/ScanRecord.lean)) |
| `ThenAll`: what a loaded member asks for | `append_rows`, `wait_for_next_visits` with `later_provider` ([ScanWait](../verification/aeneas/ScanWait.lean), for any `later_provider`) |
| Nothing, without a linker script | `MapWalk::advance`, `script_visit`, `script_allows`, `script_source` and `extracted` ([ScanScript](../verification/aeneas/ScanScript.lean)) |
| Left out | `Skipped`, `GroupPasses::allows`, linker scripts |

The proof about `next_sweep` assumes that the table orders the archives as the command does (`Placed`). Stream 90 has proved that
`bald_input_rank::scan_ranks` [gives the inputs the groups of the command](aeneas.md#command-lines-of-an-ordinary-elf-link).
[ScanSeat](../verification/aeneas/ScanSeat.lean) proves `Placed` and [`Seated`](lean-linker-roadmap.md#stream-10-rust-equivalence) for
the ranks and archive starts that `ScanOrder::new` computes (`complete_ranks` and `archive_starts`), if the inputs lie in the order of the
command (`Laid`). Each named file then needs a shelf of its own, and an archive that a group names twice in a row counts as one.
That `new` passes the inputs' names and ranks to these two functions is compared by reading, because Aeneas can't translate
the trait `ExtractionInput`.

Bald queues no reference to a member that is already loaded, and `discard_current` drops those that wait for one. `Replay` keeps them,
but they change nothing ([Replay.idle](../verification/LinkResolveIdle.lean)).

The [archive queue](../crates/bald-resolve-extract-drain/src/lib.rs),
[group walk](../crates/bald-resolve-comdat/src/lib.rs),
[ordinary binder](../crates/bald-resolve-binding/src/lib.rs) and
[binding policy](../crates/bald-layout-dyn-common/src/binding.rs) support
additional cases. The model excludes interleaved eager and lazy arrivals,
alternative extraction frontiers, COMMON, GNU unique, legacy linkonce,
symbol versions, aliases, IFUNC, TLS, LTO and script interpretation.
All ordinary strong declarations in selected objects count as demands.
The strict policy can reject inputs a real driver accepts after GC.
The graph proof requires all relevant edges and roots as inputs. The
static planner builds ordinary relocation edges and uses an explicit
root list. Extra roots and special dependencies such as unwind metadata
need separate treatment.

## Reproduction

Run `scripts/check-relr-proof.sh --images` with the
[Linux prerequisites](relr-files.md#reproduction-and-evidence). The script
checks the proof modules and [examples](../verification/LinkResolveExamples.lean).
[LinkResolveNative](../verification/LinkResolveNative.lean) emits both
assembly and predictions before seeing any linker output. The
[reader](../verification/link_resolve_cases.py) checks 147 fresh x86-64
Bald links in LLD mode.

| Cases | Observation |
| ---: | --- |
| 67 | Winning marker words read through relocated pointers, zero for unresolved weak references, and exact membership including backward archive dependencies and competing providers |
| 11 | Ten duplicate diagnostics and one missing strong definition |
| 64 | Every directed graph on three sections without self edges, comparing all surviving node symbols with GC enabled |
| 5 | Five symbolic binding modes, each with 16 combinations of visibility, strength and symbol kind. All 80 slot relocations must name the expected symbol or be relative with the correct local addend |

The native cases are differential tests. All checks run outside production
linking.
