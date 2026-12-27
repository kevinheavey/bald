# Proofs that copy compiled code

The control proofs (`verification/aeneas/control`) and some relatives quote the compiled code of a function with the
numbers of its blocks and locals, and compare digests. So nearly any edit of the function breaks them. Stream 130
replaces them. Don't add new ones: [state what a function does](aeneas.md#small-crates-from-one-catalog), or where the
order of calls is the subject, [find the calls by name](aeneas.md#calls-found-by-name).

None of them supports the main theorems: `BaldJoin`, `BaldDriver` and `LinkReferenceEquivalence` import none. The driver's
check (`DriverPaths`) and those with `CallPaths` (`GcCalls`, `DispatchCalls`, `TransactionCalls`) are not on the list, since they quote no numbers.

From 18 to 24 December 2026, 124 commits changed a digest, 97 of them without any Rust. None of their messages reports a
fault in Bald that such a check found. The one fault that they mention came out of a theorem about translated functions
(341866272d, notes out of order in large links).

The lists of these programs also named 489 functions, of about 1,100, that no proof read. They are gone too: each could change a digest
or, when a closure got another number, stop the check.

Of 121 digests, 86 remain. The merge manifest accounts for six of them (34 functions and constants).
For the three retired here, the Rust tests also exercise the faults from the old controls.

- `SlotRung.smallest_fitting_rung` specifies the least sufficient capacity. `smallest_slot_at_every_transition`
  checks both ends of each rung and the first refusal. Changing 48 to 47 admits 33 bytes in 96.
  Changing 32 to 31 lets the first unrepresentable request reach the doubling operation.
- `FoldedNames.folded_exact` fixes both array names and types. The chunk tests reject either exchanged legacy name
  and check that unrelated sections never ask for the input name.
- `OutputLookup.compatible_exact` equates compatibility with class equality. The section initialization test
  compares the fast predicate with the lookup key for equal and different types and flags.

**Repairs** counts the commits that changed the check after the one that added it, for the module with the most.
The verdict is a first reading until a row says "gone". "Covered" means that a newer theorem rejects the edits that the check rejects.

| Check | What it protects | Repairs | Verdict |
| --- | --- | --- | --- |
| `Headers`, `HeaderOrder`, `HeaderVisibility` | Layout leaves room for exactly the program headers that the writer makes, in the order of GNU ld or LLD | 17 | Gone: `HeaderCount`, `HeaderRows`, `SectionPlan`, and `dyn_headers_native.py` for the order |
| `ScanPaths`, `DeferredSites` | The relocation scan asks for the right GOT slots, imports and IFUNC entries on 21 machines | 13 | Partly covered for x86-64 (`ScanFile`, `LibraryNotes`). Rewrite the rest |
| `DemandPaths`, `DemandGates`, `DemandCache` | An incremental link patches the readers of a symbol whose size changed | 11 | Gone: `ReadersOfSize`, `CacheHeadEncode` and tests for the calls |
| `Transaction`, `LinkTransactionSites` | A link is published, or rolled back and its cache withdrawn, in the right order | 11 | Gone: `TransactionCalls` |
| `MergePacking`, `MergeLookup` | Each input section gets its output section, its offset and its padding | 10 | Partly replaced (above). The chunk digest still covers default aliases, lookup, placement calls and type merging. Check ordering, stores, geometry and the padding table before retiring the rest |
| `PlacementScript`, `HeaderFloor` | A script's layout is accepted only when nothing moves any more and the header table fits | 9 | Gone: `HeaderRounds`, `DynOperators`, and tests for long chains of counters and the carry-over of MEMORY regions |
| `ShardInit`, `ShardSlots`, `ShardSpelling`, `ShardWorker`, `ShardBinding`, `Occurrences` | Each name gets one entry in the table of globals, written before it is read | 7 | Gone: `SymbolStep`, `ShardTable`, `FirstWrites`, `SeenKeys` and tests for how a shard hands numbers on |
| `RestartGates`, `RestartPaths` | Archive members are selected again when a parallel choice was wrong | 7 | Gone: `LldWatch` and `RestartCalls` |
| `Global*` (25 modules), `Control*` (4) | A symbol gets the address of its definition, also in the parallel and the fast path | 6 | Values are covered by `GlobalValues`. Rewrite the fast path and the choice between the paths |
| `Tls` | Thread-local offsets and the header of the thread-local block | 6 | Probably covered: `HeaderRows`, `ApplyTls` and the proofs of `tls_layout_in` |
| `Allocation` | An incremental link reuses the smallest free room that fits | 5 | Gone: `RoomChoice` |
| `Planner`, `Movement`, `Selection` | An incremental link moves only what it may | 5 | Partly covered: `SpanUnion` (the ranges in `Planner` are gone), `CopyOwners`, `ComdatWalk`. Rewrite the rest |
| `Dispatch`, `LinkDispatchSites` | A link goes to the fast relink, the patch or the full link | 5 | Gone: `DispatchCalls`. The `Sites` read the same functions a second time, from rustc's dump |
| `OrderKey`, `OrderSort` | Dynamic relocations are sorted as the loader needs them | 4 | Rewrite |
| `Emit`, `Flow`, `FlowSlots`, `GotFlow`, `Plt`, `RelaFields`, `ElfExpr` | The x86-64 GOT, PLT and dynamic relocations hold the right fields | 4 | The relocations of thread-local entries are gone (stream 126): `TlsRecords` says for every entry, symbol and architecture which ones there are. So are the ones for the stubs of indirect functions (`IpltRecords`), except that the loops ask for each. `FlowSlots` still has the fast path, the loop and the place of each relocation, with the numbers of blocks. Rewrite the rest |
| `ArchivePaths`, `ArchiveQueue`, `ArchivePublication` | Archive members are chosen and announced to other threads correctly | 3 | Mostly covered by the `resolve-extract-pipeline` entry. The atomic stores need calls by name |
| `Hash` | The GNU hash table finds every exported name | 1 | Gone: `GnuTable`, and tests in `bald-output-dyn-meta` for the header, 32-bit files and wrong lists (stream 124) |
| `Writer` | The version tables of a shared library name the right versions | 1 | Gone: `VersionTables`, `SectionStart` and the test of `write_version_tables` (stream 124) |
| `Provider`, `Layout`, `Imports` | Versions and providers of shared libraries | 2 | In `Imports`, `RequiredVersions` and `WeakVersions` replaced what a patch adds, keeps and marks weak. Rewrite the rest |
| `PltI386`, `PltRisc`, `PltWords`, `PltFields` | PLT entries of the other machines | 2 | Rewrite |
| `BackendRoutes`, `ScratchPaths`, `AuthPaths` | The kind of each dynamic relocation, and PLT code without room in the file | 2 | The kinds of words are in `WordKinds` (stream 123). The choice of thread-local records is gone, too (`TlsRecords`). Rewrite the rest |
| `Publication` | Files are replaced atomically, and short writes to a cache go on | 2 | Gone: `TransactionCalls`, `WholeWrite`, `loaded_exact`, `CachePatches` |
| `Tables`, `Retention` | Packed relocations are patched | 2 | Rewrite |
| `LtoDecision`, `LtoChanges` | What the linker tells an LTO plugin about each symbol | 1 | Rewrite |
| `ShardGuards`, `ShardPaths` | Equal strings share one entry of the merge table | 1 | Covered: `MergeLongTable`, `MergeProbe` |
| `Placement` | Segments and pages | 1 | Partly covered by `DynPlaceRefines`. Rewrite the rest |
| `Wire`, `WireSwap`, `Records` | Records have the ABI's fields in the target's byte order | 1 | Rewrite |
| `LinkMutation*`, `LinkValidation*`, `LinkBuilder*`, `LinkCandidate*` (48 modules) | A patch of an existing output writes the bytes that a new link would | 2 | Undecided. No digests, few repairs, but they quote blocks. `LinkCandidate*` uses models of the builder and the validator that nothing ties to the code: to be replaced, by `build_sound` and `plan_sound` (stream 93) for what a valid plan is and `replaced` (stream 94) for what the patch writes |
| `LinkWindow*`, `LinkCut*`, `LinkDecision*`, `LinkTargetRela` (38 modules) | The parts of a patch that copy and compare section contents | 2 | Partly covered: `CopyWindow`, `CompareGaps`. Undecided |

`LinkReferencePartSites` and `LinkReferenceDynamicRuntimeSharedSites` only share the name. They quote no compiled code.
