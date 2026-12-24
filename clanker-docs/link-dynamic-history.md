# Incremental links across dynamic dependency graphs

A caller can stay the same byte for byte while a new version of a library changes what it does. So a
check of incremental links has to follow whole projects: several shared objects and programs, each linked
again and again, from the outputs that are there at that moment.

[A project](../verification/LinkHistoryDynamic.lean) has two trees of outputs, one from Bald and one from the
[Lean linker](system-link.md). Each link reads the libraries of its own tree, so the two linkers can have
different inputs, layouts, stubs and addresses.

[One policy](../verification/LinkHistoryPlanned.lean) covers all of them: ordinary, thread-local and freestanding outputs,
and clients of glibc. It links every recorded command with the Lean linker's own command line reader, on a
[fixed set of files](../verification/CoreLinkDisk.lean).

## What is proved

* **Updates in place** ([`LinkDeltaPlanned`](../verification/LinkDeltaPlanned.lean)). For any sequence of edits and any files at the start,
  an update of the previous output gives the same file or error as a link from nothing (`project`). The file is the finished
  form of one that passes the audit of its plan, and there are no stores exactly if nothing has to change (`installed`).
* **Installed clients** ([`LinkHistoryClientsProofs`](../verification/LinkHistoryClientsProofs.lean)). A new output has to work with every
  installed program and library that uses it. If one of them fails, both trees stay as they are, and
  [there is a specific client](../verification/LinkHistoryClientsFailure.lean) that would break. This finds the same first error as linking and
  comparing everything again (`history`).
* **What stays true** ([`LinkHistoryPlannedProofs`](../verification/LinkHistoryPlannedProofs.lean)). An accepted output was made by the stores that Bald
  reported, from its last output at that path (`published`, `repaired`). It keeps comparing equal after any later links of other outputs, also of its own
  libraries (`future`, `incumbent`).
* **The record** ([`LinkHistoryPlannedDriver`](../verification/LinkHistoryPlannedDriver.lean)). The arguments, the bytes of each input, the route and every
  step that the driver reported agree with each other and with Bald's tree (`recorded`). If Bald refused a link, the Lean linker
  has to refuse it too, and the old output stays (`rollback`). The two can phrase errors differently.

## What the comparison observes

Every comparison has all of this (`Checked`):

| Part | What it says |
| --- | --- |
| [`Programs`](system-link.md#in-memory) | Both files compare equal to the plan, section by section. Both load libraries of the same names in the same order, and each import of the output or of a library finds the same definition, with the same contents. |
| `settings` | Both bind at the same time, have the same kinds of hash tables, and both or neither have RELRO and packed relocations. |
| `SameStart` | Both have the same functions to run at startup and exit, in the same order. |
| `SameUnwind` | Both describe the same frames and exception handlers. |
| `SameSupply` | A library that exports thread-local variables has the same template, offsets and sizes. |

The role of a record can ask for more:

| Role | Also |
| --- | --- |
| `functions`, `library`, `language`, `startup` | For clients of glibc: the libraries' own functions at startup and exit are the same, and [later programs](#lookups-from-future-consumers) find the same symbols in both libraries. |
| `raw`, `exit-N` | [Both programs run](system-link.md#in-memory) and stop with the same status, here N, after the same calls, loads and stores (`Live.runs`). |
| `read-N` | They also load data (`Execution.loads`). |
| `write-N` | They also store to a variable with several names, and in the end all names hold the last value (`Execution.stores`). |
| `relay` | Each call goes [through the same functions](../verification/SystemLinkRoutes.lean) that only pass it on, in any library, to the same last one (`SameRoutes.at_operand`). |
| `nested-N` | The program runs, and its calls go through such functions (`SameNested.same_path`). |

The other roles only have different names: `scope`, `provider`, `consumer`, `scalars` and `pointers`.

For a run, [two points](../verification/LinkHistoryExecution.lean) are compared: when the program itself starts, after all constructors, and when it
stops. At both, every byte that was stored holds the last value under each of its names, wherever each file has it. The
trace and status are the only possible ones, whichever functions have been bound before. The interpreter knows the integer instructions
of freestanding programs and gives up on others.

### Lookups from future consumers

A library of a glibc client is also [compared as a whole](../verification/LinkHistoryLookupSignature.lean), with exports that nobody uses yet.
After any sequence of edits, `consumers` and `modules` let a new program put the current libraries in any order, at any
addresses. It need not have been linked when the libraries were accepted.

* [The finite test](../verification/LinkHistoryLookup.lean) compares all
  active rows for each spelling in order, erasing virtual addresses.
  It proves agreement of the loader's search for **every** request, with
  either weak-symbol policy, explicit and deferred version lookup and
  symbolic binding. Other providers can precede or follow the libraries.
  [Resolution](../verification/LinkHistoryLookupResolution.lean) retains
  the actual addresses of the two selected definitions and distinguishes
  missing weak references from definitions at zero.
* [Typed selection](../verification/LinkHistoryLookupTyped.lean) includes
  type, size and the loader's ambiguous-row error. Publication rejects
  duplicate symbol keys after erasing addresses. For a scope of these
  libraries with distinct SONAMEs, [the proof](../verification/LinkHistoryLookupOwners.lean)
  derives uniqueness for the combined tables at all placements. With
  arbitrary extra rows, this result requires that erasing addresses
  creates no new symbol equality within either complete scope. Search
  itself needs no such condition.
* [TLS selection](../verification/LinkHistoryLookupDirectory.lean) keeps
  module numbers and byte offsets, allowing distinct distances from the
  thread pointer. [The storage comparison](../verification/LinkHistoryLookupTls.lean)
  covers alignment, initialized bytes and the zero-filled extent, including
  modules with no exports. Corresponding bytes remain equal under valid
  memory layouts and matching block-relative updates.

These are lookup and storage guarantees. A later link still needs its
own checks for instructions, relocations, startup and callbacks.

### Executable histories

The [client replay](../verification/link_client_project.py) keeps two
glibc PIEs, a TLS DSO and its ordinary dependency in separate cold,
incremental, observed and reference directories. It updates a single
output at a time. One executable needs an extra symbol. A proposed DSO
without that symbol passes on its own and with the newer caller. It
fails against the older caller, so the proposal stays isolated. A
duplicate definition exercises actual linker rollback followed by a
null hit. The replay reconstructs a fast candidate before reading the
observed publication.

The fixture changes local-dynamic and general-dynamic accesses, including
indirect resolver calls, initial-exec and TLSDESC. It edits constructor
and destructor arrays, then switches to direct `.init` and `.fini` calls.
The finalizers update a private TLS word and write its low byte to
standard output. Exchanging them leaves the exit status at 59 but
changes that byte from 6 to 5. The [negative cases](../verification/link_client_controls.py)
also change the template, glibc inputs, transitive
snapshot, call trace, predecessor, rollback evidence and publication.

`scripts/check-relr-proof.sh --dynamic` runs this history, including
execution with ordinary binding, `LD_BIND_NOW` and `LD_BIND_NOT`.
On Linux x86-64 the 28 commands gave 25 accepted publications, 38
checks of already installed consumers, one linker refusal and two
proposals withheld by the replay. The native fast paths included 10
patches and two null hits. A separate directory executes the sparse
reference results in the same order.

[A second history](../verification/link_client_imports.py) combines
private callback state with exported initialized and zero-filled TLS.
It moves an imported word from offset 8 to 12 and back, resizes the
zero-filled tail and replaces the PIE with initial-exec, general-dynamic
and TLSDESC inputs. With the
caller untouched, a patch changes its status from 52 to 53. Removing
the symbol would break this caller and leaves the previous installation
in place. Redirecting the definition to a neighboring word produces
72 and redirecting the request to the zero-filled word produces 44.
The replay rejects both wrong offsets and the changed request. In 13
commands it accepted 12 publications including three patches, checked
12 installed consumers and withheld one replacement.

[The startup replay](../verification/link_client_startup.py) reuses
the same installation protocol with a raw PIE, one direct DSO and one
transitive DSO. A preinitializer seeds a public eight-byte object,
the transitive library adds to it and the direct library doubles it.
Four of those bytes have a second public name. The entry reads the
answer through a PLT or GOT call, then overwrites the object before
exiting.

A patch in the transitive dependency takes the untouched program's
status from 6 to 12. Replacing one callback with two changes their
order and the bytes visible at entry. The history exercises eager
and lazy binding, packed callback pointers, a failed link, two
withheld libraries and byte-for-byte undo in each tree. In 24 commands
the replay accepted 21 publications (three patches and five null links)
and rechecked 18 installed clients. The checker reports the full store
values and counts writes through aliases. The native runs also use
`LD_BIND_NOW` and `LD_BIND_NOT`.

[Four negative cases](../verification/link_client_startup_controls.py)
retain the same host exit code. They change a pre-entry value by 256,
change the subsequent overwrite, exchange two constructors with the
same net effect, or move only the partial alias. Two other cases
substitute stale inputs. A separate case checks the strict packing
comparison. With byte alignment in all three input arrays, Bald uses
explicit RELA while the reference packs its aligned output addresses.
The replay rejects that proposal even though both links succeed.
The accepted packed case specifies eight-byte alignment.

## Recovering a mixed project

[The guard](../verification/LinkGuardDynamic.lean) answers a different question. Here one tree has outputs of both linkers. Before a fast
output of Bald is used, it is compared with a fresh Lean link of the same inputs. If anything is wrong with it, the Lean linker's
output takes its place. For any files at the start and any proposed stores, there are three results (`correct`):

* Bald's file compares equal, with the libraries of that moment ([`guarded`](../verification/LinkHistoryPlannedGuard.lean)).
* The exact bytes of a fresh link, by stores into the previous output (`recovered`).
* A refusal with the message of a fresh link, which leaves all files alone (`refused`).

The previous output is always the last one that was used at that path (`last`), so a recovered library affects all later links.

[The recovery test](../verification/link_guard_dynamic.py) gives [the replay](../verification/LinkGuardDynamicReplay.lean) no saved
libraries and no finished files on fast paths. It checks 178 ordinary,
scalar, mutable and TLS commands, then repeats 45 steps with selected
writes suppressed. The stale edits change a caller, a transitive
function, a high byte invisible in the exit status, a store through
overlapping names, its initializer and a TLS initializer. Four subsequent
real plans reference superseded files. All ten cases must recover.
A separate Lean process links again with the actual mixed library tree
and must reproduce each recovered byte.
Unchanged consumers then run against that tree, including the three
binding modes and the multithreaded TLS test.

## Replay real commands

[The test](../verification/link_dynamic_project.py) builds a private
[observer](link-observer-build.md) from the same Cargo artifacts as
the production ELF binary. It maintains five output trees. The cold
Bald link, the ordinary incremental link, the observed incremental link,
the fresh Lean link and the updates by the Lean linker each use their own
libraries. At every command, both incremental Bald builds must take the
same route and publish identical bytes. The two Lean writers must also
agree byte for byte.

On x86-64 Linux with glibc, use an executable temporary directory on a filesystem supporting the
linker's file leases.

```sh
export LEAN_PATH=$(mktemp -d)
cargo build --locked -p bald-elf --no-default-features
(cd verification && python3 ../scripts/compile-lean.py --deps LinkHistoryPlannedGuard \
    --exe LinkReferenceLinker --exe LinkHistoryClientsReplay --exe LinkGuardDynamicReplay)
python3 verification/link_dynamic_project.py "$LEAN_PATH/LinkReferenceLinker" --linker target/debug/bald-elf
```

This is also part of `scripts/check-relr-proof.sh --images` and
`--dynamic`. With `--alone`, the replay does not check installed clients, for histories that change a library's interface.

The histories change an unused export, swap weak and strong
providers, redirect PLT and GOT operands, change symbol versions, change
direct and transitive dependencies and switch hash and binding options.
One edit changes the status from 26 to 32 through four wrappers without
changing either executable. Others [change an array](../verification/link_read_project.py) or
[a store](../verification/link_mutation_project.py) behind two libraries, or [the template, order and access models](../verification/link_tls_project.py) of
thread-local variables, with three live threads. Each successful executable runs
with default binding, `LD_BIND_NOW=1` and `LD_BIND_NOT=1`. Controls change
the recorded flags, providers, raw inputs, patch windows, store program,
rollback, publication and expected status.

[The probe](../verification/link_dynamic_sites.py) records the parsed
flags and snapshots named inputs at the cache check. On expansion it
also compares object bytes with the raw inputs, checks each DSO name
against its SONAME and records the selected order. A fast hit bypasses
expansion. The line format supports the fixture's whitespace-free
`ld.lld` commands, with `libN.so` for positive N and a separate list of
runtime dependencies. The files are stable during each invocation.
The probe sites, log capture, native code execution and the host loader
remain trusted. Neither the comparison nor the runtime checks establish
that every possible native link will pass replay.

## Theorems of the earlier audits

There used to be a separate audit for each profile of the older dynamic linker. They were deleted, and this is what replaced their theorems.

| Old theorem | New theorem |
| --- | --- |
| `LinkDelta.Dynamic`: `Request.fresh_link`, `repair_link`, `requests` | `LinkDelta.Planned.installed`, `project` |
| `LinkDelta.Dynamic`: `exact_target`, `exact_repair`, `edits` | `exact_repair`, `edits` in `LinkDelta.System` and `LinkDelta.Planned` |
| `LinkDelta.Dynamic`: `certified`, `no_stores` | `LinkDelta.finish_cache`, `patch_whole`, `patch_whole_null` |
| `LinkHistoryDynamic`: `Publication.dispatch` | `dispatched` |
| `Publication.result`, `repaired`, `both`, `fast_publication` | `repaired` |
| `providers` | `installed`, `rejected`, `LinkGuardDynamic.last` |
| `every_edit`, `every_record`, `at_edit`, `publication`, `record` | `anyPrefix`, `recorded` |
| `Agreement.bindings` | `Compare.Programs.same_import`, `library_imports`, `Compare.SameRun.found` |
| `Agreement.advertised`, `ExportAgreement.bodies`, `Agreement.scalars`, `pointers` | `Compare.Agreement.section_loaded`, `same_memory`, `Compare.Programs.same_bytes` |
| `Agreement.functions` | `Compare.SameRoutes.at_operand`, `Compare.SameCalls.functions` |
| `Agreement.exits`, `fast_exit` | `Live.runs` |
| `Agreement.nested`, `fast_nested` | `Compare.SameNested.exits`, `same_path` |
| `Agreement.reading`, `fast_read` | `Execution.loads` |
| `Agreement.written`, `fast_writes` | `Execution.stores` |
| `LinkHistoryTls`: `Same.definition`, `initial`, `isolated` | `Compare.SameSupply.same_variable` |
| `winner`, `Winner.reaches`, `Consumers.access` | [`found_finds`, `equivalent`](link-tls.md#the-same-results-without-a-profile), `Compare.Programs.same_thread` |
| `Consumers.values` | `LinkHistoryTls.memory_eq` for the variable that `equivalent` finds, `LinkHistoryLookup.Signature.memory` |
| `rollback`, `fast` | `Planned.rollback`, `repaired` |
| `LinkHistoryStartup`: `selection`, `prepare`, `edit` | `linked_alike` |
| `Execution.equivalent`, `Live.runs`, `future` | `LinkHistoryStartup.equivalent`, `Live.runs`, `incumbent` |
| `LinkHistoryClients.Elf`: `Live.application`, `Runtime.physical` | `live`, whose `Live` has the libraries and the comparison |
| `Runtime.indirect`, `Live.replaced` | `Compare.Programs.same_order` |
| `Runtime.callbacks`, `slots`, `privateTls` | `Compare.Programs.library_callbacks`, `library_words`, `library_threads` |
| `LinkGuardDynamic`: `View.linked`, `ordinary`, `tls` | `native`, `guarded` |
