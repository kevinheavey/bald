# Incremental links across dynamic dependency graphs

A caller can be byte-for-byte unchanged while a new provider changes
its result. [Project replay](../verification/LinkHistoryDynamic.lean)
keeps a separate set of output paths for Bald and the
[Lean linker](link-dynamic.md#rebuild-from-a-previous-image). Each tree
uses its own direct and transitive DSOs. The same request can therefore
lead to different input bytes, layouts, stub shapes and load biases.

## What is proved

* [Project equivalence](../verification/LinkDeltaWorkspace.lean) holds for
  any finite sequence of edits and any initial files. At every prefix
  Lean's sparse writer and a fresh link return the same diagnostic or
  entire file and leave identical sets of visible files. The input
  preparation function sees those files. The result covers ordinary
  dynamic jobs, TLS and glibc startup.
* [Native comparison](../verification/LinkHistoryDynamicAgreement.lean)
  is conditional on replay accepting the evidence. For each successful
  ordinary DSO or PIE it builds a fresh Lean link with the current
  reference providers. It compares that link with the Bald candidate,
  using the current native providers. The candidate on a fast path
  comes from the last successful publication at this path and the
  [observed write program](../verification/LinkHistoryStores.lean).
  A null hit gets no writes. The final publication must also match
  the candidate byte for byte.
* [Every record](../verification/LinkHistoryDynamicRecords.lean)
  has a checked prefix, an [argument parse](../verification/LinkHistoryDynamicInvocation.lean)
  and [driver evidence](../verification/LinkHistoryDynamicDriver.lean).
  The recorded input bytes at each position must be the requested object
  or the last native publication of the named library. This includes
  libraries that might be discarded under `--as-needed`. Runtime-only
  snapshots have a separate list of path keys. The call sequence
  distinguishes full expansion, retry, patch, replacement, unchanged
  output and refusal. A refusal requires a failed Lean link, a rollback
  trace and identical before, after and preceding output bytes. Both
  trees remain unchanged. The two linkers can phrase errors differently.

## What the comparison observes

All roles check the reachable dependency graph and
[bindings throughout its scope](link-dynamic.md#transitive-symbol-bindings),
including the selected provider, version, visibility, weak references
and addends. They also check search paths, local binding, eager binding,
the requested hash tables, GNU RELRO and the presence of RELR.
The caller chooses the additional observation to establish.

| Role | Evidence beyond scope and settings |
| --- | --- |
| `provider` | [All exported functions](../verification/LinkHistoryDynamicExports.lean) in both directions, including uncalled functions. These must be sized and have matching loaded code. |
| `consumer` | [Every supported caller operand](../verification/LinkHistoryDynamicBindings.lean) reaches the same declared function and body through a PLT or GOT site. |
| `exit-N` | A directly calling PIE also has a nonempty matching execution trace ending in status N. |
| `relay` | Follow [intermediate calls](../verification/LinkHistoryRelayPath.lean) at every supported operand. Check the sequence of wrappers and the entire leaf function body. |
| `nested-N` | A PIE executes at least one intermediate call. Both executions use the same sequence of routes and finish with status N. |
| `scalars` | Compare all loaded bytes of a nonempty exported data contribution after any sequence of lazy calls. |
| `read-N` | Follow imported calls, tail jumps, scalar reads and full integer returns through either dependency graph to status N. |
| `write-N` | Require an imported call, a scalar read, an executed write through overlapping names and the same final value for every written byte. |
| `pointers` | [Pointer fields](../verification/LinkReferenceDynamicComparePointersProofs.lean) agree on local targets and symbolic lookups. Non-pointer bytes agree after any prior lazy calls. |
| `scope` | No extra observation. For example, link a DSO before supplying the executable that may interpose its definitions. |

[fast_exit](../verification/LinkHistoryDynamicExit.lean) combines the
prefix, the old output, the actual native writes, the independent sparse
patch, the fresh link and both executions. It applies at any accepted
fast `exit-N` record, including a null hit. The program proof uses the
[integer instruction and leaf-call model](link-dynamic.md#exit-status-from-bound-calls).
[fast_nested](../verification/LinkHistoryDynamicExit.lean) gives the
corresponding result through a chain of wrappers. At each hop the proof
follows the loaded instruction to a direct local definition, PLT stub
or GOT slot and recovers the next function at that image's own address.
The proof of each lookup allows arbitrary prior lazy calls.

[The decoder](../verification/LinkHistoryRelayDecode.lean) accepts tail
jumps and single calls surrounded by an eight-byte stack adjustment and
a return. These wrappers pass the integer arguments and result through.
The checker bounds the search to 64 functions per route. Neither model
covers arbitrary machine code, constructors or the host loader implementation.

[fast_read](../verification/LinkHistoryDynamicExit.lean) applies the
[call-chain interpreter](../verification/LinkReferenceDynamicChainProofs.lean)
to a fast publication. Each trace must contain an actual call and data
read. The traces agree on the provider, field offset, width and value
of every load. [The proof](../verification/LinkHistoryRead.lean)
follows each event from the entry point using the loaded instructions
after arbitrary lazy calls. [The history](../verification/link_read_project.py)
changes an array behind two DSOs and checks the status of the unchanged
PIE. Controls redirect a read to another field of equal value, redirect
it past the end of the object and change the high byte while preserving
the low eight exit bits.

## Writes through overlapping names

[fast_writes](../verification/LinkHistoryDynamicExit.lean) adds a store
to a byte covered by two distinct exported symbols. The function taking
the pointer can live in a different DSO from both its caller and the
data. The check keeps the whole sequence of stores, including values
overwritten before the next load.

For every written byte, [the state theorem](../verification/LinkHistoryMutation.lean)
identifies its address in each loaded object, the complete set of
exported names and offsets denoting it, and its final value. Each
address must be writable and outside the protected loader regions.
The last store determines what every alias sees after the call, for
any preceding lazy binding history. The theorem makes no equality
claim about unrelated, unwritten data. It describes a new execution
after each link. A running process keeps its own memory.

[The test](../verification/link_mutation_project.py) changes the updated
word of a two-word array behind an unchanged wrapper and PIE. The
second public name covers just one word. The edits change a stored
value from 42 to 298, overwrite a wide store with narrower ones, edit
the initializer, reject a conflicting definition and move the alias
and write to the first word. On each successful PIE link a separate
loader reads the actual addresses, the whole return register and
both names' contents after the call. Controls alter a store that will
be overwritten, a high byte, a destination and the alias location.
A write to an unshared byte and a read without a write must both
fail the stronger role.

## TLS across edits

[TLS replay](../verification/LinkHistoryTlsProofs.lean) uses the same
driver events and pre-store programs, with a separate comparison for
DSOs defining or importing thread-local objects. It checks the direct
provider order against the last successful publications in each tree.
For general-dynamic calls, Bald reads the loader as a trailing input.
Lean supplies the resolver ABI implicitly. The [driver check](../verification/LinkHistoryTlsDriver.lean)
requires the captured loader bytes, SONAME and a nonempty, defined
`__tls_get_addr@GLIBC_2.3` function.

* Providers must agree on [symbol names, offsets, sizes, alignment and
  the full initial template](../verification/LinkHistoryTlsTemplate.lean),
  including zero-filled storage. Dynamic symbol ordering and file
  offsets may differ.
* For each use, [Consumers.access](../verification/LinkHistoryTlsCalls.lean)
  follows the installed GD, IE or TLSDESC operand to the selected module
  and byte offset. It allows different load addresses, prior lazy calls
  and supported lowering to IE.
* [Consumers.values](../verification/LinkHistoryTlsMemory.lean) then
  proves equality of in-bounds reads after writes. Only the ordered
  offsets and bytes written to the selected thread's copy of this
  module must agree. Writes to other modules and threads may differ
  arbitrarily within their blocks.

The [native history](../verification/link_tls_project.py) changes initial
values, the zero-fill alignment, provider order, consumer code and
access models. A duplicate definition is followed by a null link.
Three live threads check the initialized addresses and write distinct
values. These are new loads after each successful link. The proof does
not model changing a module in a running process.

To check the theorems and their axiom dependencies, use the pinned Lean
compiler in the repository root.

```sh
export LEAN_PATH=$(mktemp -d)
(cd verification && python3 ../scripts/compile-lean.py --deps \
    LinkDeltaDynamicProofs LinkHistoryDynamicProofs LinkHistoryTlsProofs)
```

## Clients that stay installed

[Client histories](../verification/LinkHistoryClients.lean) keep the last
successful recipe at every path in two independent directories. A recipe
can read only its named direct and runtime libraries. A proposed edit
first builds the native candidate from its own predecessor, then repairs
the reference file with the sparse writer. It checks the new file and
every installed consumer that names the changed path, including clients
that received no link command. A failed build or comparison leaves both
directories and every recipe intact.

[The proof](../verification/LinkHistoryClientsProofs.lean) compares that
algorithm at every prefix with rebuilding the requested file from scratch
and revisiting **all** installed recipes. Even the first error agrees.
Starting empty, each installed path has exactly one current recipe. An
edit to another path preserves both files of an existing client, and
those files still pass the comparison in the new directories. The
reference client's bytes must match a fresh link on its current inputs.
If an ABI change requires a new caller, this guard rejects a provider-only
update. This is a publication policy for the replay. Bald itself does
not keep this client registry.

### Glibc clients and independent libraries

[The ELF policy](../verification/LinkHistoryClientsElf.lean) prepares
an ordinary leaf, TLS library, language library or glibc PIE using
the current reference providers. It requires the native and reference
runtime graphs to use all the supplied files from their own trees.
The split between direct and runtime-only inputs is checked, as are
the SONAME order, the full multiset of direct provider bytes and the
ordered bytes of the runtime-only suffix. Both sides may rearrange
code, loader slots and symbol tables.

[For every surviving client](../verification/LinkHistoryClientsRuntime.lean)
the proof recovers the two current dependency lists by path. It applies
the [runtime comparison](link-tls.md#independent-runtime-dependencies)
to the actual files. It preserves application bindings, the symbols
used by callbacks, and private TLS accesses and initial bytes in both
directions. For a replaced DSO each relative initialization or
finalization slot has a corresponding target in the other image.
The loader writes the two addresses at their own biases. The proof
covers any legal subsequent lazy calls.

[The driver record](../verification/LinkHistoryClientsDriver.lean)
checks the command, startup file positions, system library snapshots,
versioned TLS resolver, order of the application objects and providers,
and the events for the selected route. The glibc startup code comes
from the host toolchain and is checked through the startup and unwind
comparison. [The publication theorem](../verification/LinkHistoryClientsPublication.lean)
applies to any later sequence of proposals at other paths. A native
refusal needs an independent reference failure and the preceding bytes.
A proposal that works alone but fails with installed users has
[a specific broken consumer](../verification/LinkHistoryClientsFailure.lean)
that still works in the preserved directories. No step replaces a
mapping in a running process or proves arbitrary callback machine code.

### Lookups from future consumers

The ELF policy also [checks each library pair](../verification/LinkHistoryLookupSignature.lean)
before publication, including exports that nobody has used yet. After
any sequence of edits, the `consumers` and `modules` theorems in
[the publication proof](../verification/LinkHistoryClientsPublication.lean)
let a new consumer put the current libraries in any order, at independent
load addresses and TLS offsets. The images come from parsing each
directory's own files. Both placements are unique for a given order
and assignment of addresses. The consumer need not have been linked
when those libraries were accepted.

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
own checks for instructions, relocations, startup and callbacks. They
do not predict the behavior of arbitrary future machine code.

### State at the raw entry point

For freestanding PIEs, [the startup policy](../verification/LinkHistoryStartup.lean)
takes the original objects and command, then selects direct and runtime
libraries again in each directory. Restricting those reads to the
recipe's dependency keys gives exactly the unrestricted job. Each pair
must agree on the dependency graph, bindings, constructor events, all
observed calls, returns, reads, writes and exit status. The comparison
infers the status anew. An edit can legitimately change it.

[The history theorem](../verification/LinkHistoryStartupProofs.lean)
keeps the two executable files installed across arbitrary edits to
other paths, including refused replacements. It relates two points in
each accepted execution. At the ELF entry, the last startup write to
each named byte is visible through every alias at that layout's actual
writable address. At exit the same result holds for all writes. This
includes programs that overwrite a constructor's result in the entry
code. The trace and status are unique for any terminating execution
of the checked machine, independent of the instruction budget and
prior binding histories. The checker uses the bounded x86-64 chain
interpreter and requires an imported call. Startup here covers PIE
preinitializers and dependency initialization before raw entry. The
glibc histories below cover application initialization and finalization.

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
also change the template, descriptor operand, glibc inputs, transitive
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
and TLSDESC inputs. Bald relaxes all three to TPOFF64. Lean retains
the GD relocation pair and TLSDESC for those two inputs. With the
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
exiting. The [driver proof](../verification/LinkHistoryStartupDriver.lean)
relates the installed file to the parsed command, snapshots and
producer, including the preceding files for both fast writers.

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

[The dynamic guard](../verification/LinkGuardDynamic.lean) answers a
different question from the independent two-tree comparison. A single
project may contain a mix of Bald and Lean publications. At each command
both the proposed update and a fresh Lean link see exactly the libraries
installed in that project. A successful fast proposal must reconstruct
the file from its predecessor and pass the selected observation,
including the current dependencies. Even a null hit repeats this check.
A failed proposal triggers sparse repair from the same predecessor.
An actual link error preserves every file.

[The step theorem](../verification/LinkGuardDynamicAgreement.lean)
requires no accepted trace or trusted route. For arbitrary starting files,
ordinary DSO and PIE requests, TLS providers and consumers, and arbitrary
plans it gives one of three results.

* A native publication carries the binding and role evidence above, or
  the TLS comparison for the current modules.
* A sparse recovery supplies the exact bytes of a fresh link, a
  successful loader audit and a proof that the recorded sparse writes
  applied to the previous file produced those bytes.
* A refusal has the same diagnostic as a fresh link.

[At every edit](../verification/LinkGuardDynamicHistory.lean) the
previous file for each path is its latest successful publication.
A recovered library therefore affects all later links that use it,
including commands separated by failed edits and writes to other paths.
The theorem compares each edit with a fresh link on those same inputs.
It does not claim that every alternative provider layout is equivalent
for every future program. The chosen observation still sets the scope
of a native success.

[The recovery test](../verification/link_guard_dynamic.py) gives
[the replay](../verification/LinkGuardDynamicReplay.lean) no saved
provider DSOs or post-link files on fast paths. It checks 178 ordinary,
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

[The driver](../verification/link_dynamic_project.py) builds a private
[observer](link-observer-build.md) from the same Cargo artifacts as
the production ELF binary. It maintains five output trees. The cold
Bald link, the ordinary incremental link, the observed incremental link,
the fresh Lean link and the sparse Lean writer each use their own
providers. At every command, both incremental Bald builds must take the
same route and publish identical bytes. The two Lean writers must also
agree byte for byte. This does not require matching the two linkers'
file layouts.

On x86-64 Linux with glibc, run this in the same environment as above.
Use an executable temporary directory on a filesystem supporting the
linker's file leases.

```sh
cargo build --locked -p bald-elf --no-default-features
(cd verification && python3 ../scripts/compile-lean.py --deps \
    LinkGuardDynamicProofs --exe LinkReferenceDynamicMain --exe LinkHistoryDynamicReplay \
    --exe LinkHistoryTlsReplay --exe LinkGuardDynamicReplay --exe LinkHistoryClientsReplay)
python3 verification/link_dynamic_project.py "$LEAN_PATH/LinkReferenceDynamicMain" \
    --linker target/debug/bald-elf --replay "$LEAN_PATH/LinkHistoryDynamicReplay" \
    --tls-replay "$LEAN_PATH/LinkHistoryTlsReplay" \
    --guard-replay "$LEAN_PATH/LinkGuardDynamicReplay" \
    --client-replay "$LEAN_PATH/LinkHistoryClientsReplay"
```

This is also part of `scripts/check-relr-proof.sh --images` and
`--dynamic`. The histories change an unused export, swap weak and strong
providers, redirect PLT and GOT operands, change symbol versions, change
direct and transitive dependencies and switch hash and binding options.
One edit changes the status from 26 to 32 through four wrappers without
changing either executable. Another switches a weak definition between
interposed and direct local binding. The local-call control changes both
the definition and its recorded input snapshots together, so the changed
instruction is only visible when following the actual call.
Pointer edits use both RELA and RELR. Each successful executable runs
with default binding, `LD_BIND_NOW=1` and `LD_BIND_NOT=1`. Controls change
the recorded flags, providers, raw inputs, patch windows, store program,
rollback, publication and expected status. Each control must fail at the
intended check.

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
