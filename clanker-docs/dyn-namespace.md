# Changing dynamic lookup scopes

A lazy call in a plugin can bind to a library that was absent when
the plugin loaded. A later promotion to `RTLD_GLOBAL` can change the
winner for a second call site while the first keeps its earlier
address. Closing the provider's last handle does not necessarily
unmap it. A live consumer can still hold its address.

## From ELF files to an operation history

The [catalog](../verification/DynNamespaceGroup.lean) reads ordinary
x86-64 ET_DYN files using the [lazy object reader](dyn-lazy.md). It
associates one snapshot per SONAME with a separate bias in each namespace. Only
loaded files participate in lookup. The reader checks the dynamic
directory, symbol and version rows, hash tables and relocation sites.
Each local group has its own breadth-first order from DT_NEEDED.

The [namespace](../verification/DynNamespace.lean) starts empty. An
optional startup command installs a permanent global group.
Only the startup root may introduce a new mapping with DF_1_PIE.
An explicit load that would map an executable, including through a
dependency, fails before any handle or binding changes. Every
successful load adds a direct handle. DF_1_NOOPEN also prevents the first
mapping by dlopen, including through an indirect dependency. Startup can
map such objects and a later handle can reuse them. A group brought in with
`RTLD_LOCAL` is visible to its members. The search order is the
global list followed by the requester's local groups, skipping repeated
objects. Symbolic lookup, visibility, version matching and dynamic weak
selection use the [ordinary resolution rules](dyn-group.md).

* `RTLD_GLOBAL` appends the previously nonglobal members in discovery
  order. `RTLD_NOLOAD` requires the root to be resident and can promote
  a group without mapping it again. Existing mappings keep their
  generation, initial relocations and already bound slots. A later
  `RTLD_NOW` open of a resident image also preserves these values.
* A new object gets the global scope followed by its loading group.
  Version admission and initial relocation happen before publication.
  Failure leaves the previous state intact. A later successful load
  uses the next serial number as the generation for each new mapping.
* A shared dependency can acquire further local groups. Closing a handle
  removes just one direct reference. The [close walk](../verification/DynNamespaceClose.lean)
  starts with all remaining handles and permanent roots, including
  `RTLD_NODELETE` acquisitions and objects marked DF_1_NODELETE.
  The file flag applies even when the only handle belongs to the
  importer. `Released.permanent` retains the generation, image and call
  history across a close. The walk follows DT_NEEDED and successful
  relocation dependencies. Only reachable objects survive. Cycles
  without a root disappear. A promotion lasts until the mapping goes
  away. If a surviving dependency has no search list of its own, its
  [replacement list](../verification/DynNamespaceFrame.lean) takes the
  place of the first departing list. It holds the object and its direct
  DT_NEEDED entries, in file order. More distant dependencies remain
  resident. A handle opened before the close keeps its full list.
  Reopening or promoting a mapping after the close uses the surviving
  list, including a replacement if one was installed.
* A call names a mapping generation and an actual JUMP_SLOT offset.
  The [slot proof](dyn-lazy.md#changing-lookup-scopes) accounts for the
  target, pending bit, physical address and dependency on the selected
  provider. A failed strong lookup returns no target and leaves the
  modeled state available for inspection. In a native run that failure
  can terminate the process. `LD_BIND_NOT` suppresses the lazy write
  while keeping the lookup dependency.

## Explicit symbol lookup

A [query](../verification/DynNamespaceLookup.lean) takes a mode, a
mapping name, its generation, and a symbol spelling. `dlvsym` also
takes a version. For example, after a first load of `plugin.so`,
these operations use the direct handle and then the caller's scopes.

```json
[
  ["dlsym", "handle", "plugin.so", "1", "answer"],
  ["dlvsym", "RTLD_DEFAULT", "plugin.so", "1", "answer", "V1"],
  ["dlsym", "RTLD_NEXT", "plugin.so", "1", "answer"]
]
```

* `handle` requires an open direct handle and searches that object's
  list, normally the full breadth-first dependency group.
* `RTLD_DEFAULT` searches the calling mapping's global and local
  lists. A caller with DT_SYMBOLIC or DF_SYMBOLIC searches itself first.
  With `-Bsymbolic-functions` alone, the ordinary list still applies.
  A selection outside the usual dependencies adds a lifetime edge,
  shown in the frame's `lookups` field.
* `RTLD_NEXT` starts just after the caller in the scope of its highest
  surviving [loader ancestor](../verification/DynNamespaceParent.lean).
  The first requester in the original group's breadth-first order
  establishes each parent. The frame's `origin` records that group's
  name. Reopening the caller or joining a later group leaves the chain
  intact. Closing an ancestor breaks the chain at that edge, even if a
  new mapping later reuses its name. A dependency can act as caller
  without its own handle.

The result reports `found` or `missing`, the search order, owner, version
and address. Missing names leave the state unchanged. An invalid handle
or stale generation fails the replay. The [selection proofs](../verification/DynNamespaceLookupProofs.lean)
recover the actual hash-table index and distinguish the public version
requested by `dlsym` from the index-2 compatibility rule used by
unversioned relocations. `dlvsym` can specify a non-default version.
A file without version metadata can interpose on a versioned lookup.

The [lifetime proofs](../verification/DynNamespaceLookupLifetime.lean)
cover the caller's search order, unique registration and a provider's
survival while the caller retains its generation. The
[glibc replay](../verification/dyn_namespace_lookup.py) calls through a
wrapper inside each caller, checks the returned addresses, then inspects
the mapped files and relocation words after closes and repeated calls.

## GNU unique data

Each namespace has its own [table](../verification/DynNamespaceUnique.lean).
First, search the ordinary scope with the request's version and visibility.
When the winner is STB_GNU_UNIQUE, the first such selection of that name
fixes the data address and makes its owner permanent. An unused definition
alone does neither. A subsequent local group selecting a unique definition
gets the registered address and pins the original provider. Other symbols
in that provider remain subject to ordinary scope lookup. The replay checks
this redirection against the actual winner of every initial relocation.

The `unique` field of a replay snapshot records names, owners and addresses.
`Valid.canonical` ties each entry to a definition in a live frame and a
permanent root. `Added.unique` gives the lookup result after each successful
load. A failed open leaves the previous table intact. The
[glibc comparison](../verification/dyn_namespace_unique.py) observes both
the mapped files and the actual relocation words after every operation.

## Multiple loader namespaces

The [world replay](../verification/DynNamespaceWorld.lean) accepts
`new` to load a file with `dlmopen(LM_ID_NEWLM, ...)`. Use `in`
followed by a decimal namespace number to direct an operation to an
existing namespace. Unqualified operations use namespace 0.
For example, these commands load two independent copies of a plugin.

```json
[
  ["load", "plugin.so"],
  ["new", "plugin.so", "now"],
  ["dlsym", "handle", "plugin.so", "1", "answer"],
  ["in", "1", "dlsym", "handle", "plugin.so", "1", "answer"],
  ["in", "1", "close", "plugin.so", "1"],
  ["close", "plugin.so", "1"]
]
```

Each space has its own search lists, handles, generation counter,
permanent roots, GNU unique table and relocation words. The model
uses glibc's 16 namespace slots, including the base. A new mapping uses
the first empty non-base slot. Only namespace 0 accepts startup or
`global`. A failed admission changes no namespace. Closing the last
handle only frees a slot if no images survive. The counter continues
on reuse. An old generation cannot name the new mapping.

In a nonempty secondary namespace, a new mapping searches the first
resident object's dependency group before its own. This applies to
initial relocations, lazy calls and `RTLD_DEFAULT`. Direct handles and
`RTLD_NEXT` retain their usual search orders. A newly loaded caller can
therefore bind to an earlier local provider even though no mapping has
been promoted. The [opening proofs](../verification/DynNamespaceWorldProofs.lean)
identify the inherited group. When its root leaves, the
[close proof](../verification/DynNamespaceClose.lean) removes that list
from each surviving caller. Only new arrivals inherit the replacement
group. Already bound slots keep their provider alive.

Each event identifies its target namespace. Multi-namespace histories
also report the complete list of nonempty `spaces`. In namespace n with
m inventory entries, file i has bias (n × (m + 1) + i) × 2³², counting
i from one. The [placement proofs](../verification/DynNamespaceWorldProofs.lean)
separate all mapped bytes. The [history proofs](../verification/DynNamespaceWorldHistory.lean)
show that an interval without a successful operation in a namespace
preserves its entire state. The
[native observer](../verification/dyn_namespace_world_native.py) uses
`dlinfo` to read the glibc namespace ID and link map. After the last
handle closes, it checks the previous load addresses against the file
devices and inodes in `/proc/self/maps`. This distinguishes pinned copies
of the same library without opening another handle. The
[comparison](../verification/dyn_namespace_world.py) checks shared
library identities, actual symbol addresses, call targets and relocation
words in simultaneous groups. It exercises namespace reuse, capacity,
independent unique definitions and calls after the last handle closes.

## Replay guarantees

[History.atIndex](../verification/DynNamespaceHistory.lean) gives the
transition and validated state at every operation. `Valid.resident`
equates membership with reachability. `Transition.call` specifies
which scope determines the actual returned address. `History.cached`
compares any two ordered prefixes of a successful replay. When the
caller has the same identity and generation at both ends, each cached
slot holds the same word. Its external provider is resident at both
ends with the same generation. Reopening an unloaded SONAME creates
a fresh generation, even if the address happens to be identical.

## Replay

Compile the [replay](../verification/DynNamespaceReplay.lean) with
the reference linker from the repository root.

```sh
export LEAN_PATH=$(mktemp -d)
(cd verification && python3 ../scripts/compile-lean.py --deps \
    --exe DynNamespaceReplay --exe LinkReferenceDynamicMain DynNamespaceLookupLifetime DynNamespaceWorldHistory)
export BALD_LEAN_BIN="$LEAN_PATH"
python3 verification/dyn_namespace.py "$LEAN_PATH/LinkReferenceDynamicMain" --bald target/debug/bald-elf
python3 verification/dyn_namespace_lookup.py "$LEAN_PATH/LinkReferenceDynamicMain" --bald target/debug/bald-elf
python3 verification/dyn_namespace_world.py "$LEAN_PATH/LinkReferenceDynamicMain" --bald target/debug/bald-elf
"$LEAN_PATH/DynNamespaceReplay" path/to/namespace.json
```

The last command consumes an existing inventory. A plugin can be
loaded locally, then a second library can be promoted before the first
use of a slot. Use the actual decimal JUMP_SLOT address from
`readelf -Wr` in place of 12288.

```json
{
  "images": ["client.so", "provider.so"],
  "policy": [],
  "operations": [
    ["load", "client.so"],
    ["load", "provider.so"],
    ["load", "provider.so", "no-load", "global"],
    ["call", "client.so", "1", "12288"],
    ["close", "provider.so", "2"],
    ["close", "provider.so", "2"],
    ["close", "client.so", "1"]
  ]
}
```

Paths are relative to the manifest. Operations use the SONAME or
the filename when the reader needs a fallback. The policy accepts
`bind-now`, `bind-not`, `dynamic-weak` and `strict`. A load accepts
`now`, `no-load`, `no-delete` and `global`. Startup takes a name and
optional `now`. Close and call take the generation of the target,
which is the serial number of its first successful mapping. Only
successful startup and load operations advance the serial number,
including repeated opens. The JSON output lists each operation's
result, handles, global and local groups, generations, pins and
relocated words. In the base namespace file i, counted from one, has bias i × 2³².

The [matrix](../verification/dyn_namespace.py) runs 20 histories per
linker. It checks Lean, Bald, GNU ld and LLD images. In a fresh glibc
process the [observer](../verification/dyn_namespace_native.py) uses
`dl_iterate_phdr` to enumerate residents without acquiring extra handles.
It reads every relocation word after each operation and calls wrappers
whose providers return distinct integers. The test compares 171 operation
prefixes and 324 words per linker. Additional controls cover missing
libraries and versions, lazy lookup failure, stale generations, duplicate
identities, invalid flags and a close without a direct handle.

This models serialized admission, lookup, use and retirement.
Startup in this matrix is a retained global group. The test uses a
global handle held for the process lifetime. It assumes stable files,
ordinary ELF64 relocation types supported by the reader and no
intervening application writes to those slots. File search, constructor
reentrancy, IFUNC, TLS and concurrent calls have separate checks. The
replay does not execute glibc or prove its implementation.
