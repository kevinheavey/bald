# Legacy coalescing and special GC roots

This extends [the section-GC proof](dyn-gc.md) from grouped COMDATs
to mixed old and new object files, script and dynamic roots, and GNU
metadata sweeps.

## Which definitions reach GC

[DynRoots](../verification/DynRoots.lean) reads section group members,
section names, flags, symbol names and the original st_info and st_other
bytes. A candidate's symbol multiset excludes STT_SECTION. The GNU
comparison uses the suffix following the first dot after
`.gnu.linkonce.`. Cross-format coalescing requires a single-member
group, matching key, equal section type, and the same nonempty multiset
with multiplicities. LLD recognizes the x86 and i686 get_pc_thunk.bx
spellings without cross-format comparisons.

* `cross_iff` characterizes cross-format matches. `loses` characterizes
  losses for arbitrary sequences by conflicts with the state constructed
  by the preceding input prefix or a loss present on entry.
* `laterDuplicate` proves that even a legacy copy rejected in favor of a
  modern group blocks any later legacy copy with the same full name.
* `masked` and `orphanLoss` show that group losses survive and the
  corresponding file-local GNU read-only tables of rejected code are
  discarded. The usual link-order pass propagates these losses.

## Roots, edges and two distinct sweeps

[DynRootsGc](../verification/DynRootsGc.lean) rebuilds the effective
graph from surviving definitions. The script path uses the
[script lexer](../verification/DynScriptParse.lean) and its expression
evaluator with input symbol values and section provenance.
`provide` checks the existence of a strong undefined demand and absence
of an input definition. `aliasEdge` requires a typed input owner for
a GNU alias. LLD roots value references of active commands.
`scriptRoot` and `kept` prove reachability for resolved references
and unmasked matching KEEP sections. `export_iff` requires the winning
definition, default or protected visibility, and the applicable
version, DSO or list selection.

GNU rescans ordinary nonallocated metadata after normal reachability.
`projected` proves that repeatedly adding targets from live metadata
as roots gives exactly the reachability obtained by adding the
corresponding edges. This holds for any finite graph, including cycles.
Unkept metadata with relocations to dead allocated code can itself
be removed. The debug pass starts at kept debug sections, traverses
nonallocated targets and discards waiting debug sections outside
that closure. `debugLoss` characterizes that test by inductive
reachability.

`verified` checks the initial loss mask, pre-sweep mask including
metadata losses, both marking stages, successful atomic discoveries,
final link-order closure, and symbol membership in the actual output.
`noResurrection` rules out revival of any election loser. These theorems
are conditional on the certificate checks. Input readers and policy
functions compute the expected graph independently of the observation.

## Native comparison

Compile DynRoots after DynGcComdat and DynRootsGc after DynRoots and
DynScriptPlan. With the Lean module directory in LEAN_PATH run

```sh
python3 verification/dyn_roots.py --linker target/debug/bald-elf
```

[The harness](../verification/dyn_roots.py) links each case with the
ordinary linker and a private observer build. Both must produce the
same output bytes. The observer distinguishes the debug walk's scratch
sets from actual section marks by retaining the original uninstrumented
mark method for the two scratch sets. It logs the debug targets selected
for marking as late roots. [The replay](../verification/DynRootsReplay.lean)
reads the original command arguments, script and list files, input
objects, DSO, observed events and resulting ELF.

The 90 links cover GNU and LLD frontends, reordered legacy copies,
mixed formats and mismatched symbol descriptors, active and inactive
PROVIDE, KEEP, script data, aliases, forced roots, init and fini roots,
dynamic lists with and without DSOs, shared version localization,
multi-hop metadata and cross-file debug references. The run checked
22 initial losses, 323 root sections, 915 symbol memberships and 34
owner payloads with relocated pointers. It rejected 461 edits to roots,
edges, discard decisions and pointer bytes.

## Scope

The physical comparison uses selected x86-64 little-endian ELF64 objects
in load order, conventional section indices, ASCII names and ordinary
section definitions. It assumes collision-free production hash keys on
the compared signatures. Archive ranking, malformed group diagnostics,
extended indices and all global resolution variants are outside this
comparison. The direction and provenance of a GNU alias are checked for
direct input expressions. The script reader accepts assignments,
PROVIDE, exact and trailing-star section selectors, KEEP, data commands
and FILL within simple SECTIONS bodies. It does not implement recursive
alias chains, wildcard filename rules, general conditional PROVIDE
activation or expression roots from every script command.

Dynamic inputs here are unversioned DSOs. Version selection covers a
single global list with a catch-all local rule. Export patterns are
exact or trailing-star. The GNU metadata model uses named nonallocated
PROGBITS and NOBITS, ordinary RELA targets and debug-name rules. The
dedicated script-frame policy, DWARF64 and other target-specific special
sections need separate derivations. The production evidence concerns
observed executions. The Rust compiler, observation points, ELF
toolchain and scheduler completion remain trusted.
