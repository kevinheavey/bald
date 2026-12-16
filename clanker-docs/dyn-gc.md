# Section garbage collection

A section can retain another section through a relocation, a COMDAT group,
a link-order dependency, an unwind record or a live start/stop reference.
An unrooted cycle of sections should disappear. A live cycle should
survive even when only one member is discovered by a late root.

## The general proof

[DynGc](../verification/DynGc.lean) defines inductive reachability over
an arbitrary finite multigraph. The roots and edges can repeat. The
proof has no bound on the number of sections or lengths of paths.

* `least` and `fixed` establish that a terminating worklist discovers
  every reachable vertex exactly once and no unreachable vertex. The
  worklist has fuel derived from the number of root and target
  occurrences. Each successful step strictly decreases the count of
  occurrences whose destination is still unseen.
* `bitProbe`, `atomic` and `wordIndex` give the test-and-set contract.
  An observed one must still be set. A stale zero leads to a fetch-or
  against the current word. The result describes both the fresh bit
  and every other bit in that word.
* `history` proves soundness for any successful-discovery order in
  which every discovery has a root or an earlier predecessor.
  `schedule` gives exact membership for a completed history closed
  under all roots and edges. `stages` proves that draining early roots
  then re-draining with additional roots and edges yields the same
  fixed point as draining them together.
* `certificate` checks a more general two-stage run. It recomputes
  the first closure and uses it to seed a second graph, which can
  contain rewritten edges. The sweep preserves prior discard bits
  and adds precisely the unmarked eligible sections. A separate
  reachability computation propagates discard from an owner to
  SHF_LINK_ORDER dependents, including chains and cycles.

## From objects through production and back to the linked file

[DynGcElf](../verification/DynGcElf.lean) uses the ELF reader in
[DynFlowInput](../verification/DynFlowInput.lean) independently of the
observed GC state. It reads the section flags, symbols, string tables,
group membership and RELA records. A file/section pair identifies each
node. The definition lookup prefers a strong definition in input order,
with first match as the weak fallback. Local relocation targets use
the referencing file's own section numbering.

`derive` constructs the graph using retained names, SHF_GNU_RETAIN,
intrinsic pins, visible exports, local and resolved global targets,
COMDAT rings, link-order edges, DWARF32 FDE dependencies (including
CIE references), and the selected start/stop marker rule. The sweep
candidates include nonallocated members of a group containing allocated
sections. Different observation order and duplicate edges are allowed.
`agrees` proves that the independently constructed graph and the
accepted staged graph give the same reachability. The check requires
all early edges to remain in the derived graph for this statement.

[The harness](../verification/dyn_gc.py) privately recompiles
`bald-gc-state`, `bald-gc-mark` and their callers with read-only
observations. It records the initial queue, final roots, successful
atomic transitions, compact transitions including the resolved target
table and group successor, armed dependents, live bits and the three
discard masks. [The observer](../verification/dyn_gc_observe.rs)
runs inside the real GC stages. The normal and instrumented binaries
must emit identical output files on every command.

[The Lean replay](../verification/DynGcReplay.lean) compares the
captured state to the input-derived sets. `verified` proves that an
accepted sequence has a valid discovery history and that all mark,
discard and checked symbol membership decisions agree with the
independent graph. `physicalOutput` associates the surviving symbols
with the actual symbol-table fields and string-table bytes. This tests
the presence of selected winning definitions by name in an unstripped
file. It does not establish their final virtual addresses.

## Coverage and boundaries

The native matrix includes 20 GNU-mode and LLD-mode links in total,
using two ET_REL inputs for each. It checks executables and shared
outputs, weak/strong competition, protected and hidden visibility,
entry and forced roots, constructor arrays, early and late marks,
conditional unwind edges, COMDAT groups, link-order metadata, marker
references, `--defsym` and worker fanout across the 64-element boundary.
The run checked 1,800 input sections, 1,364 graph edges, 634 successful
atomic transitions and 706 symbol decisions. It rejected 260 changes,
including modified input flags and relocation symbol indices, changed
mark orders and masks, and zeroed output symbol section indices.

For the direct alias `--defsym=alternate=gc_target`, GNU ld retains the
target when `-u alternate` requests the alias and sweeps it otherwise.
LLD retains the target in both cases. The matrix exercises all four.
The former name `dead` could be read as a radix-suffixed number, which
hid the forced-alias case until the GNU expression parser changed.

The general certificate accepts arbitrary graphs and prior discard
masks. The independent object comparison requires x86-64 ELF64
little-endian RELA inputs, matching stage edges and an empty prior
discard mask. The command harness supplies the policy for its supported
arguments. General linker-script evaluation, arbitrary version and
DSO policies, special debug metadata sweeps,
DWARF64, and other physical target encodings need separate derivations.
The observation points, Rust compiler, atomic operation semantics and
worker completion are trusted. The proof checks observed outcomes and
does not guarantee that the scheduler terminates for every future input.

Compile DynGc and DynGcElf after DynFlowInput. With LEAN_PATH set to
the module directory and the Cargo toolchain on PATH, run the following
from the repository root.

```sh
python3 verification/dyn_gc.py --linker target/debug/bald-elf
```

## Duplicate COMDAT groups and redirection before GC

[DynGcComdat](../verification/DynGcComdat.lean) handles the important
case of nonempty incoming discard masks caused by competing groups.
It reads SHT_GROUP headers, signature names, GRP_COMDAT bits and member
indices from the same input objects. `duplicate` proves that a section
loses exactly when it belongs to a claim with an earlier occurrence of
the same signature (including any keys already seen). The proof allows
arbitrarily many groups and occurrences. `sharded` proves that every
partition by signature, preserving relative order within each shard,
produces the same set of losing members. The initial pass propagates
losses to link-order dependents in section order. `masked` establishes
that no group loss disappears during this pass.

The model removes masked definitions before lookup and ignores intrinsic
pins in discarded sections. `redirects` shows that a successful global
edge resolves to the surviving definition of the requested spelling,
outside the incoming loss mask. `verified` compares the independently
derived graph, the mask entering GC and the mask immediately before
sweep. It also checks live and discarded sets, an admissible sequence
of atomic transitions and final symbol presence. This includes unique
symbols defined only inside losing groups. `noResurrection` proves that
every prior loss remains discarded.

[The separate comparison](../verification/dyn_gc_comdat.py) adds a
read-only probe at GC initialization. The normal and observed linkers
produced identical files in 16 combinations of library mode, link order,
two or three competing owners and GNU or LLD policy. The group marked
SHF_GNU_RETAIN can be the first or a later occurrence. The tests
include a second group with no direct user, link-order followers and
losing groups whose other sections refer to a winning symbol.
[The replay](../verification/DynGcComdatReplay.lean) validates 80 groups,
144 prior losses, 312 symbol memberships and 20 relocated static
pointers into the surviving definition. It rejects 100 changes to
ordering, masks, GRP_COMDAT bits and pointer bytes.

The ordered object sequence is the selected load order, with original
file indices preserved. The comparison exercises ordinary object inputs.
Bald's sharded table uses a hash confirmation and length. The proof uses
byte-string equality and assumes consistent routing and no collision of
that production key among distinct signatures. Legacy .gnu.linkonce
coalescing, archive-specific rank generation, diagnostics for bad group
indices and symbol-free or synthesized signature names are separate.
The pointer replay uses static output data locations, with shared links
checked through graph targets and symbol presence.

Compile DynGcComdat after DynGcElf, then run
`python3 verification/dyn_gc_comdat.py --linker target/debug/bald-elf`.
