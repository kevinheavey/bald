# From ordered dependencies to a global scope

[DynDependencies.lean](../verification/DynDependencies.lean) gives each
located object one byte-string identity and an ordered list of identities
from its DT_NEEDED entries. `discover` puts the root first, then processes
requests in a FIFO queue. It appends each new identity once, skipping
names that have already been processed or queued.

Three results describe the output for arbitrary finite graphs.

* `discover_sound` proves that every reachable object occurs exactly once,
  all output names identify supplied nodes, and all outgoing dependencies
  of those nodes belong to the result. No unrelated library enters.
* `Discovery.depth` characterizes a prefix at every depth k. Its members
  are precisely the names reachable from the root in at most k hops.
  `Discovery.order` settles ties by concatenating the root request and
  the DT_NEEDED lists in output order. For each name, its predecessors in
  the scope are exactly the names requested before its first occurrence
  in this stream.
* `discover_iff` proves success exactly when all supplied identities are
  distinct and every reachable name is supplied. A missing dependency of
  an unreachable object is harmless. Duplicate file identities are always
  ambiguous, even when the files have identical dependency lists.

The queue proof relates the processed prefix and pending names to the
distinct requests so far. Each pop adds one distinct name to the processed
prefix. The number of supplied nodes therefore suffices as the recursion
bound on every complete graph, including cycles. Six kernel-checked
examples cover a diamond, parent order, repeated requests, a cycle, a
self-edge, missing names and identity collisions.

This step starts after locating objects. It assumes a single global scope
with one canonical name per object. [Path search](dyn-search.md) supplies
these identities using aliases and a per-namespace inventory. Preloads
are outside this model. The module uses Lean 4.12.0 and imports
`RelrDynamic`.
