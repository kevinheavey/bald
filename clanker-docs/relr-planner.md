# Object replacement in the mixed relocation proof

Bald retires the old loaded ranges of a changed object. If two pointers
share one such object and one changes, the patch can emit both. In the
[eight-version run](../verification/RelrRevisionExamples.lean), the
nine requests (including two retries) produced these counts.

| Source strategy | Incoming records in order | Total |
| --- | --- | ---: |
| Full relocation replacement | 9 9 9 9 9 9 9 9 9 | 81 |
| Replace changed objects | 2 6 6 8 8 0 2 6 8 | 46 |
| Minimal delta | 1 6 6 8 8 0 2 3 4 | 38 |

All three paths return the same decisions, skip the same malformed
request and give the same observations as separately audited fresh
links. On refused writes the test checks byte identity. It also tries
an unchanged flag for every object, duplicate contributions and a stale
first request. The stale request forces a full relocation replacement.
The counts measure records proposed in Lean, including failed attempts.
They say nothing about wall time or total bytes written by Rust.

## What is proved

* [Planner.retirement](../verification/RelrPlannerSpans.lean) proves
  exact byte membership for every finite list of old ranges and every
  u64 query. Its linear specification uses mathematical exclusive ends.
  The indexed implementation drops empty ranges and retained objects,
  saturates inclusive ends, sorts and merges connected components, then
  searches windows of decreasing length. The odd-length case shares one
  element between both windows. Overlap and arbitrary input order are
  allowed.
* [Planner.certify](../verification/RelrPlanner.lean) checks the
  decomposition into rebuilt and surviving contributions against the
  fresh request. It checks new records up to permutation, surviving
  packed sites with their current addends and surviving explicit rows
  with multiplicities. It uses a separate scan of the original ranges.
  No compiler-produced index or table output is used as the reference.
  For every certified decomposition the two tables use one retirement
  function and receive the complete rebuilt record stream.
  `admission` proves the exact predicted report, including unreadable
  input and either reservation failure. `signature` proves the predicted
  observations for all field sites. `stale` rules out certification
  when even one necessary incoming record is missing. `excess` accounts
  for all additional incoming records as already resident.
* [Planner.from_objects](../verification/RelrPlannerSources.lean)
  derives proposed retirements from prior accepted input bytes, new
  bytes and the arrays' independently parsed lengths. A failed proposal
  check uses a full relocation request. The [revision proof](relr-revisions.md)
  now permits an arbitrary object proposal at any step, interleaved with
  full and minimal edits. It proves the same source observations after
  every finite history, including histories with refused attempts.

## Production boundary

[Aeneas and Lean](../verification/aeneas/RelrPlannerRefines.lean)
prove how Rust constructs each nonempty span, merges a connected span
and searches the resulting array. The search agrees with the
[planner contract](../verification/RelrPlannerMir.lean) on every slice.
The [retirement theorem](../verification/RelrPlannerSpans.lean) allows
any permutation sorted by start address. In particular, equal starts
can appear in either order.

[Control-flow checks](../verification/aeneas/control/Planner.lean)
follow the production object selection, code filtering, sort key,
in-place compaction, relative record construction and handoff into
`rewrite`. They check branch outcomes and call arguments. The history
proof represents the in-place loop by a fold and relies on the Rust
sorting, vector, iterator and allocation contracts. A native replay
compares the compacted endpoints and membership at 28 addresses for
each of 4,096 range lists. It detects four changes including one that
separates adjacent spans without changing membership.

The translation trusts Charon, Aeneas and the compiler. Rust's section
selection, complete `apply` loop, input classification and cache lookup
are outside the translation. The range proof starts at `Old` and the
relative emission proof starts with resolved field values. The executable
source decomposition and fallback check run offline in Lean. There is no
extra production check. The fixed placement and object format assumptions
of [the source revision proof](relr-revisions.md#scope-and-cost) still apply.
A full relocation request here regenerates both relocation tables at the
existing layout. It does not invoke a fresh linker process.

Run `scripts/check-aeneas.sh /path/to/aeneas` for extraction and the
refinement proofs. Run `scripts/check-relr-proof.sh --images` for the
standalone proofs, native comparisons and file-backed examples.
