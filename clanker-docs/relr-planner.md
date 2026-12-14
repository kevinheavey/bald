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

[The MIR checker](../verification/relr_planner_mir.py) recognizes selected
rustc 1.100 dev MIR graphs for `Old::replaced`, `replaced::<false>`, the
span index and its search, the relative arm of `apply::dynamic` and the
handoff at the beginning of `rela_dyn`. It fingerprints reviewed block
templates and translates selected operands and comparisons into
[Lean](../verification/RelrPlannerMir.lean). Unknown graphs require review.
The checker also rejects six mutations covering range adjacency, the
midpoint, comparison strictness, code filtering, relative symbol and the
caller's const parameter.

This is a trusted translation. Templates abstract in-place compaction
as a list fold and rely on ordinary Rust sorting, vector, iterator and
allocation contracts. The checker does not establish correctness of
compiler lowering or validate every machine instruction. Rust's section
selection, complete `apply` loop, input classification and cache lookup
are outside the translation. The range proof starts at `Old` and the
relative emission proof starts with resolved field values. The executable
source decomposition and fallback check run offline in Lean. There is no
extra production check. The fixed placement and object format assumptions
of [the source revision proof](relr-revisions.md#scope-and-cost) still apply.
A full relocation request here regenerates both relocation tables at the
existing layout. It does not invoke a fresh linker process.

Run `scripts/check-relr-proof.sh --images` to check the graph templates,
kernel proofs and file-backed examples together.
