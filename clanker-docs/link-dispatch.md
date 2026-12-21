# When an ELF relink falls back

The normal Rust return value of a fast ELF link is `Option<Result<()>>`.
`None` starts the full route. Both `Some(Ok(()))` and `Some(Err(_))` return
to the caller immediately. [The driver proof](../verification/LinkDispatch.lean)
checks this distinction across the single-stage and two-stage driver paths,
including a pool chosen after an earlier check declined.

## Production control flow

[The Lean replay](../verification/aeneas/control/Dispatch.lean)
reads Aeneas programs for `bald-fast-relink`, `bald-elf-relink` and
`bald-elf-driver`. It checks the promoted `NotFound` constant and
the closures used for publication, completion and pool handoffs.
[Digests](../verification/aeneas/control/control.sha256) cover each
complete emitted program, including operand labels on normal paths.

[The fork's control-flow library](aeneas.md) walks ordinary control-flow edges from each entry, records
calls, relevant switch arms and assignments to the return value, and
keeps the event lists that reach `return`. It merges visits only at the
same block with the same event list. For example, additional iterations
of the warning replay loop cannot add a publication. Two correlations
are explicit. The patch result's `is_err` and discriminant refer to the
same value, and both pool checks inspect the same `FastRelinkCheck`.
Other unrecorded branch conditions may vary independently. The resulting
[trace lists](../verification/LinkDispatchMir.lean) can therefore include
infeasible paths. No reachability claim follows from membership alone.

Lean checks all projected outcomes. `covered` ensures the service cases
cover every completion trace. `mode_exact`, `map_exact` and `complete_exact`
give the entire projected event sequence for each combination. `fast_result`
composes them, using the usual short-circuit behavior of `Result::and_then`.
The conclusions include the following cases.

| Observation | Required path |
| --- | --- |
| Lazy patch fails | Request discard, recover the cache, decline. |
| Replacement fails | Continue with the shared verdict. A successful replacement returns immediately. |
| Full verdict | Decline, then recover the cache in ELF completion. |
| Null commit fails | Decline on a missing output. Propagate other errors. |
| Patch or its publication fails | Request discard, decline and recover. |
| Patch and publication succeed | Commit the patch before completing the fast link. |
| Required map missing or replay fails after shared success | Propagate an error. |

`driver_routes` inlines the pool strategies and bounds every normal path.
Pool setup can fail before the probe. Otherwise the driver checks once.
After a decline it either reports an error or reaches the full finisher
through expansion, script processing, implied inputs and successful
preparation. `dispatch` connects the service results to these paths by
matching the callee's option discriminant to the branch observed in the
caller.

`Overlap.run_once` checks the handoff after input expansion. With no
deferred debug sections the driver calls the prepare/finish closure
directly. When there is work, the scope spawns the decode worker before
calling that closure. Both paths run it once. The driver validates the
deferred streams only on a scope error. A validation error replaces
the scope error. Otherwise the scope result is returned unchanged.

Both MIR readers check the collection gate, one iteration over input
files, allocation, dispatch, the scope, the worker and the inner decode
call separately. These checks rely on the iterator and pool contracts.
They leave the order of worker execution relative to layout unconstrained
and do not prove decompression or memory safety.

## Scope and reproduction

[Lean replay](../verification/LinkDispatchGraphReplay.lean) reads the
normal blocks, switch arms, call returns and jumps directly from rustc
text. It applies [reviewed event labels](../verification/LinkDispatchSites.lean)
and fixes correlated switch choices for the same patch result or pool mode.
The [exact_table theorem](../verification/LinkDispatchGraph.lean) proves
that acceptance implies both inclusions between a table and all finite
return traces of the parsed graphs. Search only adds reachable states.
The checker requires the entry and closure under every successor, so
running out of search fuel cannot hide a longer returning path. Removing
one trace and inserting a spurious one are tested separately on every table.
Two raw MIR controls reverse the fast-result and debug-error decisions.
Both must still parse and disagree with their tables. A third introduces
an unknown terminator and must fail parsing.

The proof relies on the compiler, text interpretation, template review,
event labels, correlated choices and faithful execution of the Lean checks.
The Aeneas check reads Charon's typed, unstructured control flow.
The standalone Lean reader independently reconstructs edges from rustc text.
The driver model treats external service results as arbitrary, assumes the standard
library and thread pool call contracts, and excludes panic, unwind,
nontermination and process failures. A discard event establishes a call.
It supplies no guarantee that an OS operation succeeded or previous bytes
survived. In particular, map replay can fail after a successful patch.
The [image certificate](link-certificate.md) checks candidate images separately.

Run `scripts/check-aeneas.sh /path/to/aeneas` for the translation and
`scripts/check-relr-proof.sh` for the independent rustc graph replay.
The Aeneas replay also exchanges the successors of each of those
two tests and requires the corresponding trace language to change.
