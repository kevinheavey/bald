# When an ELF relink falls back

The normal Rust return value of a fast ELF link is `Option<Result<()>>`.
`None` starts the full route. Both `Some(Ok(()))` and `Some(Err(_))` return
to the caller immediately. [The driver proof](../verification/LinkDispatch.lean)
checks this distinction across the single-stage and two-stage driver paths,
including a pool chosen after an earlier check declined.

## Production control flow

[DispatchCalls](../verification/aeneas/control/DispatchCalls.lean) reads the
control flow of `bald-fast-relink`, `bald-elf-relink` and `bald-elf-driver`
after translation by Aeneas. It finds each call [by its name](aeneas.md#calls-found-by-name),
shows what it is given, and lists all paths of each function. It also checks
the closures that publish, complete and hand over to a pool. No block or local numbers appear, so there is no digest.

Two correlations are explicit. The patch result's `is_err` and discriminant
refer to the same value, and both pool checks inspect the same
`FastRelinkCheck`. Other branch conditions may vary independently. The
[trace lists](../verification/LinkDispatchMir.lean) of the model can therefore
include infeasible paths. No reachability claim follows from membership alone.
`DispatchCalls` compares its paths with these lists in both directions. It
leaves out the errors that `?` returns.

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
| Null commit fails | Decline: the output is gone, or belongs to another user, who alone can date it. |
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

`DispatchCalls` checks the collection gate, one iteration over input files,
allocation, dispatch, the scope, the worker and the inner decode call
separately. These checks rely on the iterator and pool contracts.
They leave the order of worker execution relative to layout unconstrained
and do not prove decompression or memory safety.

## Scope and reproduction

The proof relies on the compiler, Charon, Aeneas, the events that the check
gives the calls, correlated choices and faithful execution of the Lean checks.
The driver model treats external service results as arbitrary, assumes the standard
library and thread pool call contracts, and excludes panic, unwind,
nontermination and process failures. A discard event establishes a call.
It supplies no guarantee that an OS operation succeeded or previous bytes
survived. In particular, map replay can fail after a successful patch.
The [image certificate](link-certificate.md) checks candidate images separately.

Run `scripts/check-aeneas.sh /path/to/aeneas --control` for the check. It also
breaks the programs in named places and requires a complaint for each.
