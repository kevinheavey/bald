# When an ELF relink falls back

The normal Rust return value of a fast ELF link is `Option<Result<()>>`.
`None` starts the full route. Both `Some(Ok(()))` and `Some(Err(_))` return
to the caller immediately. [The driver proof](../verification/LinkDispatch.lean)
checks this distinction across the single-stage and two-stage driver paths,
including a pool chosen after an earlier check declined.

## Production control flow

[The extractor](../verification/link_dispatch.py) reads Rust 1.100 dev MIR
for `bald-fast-relink`, `bald-elf-relink` and `bald-elf-driver`. It pins the
reviewed basic blocks, including operands, closure call sites, unwind edges
and cleanup blocks. It also checks the promoted `NotFound` constant and the
closures used for publication, completion and pool handoffs. Changes to a
template require review. Closure source positions and whitespace are
normalized before comparison.

The extractor walks ordinary control-flow edges from each entry, records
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
Two raw MIR controls swap the fast result edges and introduce an unknown
terminator. The first must still parse but disagree with the table. The
second must fail parsing.

The proof relies on the compiler, text interpretation, template review,
event labels, correlated choices and faithful execution of the Lean checks.
Python still guards instruction templates and generates the proposed tables.
The Lean check independently verifies their path enumeration.
The driver model treats external service results as arbitrary, assumes the standard
library and thread pool call contracts, and excludes panic, unwind,
nontermination and process failures. A discard event establishes a call.
It supplies no guarantee that an OS operation succeeded or previous bytes
survived. In particular, map replay can fail after a successful patch.
The [image certificate](link-certificate.md) checks candidate images separately.

The main proof script runs the extraction and Lean checks. To isolate
this part from the repository root, use the pinned Rust compiler and
Lean 4.12.

```sh
set -e
out=$(mktemp -d)
trap 'rm -r -- "$out"' EXIT
for crate in fast-relink elf-relink elf-driver; do
    cargo rustc --locked --lib -p "bald-$crate" -- --emit="mir=$out/$crate.mir"
done
python3 verification/link_dispatch.py "$out"
export LEAN_PATH="$out"
lean -DwarningAsError=true -o "$out/LinkDispatchMir.olean" verification/LinkDispatchMir.lean
lean -DwarningAsError=true verification/LinkDispatch.lean
for mod in LinkDispatchGraph LinkDispatchSites; do
    lean -DwarningAsError=true -o "$out/$mod.olean" "verification/$mod.lean"
done
lean -DwarningAsError=true --run verification/LinkDispatchGraphReplay.lean "$out"
```

Seven changed branch graphs must alter the projected paths even when the
template guard is bypassed for the test. Three additional operand changes
must fail template review. These controls alter MIR text only.
