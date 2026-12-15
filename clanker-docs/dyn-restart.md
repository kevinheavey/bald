# Speculative archive selection and retry

[The owner](../crates/bald-resolve-extract/src/engine.rs) may discard
an attempt even when the worklist ran to completion. In GNU mode a
contest or unsorted extraction order can trigger a retry. The LLD
watch checks provider conflicts and backwards loads. The retry runs
with fresh eager inputs in GNU scan order or LLD depth-first order.

## Control and state

[DynRestartSource](../verification/DynRestartSource.lean) contains
the projected Rust predicates. [DynRestart](../verification/DynRestart.lean)
proves the initial policy decisions, including direct GNU scan and
ordered LLD selection. For an arbitrary stream of watched events,
`firstPick` preserves the first tracked provider and `detected`
characterizes the conflict bit by the existence of a signaling event
in its actual prefix state. The predicates distinguish late and reverse
loads, COMMON upgrades, shadowed names, multiple providers, previous
definitions and definitions from different members.

`owner` proves that early termination ends the current pass and selects
the matching retry, even when more work was released. `keep`
characterizes the attempts that survive. `noSecond` proves the ordered
retry cannot request another conflict restart with the fresh LLD
conflict bit clear. This concerns the conflict branches. Other causes
for a later pass include as-needed decisions and group visibility.

[DynRestartReset](../verification/DynRestartReset.lean) models both
regular and shared cells of every name. After a join, any permutation
of the reset writes clears the full table. `restored` and `isolated`
prove that truncating to the recorded report prefix, clearing picks and
restoring eager inputs erase dependence on the discarded attempt for
any deterministic ordered continuation. `scan` instantiates the GNU
continuation and proves the trace and terminal extraction condition.
`limit` bounds successful group visibility updates by the number of
slots when each update fills one previously unset pass. This bound
applies to the sequence of individual updates, including batches that
fill several slots before a single replay.

## Ordered LLD selection

[DynRestartOrder](../verification/DynRestartOrder.lean) connects a
watched retry to [Link.schedule](../verification/DynLinkInput.lean).
`ordered` and `depth` prove that each lazy load has a forced or strong
reference from the population already loaded and no earlier definition
of that name. A previously pending reference is removed when any
loaded file provides its name, including a file extracted recursively.
The replay tests exposed a stale pending reference in the previous
Lean traversal that could pull an extra member after a weak definition.
Both file acceptance branches now clear satisfied references.

`drain` and `finished` establish that the declared fuel suffices.
Each event costs one unit. Unread and deferred files retain a symbol
budget to pay for newly queued strong references. The proof preserves
the multiset of files across unread, deferred and accepted populations.
At completion every unselected file is lazy and none can satisfy a
remaining unresolved forced or strong demand.

## Production comparisons

Compile DynRestartSource, DynRestart, DynRestartReset and
DynRestartOrder after DynArchiveQueue, DynThinExtract and DynLinkInput.
Run these from the checkout with the compiled modules on LEAN_PATH.

```sh
python3 verification/dyn_restart.py --check
python3 verification/dyn_restart.py --linker target/debug/bald-elf
```

[The driver](../verification/dyn_restart.py) checks predicates and
ordered effects in five Rust files and rejects 18 edits. It inserts
the two owner retry expressions into a [Rust probe](../verification/dyn_restart_probe.rs)
using the real lazy table, chosen state, worklist policy, pick and
definition hooks, and reset. [The replay](../verification/DynRestartReplay.lean)
compares 4,096 cases, including 2,054 retry decisions. The probe checks
both cells and retention of the original report prefix after each reset.

The link tests permute four members through two cyclic dependency
graphs. A weak provider can satisfy a pending demand before a later
strong provider appears. The tests use a forced symbol and an eager
object as independent roots, GNU and LLD modes, with and without
extraction reports. They compare output marker multiplicities on 384
links and validate report referrer, extracted member and triggering
symbol without assuming report row order. In 80 of the 192 policy
cases the two Lean predictions differ. Missing or duplicated markers
fail 768 controls.

## Scope

The projected predicates take host policy, table layout, query flags,
selected order and the GNU contest indication as inputs. The event
proof starts with observed picks, name flags and definitions. The reset
proof assumes a joined attempt, coverage of the reset writes and an
unchanged prefix of earlier reports. It models report preservation at
retry entry. Native tests check reports after extraction. The scan and
depth-first models use archive symbol records and their respective
root and provider policies. The proof does not derive arbitrary Rust
thread executions, memory ordering, the caller's event stream, all
conditional DSO and LTO inputs or the full linker's behavior from
source. Ordered effect checks are textual, and the native links test
outputs without counting internal retries.
