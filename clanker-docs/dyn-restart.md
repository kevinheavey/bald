# Speculative archive selection and retry

[The owner](../crates/bald-resolve-extract/src/engine.rs) may discard
an attempt even when the worklist ran to completion. In GNU mode a
contest or unsorted extraction order can trigger a retry. The LLD
watch checks provider conflicts and backwards loads. The retry runs
with fresh eager inputs in GNU scan order or LLD depth-first order.

## Control and state

[DynRestartSource](../verification/DynRestartSource.lean) contains
eleven Boolean contracts. [LldWatch](../verification/aeneas/LldWatch.lean)
proves that the Rust functions which decide, in `Known`, `stops_early`, `initial_choice` and `Chosen`,
give what these contracts say. It also proves that `note_lld_pick` and `note_lld_definitions` change
the state of a watched selection exactly as `apply` does in the model. [DynRestart](../verification/DynRestart.lean)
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

`again` in [the engine](../crates/bald-resolve-extract/src/engine.rs) starts every new attempt but one.
[RestartCalls](../verification/aeneas/control/RestartCalls.lean) finds the calls by name. It checks that `again`
forgets the last attempt, makes the final order and starts from eager inputs, and that each decision leads to it.
The attempt after a library hid more names binds the members anew in between, so its calls are checked one by one. The check also reads
the two stores that reset a name, and exchanges the outcomes of the decisions to see that it then fails. `forget_exact` proves which
reports stay.

For the native replay, compile DynRestartSource, DynRestart,
DynRestartReset and DynRestartOrder after DynArchiveQueue,
DynThinExtract and DynLinkInput. Run from the checkout with the
compiled modules on LEAN_PATH.

```sh
scripts/check-aeneas.sh /path/to/aeneas
python3 verification/dyn_restart_native.py --linker target/debug/bald-elf
```

[The driver](../verification/dyn_restart_native.py) includes the
two unmodified retry conditions in a [Rust probe](../verification/dyn_restart_probe.rs)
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
source. The Aeneas effect checks observe selected calls and operands
on normal paths. The native links test outputs without counting internal
retries.
