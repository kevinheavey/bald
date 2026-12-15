# Cycles, nested callbacks and library lifetimes

[DynLifetime](../verification/DynLifetime.lean) extends the
[single-group lifecycle](dyn-lifecycle.md). The input is a catalog of
plans indexed by SONAME bytes. A plan describes the closure of one
possible root. Different roots may share any number of dependencies.
Each open contributes one handle, including repeated opens of the same
root. One release removes one such handle. Closing a root never opened
directly fails even if it is another root's dependency.

## From ELF data to plans

* `Lifetime.plan_exact` checks a group from the eager reader.
  [`Runtime.lifetime_exact`](../verification/DynLifetimeRuntime.lean)
  checks a mixed group at a given binding history. Each result contains
  precisely the reachable identities, without duplicates. Every direct
  dependency precedes the dependent unless there is a path back to it.
  `back_sound` gets that witness from a second dependency discovery
  rooted at the dependency. A missing provider cannot justify a cycle.
* `Runtime.hooks_exact` ties every array element to the eight-byte word
  at its biased address in `Group.mem`. It checks executable targets,
  allows preinit only for the startup root, places DT_INIT before the
  forward constructor array, and reverses the destructor array before
  DT_FINI. For startup use `Lifecycle.Schedule.start` with the returned
  items to run preinit first. The handle machine uses DSO plans.
* Initialization chooses the first eligible object in reverse breadth-first
  order. Close starts from reversed initialization order. If the explicit
  root leads a cycle, the scheduler moves the first other cyclic member
  in initialization order just behind it. `closeOrder_exact` proves the
  result is a permutation. The ELF dependency rules leave choices inside
  a cycle. The native comparisons check the chosen order on specific graphs.

## What the history theorems cover

A resume consumes a queued request, hook, batch boundary or return marker.
The machine records entry before calling a constructor. Nested operations
push work ahead of the suspended callback list. Nested closes during
destruction return immediately and defer their work to the current batch.
The machine remembers which finalizers have run until the batch ends.
For example, while X and Y form a cycle, the destructor of X can reopen
and close Y, which reinitializes X. In glibc the destructor of X still
runs only once in that batch. Both directions of this case are tested.

* `step_safe` and `history_safe` give per-transition handle changes and
  callback guards for arbitrary successful histories. A start needs a
  live reference and an inactive object. A stop needs an active object
  and no live reference from any handle. Active identities remain unique.
* `history_synced` accounts for transient differences between reachability
  and initialization by pending work. `drains` bounds the number of resumes
  required when new requests stop. `quiescent_exact` proves equality of
  the two sets once the queue is empty. `Runtime.resident_exact` specializes
  this to catalogs of checked mixed loads, giving a surviving root, an
  actual DT_NEEDED path and physical callback words for each active object.
* `Retention.unwind_exact` proves reverse registration order and removal
  of matching exit handlers, preserving the order of other registrations.
  A NODELETE mapping contributes a reserved handle until process exit.
  Each outstanding TLS destructor contributes a reservation until its
  thread exits and the loader collects the mapping. `reserved_step`
  preserves the counts through ordinary operations. `pin_live` proves
  availability of the entire reserved closure at rest.

## Native comparison

Run `python3 verification/dyn_lifetime.py --linker target/debug/bald-elf`
with the compiled Lean modules on LEAN_PATH. The
[fixture](../verification/dyn_lifetime.py) builds ten objects with Bald.
A bridge passes each callback to a host routine that can issue more
dlopen and dlclose calls on the same thread. Each script runs in a fresh
process. The [replay](../verification/DynLifetimeReplay.lean) checks all
ten roots independently with both loaders, compares their plans and
uses the mixed plans to predict callback labels and return boundaries.
The 28 scripts exercise shared dependencies, double opens, reopen,
two- and three-member cycles, recursive calls from direct hooks and
from arrays, and closes that finish after the nested call has returned.
The replay also rejects invalid handles, unmatched closes, an empty
resume and an unresolved edge offered as a cycle.

Four additional traces use a Bald-linked DSO with real
`__cxa_atexit`, `__cxa_finalize` and `__cxa_thread_atexit_impl` registrations.
The host tests ordinary close, RTLD_NODELETE, linker flag `-z nodelete`
and closing on a worker before its TLS destructors run. The worker
joins before the next collection. The driver checks the emitted dynamic
flag and tries an extra ordinary close against the reserved references
in Lean. These four tests supply the registration events and hook labels
to the model. They do not infer the behavior of the C bodies from ELF.

## Proof boundary

The formal result is about the stated transition system. Inputs include
the loader's serialized operation order, the callbacks' nested requests,
the registration stream, thread exits and retention decisions. The catalog
assumes stable identities and callback lists for shared mappings. Hooks
return normally and leave future entries intact. The model does not
execute callback instructions, derive thread schedules, or prove the
implementation of glibc. Native traces sample its tie choices and
collection behavior. In particular, no equivalence is claimed for every
possible graph, namespace, or resurrection of a mapping mid-destruction.
