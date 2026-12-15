# Constructors, destructors and repeated group loads

[Object lifetime histories](dyn-lifetime.md) extend these results to
cycles, reentrant operations, retention and registered destructors.

[DynLifecycle.lean](../verification/DynLifecycle.lean) uses a checked
`Program`. Its entry points are `Lifecycle.callbacks o (p.loaded o)` for
a single file, `Lifecycle.schedule p startup` for group ordering and
`Lifecycle.run schedule changes handles` for a reference-count history.

## What Lean proves

* `array_exact` checks each dynamic array address and byte count as a
  pair. The mapped file range contains a whole number of ELF64 pointers.
  For every array index the callback is exactly the eight-byte word in
  the relocated image at that offset. Missing pairs produce empty arrays.
* `callbacks_exact` places DT_INIT before the forward DT_INIT_ARRAY,
  then on teardown reverses DT_FINI_ARRAY before DT_FINI. DT_PREINIT_ARRAY
  is read separately. Direct tags use the object's load bias.
* `schedule_sound` proves that scheduling includes each reachable file
  exactly once. Every direct dependency precedes the dependent object.
  Among ready files the implementation chooses the first in reversed
  breadth-first scope order. Cycles with no topological order fail.
  Only the startup root can have nonempty preinit callbacks. The schedule
  emits those before all initializers. Every callback must land in a
  file-backed executable PT_LOAD of the group. `shutdown_sound` proves
  that each dependent precedes its dependencies in teardown order.
* `run_iff` characterizes accepted histories by the handle balance at
  every prefix. `history_exact` gives the final reference count and the
  emitted trace for arbitrary finite sequences. Including any start
  before the initial state, the trace consists of complete start/stop
  periods and one additional start exactly when references remain.
  Only the first acquire and last release emit callbacks.

## Native comparison

[The fixture](../verification/dyn_lifecycle.py) builds a freestanding PIE
and four DSOs with Bald. Two siblings share one leaf. Each DSO writes a
distinct character from each of its six callbacks. Two preinit routines
in the executable write two more. The PIE's entry point invokes the
dynamic linker's finalizer passed in RDX. A separate process calls
dlopen twice, closes twice, then opens and closes once more, marking
each call boundary. [Replay](../verification/DynLifecycleReplay.lean)
recovers addresses from the relocated images and translates them to
characters using the assembly labels reported by nm. Synthetic load
biases keep the file address domains distinct.

The tests require actual RELA and RELR outputs and compare 148 native
callback emissions across the two modes. In each mode the checker also
rejects preinit in a non-startup group, a partial final array entry, an
initializer in a non-executable load and an extra release. Run
`python3 verification/dyn_lifecycle.py --linker target/debug/bald-elf`
with Lean 4.12.0 and the compiled modules on LEAN_PATH.

## Scope

This models a closed acyclic, unloadable group with a single external
handle class and serialized operations. It assumes returning callbacks
that leave future entries intact. The execution of callback bodies, their
side effects, exceptional returns, nested loader calls, NODELETE policy,
shared references across independent groups, TLS destructors and
compiler-managed atexit lists are outside this result. The native traces
check glibc's tie order for the fixture. The proof requires dependency
order and does not establish glibc's exact order across arbitrary graphs.
