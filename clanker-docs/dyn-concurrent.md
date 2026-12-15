# Concurrent PLT calls and stateful IFUNC resolvers

Three threads can enter the same IFUNC through one unbound x86-64
JUMP_SLOT. All three can execute the resolver, even with normal caching.
An early caller can finish last and replace the address used by intervening
calls. A correct model needs to track each caller's answer separately from
the current GOT word.

## What Lean checks

`verification/DynConcurrent.lean` separates the load that observes a miss,
the resolver effect, and the completion of the fixup. A hit observes the
current word directly. A completion returns the caller's private answer.
With caching enabled it also publishes that answer. With `LD_BIND_NOT`
the pending word stays in place.

* `Concurrent.trace_sound` characterizes acceptance in both directions
  for arbitrary finite histories. At every prefix each caller's status is
  determined by its latest event. Shared state is the fold of resolver
  effects in execution order. The slot holds the most recently published
  address or the original re-entry word, and every byte outside it is
  preserved.
* `Concurrent.ticket_count` specializes this to a shared counter. A miss
  that has yet to enter the resolver contributes zero, a blocked resolver
  that has already fetched a ticket contributes one, and a hit contributes
  zero.
* `Concurrent.selected` traces an IFUNC selection to the physical dynamic
  symbol index, type and address in the checked provider scope.
* `Concurrent.eager_effects` processes named IFUNC and IRELATIVE calls in
  relocation order. A handler takes the site, resolver address and shared
  state. Each answer is computed from the state left by earlier calls.
  Checked locations are unique, and subsequent nonoverlapping writes can
  run in any permutation.

`verification/DynConcurrentRuntime.lean` connects these histories to a
valid mixed runtime image. `Concurrent.origin` finds the resolution and
subsequent publication by the same caller for each observed binding.
`Concurrent.composed` proves equality of the complete byte image with
a mixed load containing only the winning new call. This preserves COPY
snapshots, TLS data and earlier bindings at other sites while retaining
all effects in the resolver state. `Concurrent.direct_composed` proves
that every winner for a fixed ordinary function has the same address.

`verification/DynConcurrentGroup.lean` extends this result to arbitrary
interleavings across any number of reserved slots. `Concurrent.interleaved`
proves exact event permissions and image contents. Direct function lookups
leave shared resolver state alone. IFUNC calls receive their site's selected
resolver and the shared state left by every preceding effect, across sites.
Each slot's bytes depend on its own publications. The theorem preserves
all other cells in the mixed image and every byte outside participating
slots. Invocation ids are local to a slot.

## Native replay

After building the Lean modules, run
`python3 verification/dyn_concurrent.py --linker target/debug/bald-elf`
from the repository root with the compiled modules on `LEAN_PATH`.

The script builds a client and an IFUNC provider with Bald. A locked
fetch-and-add selects an alternating pair of implementations. Per-ticket
gates keep three real glibc fixups outstanding before any can finish.
Fresh processes cover all six release orders with caching enabled and
disabled. Twelve histories race all callers on one slot and twelve
use two slots whose symbols share the resolver. A new call after each
release observes the intermediate and final bindings. The eager
client uses two absolute references with different addends and one
PLT reference to the same resolver.

`DynConcurrentReplay.lean` reads the ELF bytes, checks the resolver
instructions and implementation addresses, then compares counter values,
GOT words and return values with the model. Negative controls change the
counter, either slot or a private answer. They also attempt publication
through the wrong slot and reuse of one eager answer. The eager replay
also reverses the store schedule after collecting effects.

## Assumptions

The concurrent model uses a fixed lookup scope. It assumes atomic aligned
word loads and stores. Each specified resolver transition has a single
point at which its effect becomes visible.
Resolver state is separate from the relocation image. The native counter
does not wrap in the test. Each returned address denotes an implementation
distinct from the lazy trampoline. These are finite safety properties.
They do not prove progress of blocked callers, the glibc or CPU
implementation, or the behavior of arbitrary resolver machine code with
unsynchronized memory accesses.
