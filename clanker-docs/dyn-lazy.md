# Lazy x86-64 PLT binding

[Concurrent binding](dyn-concurrent.md) handles overlapping calls and
resolver effects across slots. [Mixed graphs](dyn-runtime-graph.md) add
IFUNC targets and marked PLT entries.

A library may load successfully, call one function twice and then fail
on the first call to another function. A missing strong PLT import can
remain unresolved until that first use. A missing required version
fails earlier, during group admission, even when all calls are deferred.

## What the proof checks

[Lazy.verify](../verification/DynLazyGroup.lean) derives the same
dependency order, version checks, hash-chain order and symbol lookup
as the [eager group certificate](dyn-group.md). The scope stays fixed.
The policy selects ordinary or dynamic weak lookup and the strict or
glibc-compatible version contract. Global immediate binding overrides
lazy mode. Each object can also require immediate binding with
DT_BIND_NOW, DF_BIND_NOW or DF_1_NOW.

For a lazy object, [startup](../verification/DynLazy.lean) retains every
ordinary relocation and treats each JUMP_SLOT as a rebase of the
original eight-byte GOT word. This supplies the resolver return address
without looking up the symbol. The reader requires a mapped three-word
resolver header with a zero second word, excluding prelinked GOTs, and
keeps relocation writes out of that header. It checks nonoverlapping
fields across the whole object, including the deferred slots.

* `relro_stable` preserves the relocated
  bytes on every [GNU_RELRO page](../verification/DynRelro.lean) through every call history. Both absolute
  endpoints are rounded down to 4096-byte boundaries as on x86-64 glibc.
  A deferred JUMP_SLOT overlapping those pages fails group admission.
  Immediate binding can protect those same slots after startup.
* `eager_resolved` proves every eager slot already has a resolution.
* `first_call` proves a successful miss stores exactly the selected
  address modulo 2⁶⁴, preserves every byte outside that word and makes
  the next dispatch a cache hit. `cached` proves the hit simply reads
  the GOT. `stable` prevents reversion to a pending state.
* `unresolved` proves a failed lookup returns no target and leaves the
  inspected state intact. This models the point of failure. Real glibc
  can terminate execution there.
* `pending_exact` and `slot_word` characterize the flag and the actual
  GOT word after every finite sequence of requests. A slot is pending
  exactly when binding was deferred and either no call has demanded it
  or lookup fails. A pending slot holds the rebased initial word. Any
  other slot holds the resolved target. This distinction remains valid
  when the two numerical addresses happen to coincide.
* `group_sound` covers each object in the accepted group. After any
  prefix, the next declared PLT dispatch agrees with fresh resolution
  and every field and surrounding byte still satisfies the invariant.

The model starts from decoded relocation requests. It does not verify
x86 execution, glibc's resolver assembly, runtime writes to the two
reserved resolver words, concurrent binding, LD_BIND_NOT, profiling,
auditing or scope changes after dlopen. A zero weak binding is an
address result, with no guarantee that it can be called.

## Native checks

On glibc Linux x86-64, build bald-elf and compile DynLazy,
DynRelro and DynLazyGroup in order after DynGroup with Lean 4.36.0. Then run

```sh
python3 verification/dyn_lazy.py --linker target/debug/bald-elf
```

[The fixture](../verification/dyn_lazy.py) uses Bald to link two versioned
function imports plus an ordinary data pointer. Each case calls dlopen
directly in a fresh process to preserve RTLD_LAZY. [Replay](../verification/DynLazyReplay.lean)
checks the classic PLT stub's indirect branch, pushed relocation ordinal,
jump to PLT0 and both reserved GOT references. It compares the native
GOT words at startup and after every successful call, along with the
immediate data pointer. These opcode checks concern the fixture.

Fifteen histories cover ordinary and reversed demand, repeated calls,
runtime and per-file immediate binding, missing imports and version
skew. With the second function removed, glibc exits with status 127
on first use after the earlier successful calls. Immediate binding
rejects that file during loading. Replacing the mandatory version while
retaining both functions also fails during loading in lazy mode.

The three RELRO histories check the dynamic table and jump slot
permissions in /proc/self/maps. Two modified program headers exercise
the difference between a partial page and one protected through its
last byte. The same protected slot is accepted with immediate binding.

Five temporary mutations failed at their intended checks. Bypassing
the cache and returning zero on a hit broke `cached`. Patching the
wrong pending flag or passing zero to the patch broke `first_call`.
Returning zero for a missing strong definition broke `unresolved`.
A separate mutation inside the byte encoder hit a proof timeout and
was inconclusive.
