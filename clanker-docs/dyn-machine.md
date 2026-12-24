# Running x86-64 IFUNC resolvers and callbacks in Lean

[The mixed runtime](dyn-runtime-graph.md) describes the relocation made
for each supplied resolver answer. Here the answer comes from executing
the resolver. An invocation starts at the selected definition, decodes
instructions in the mapped image and returns an address from RAX. The
next invocation sees the memory writes of the preceding one. A resolver
can read an earlier relocation, update a counter and choose a different
implementation on every call.

## What the proofs establish

[DynMachine](../verification/DynMachine.lean) defines instruction
decoding, execution and a transition relation. For each fetched
instruction, `fetch` produces an image, a file offset, an executable
mapping and byte equality with current memory. Instructions are decoded
again at the current PC on every iteration. The input supplies neither
branch outcomes nor a list of expected opcodes.

* `step_iff` and `trace_iff` characterize exactly when the evaluator
  succeeds from a live PC. A successful trace returns within the supplied
  instruction budget. `deterministic` gives uniqueness across budgets.
* `effects` and `prefix_fetch` recover control flow through nested calls,
  the ordered byte writes, and instruction decoding after the earlier
  writes. `reserved` preserves all relocation reservations, including
  the full destination capacity of a COPY.
* [DynMachineRun](../verification/DynMachineRun.lean) connects execution
  to [lifetime scheduling](dyn-lifetime.md). `lifecycle` obtains the
  physical callback arrays, checks them against the memory at entry to
  the hook list, and proves a completed path for every callback in order.
  Each call gets the previous one's output memory.
* `resolver_record` traces a deferred IFUNC entry back to a reachable
  object's relocation. `cache_miss` recovers the resolver's path, return
  register, executable target and memory effects. `invoke_exact` adds
  the selected implementation's path. `bound_target` shows that the
  implementation leaves the published resolver result intact and the
  next demand for this site hits that exact address.

[DynMachineEager](../verification/DynMachineEager.lean) schedules
immediate R_X86_64_64, GLOB_DAT and JUMP_SLOT bindings to GNU IFUNCs,
plus IRELATIVE. `named` links a global resolution to the selected
versioned entry. `irelative` derives the resolver address from load bias
and addend. `records` relates the work list to all reachable objects'
parsed records in both directions.

The evaluator stages ordinary relocation effects, restores pending
resolver words from the original mappings, then runs immediate jobs in
reverse discovery order across files and record order within a file.
Each job receives the last one's memory with its result word installed.
`executed` accounts for every answer in order. `checked` links the
result to a second group check using only the computed answer table.
Every relocation's bytes must match in the resulting memory, including
ordinary relocations and COPY destinations. An order-dependent mismatch
fails this check. The initial group used by the replay has a constant
zero placeholder for immediate answers. Each pending word is restored
before the first resolver starts.

## Executing the reference writer's resolvers

[`SystemLinkRunMain resolves`](link-dynamic.md#gnu-indirect-functions)
runs the resolvers of a planned link and its libraries, also with
an external C library or a supplied host scope. The [adapter](../verification/LinkReferenceDynamicResolverExecution.lean)
takes the file and its checked relocations, runs
the eager installer, and rebuilds the same group using its computed
answers. Host relocations, external startup words and the three
loader-owned GOT words have unknown live values. Accesses to those
ranges fail. Ordinary host data starts at the supplied mapped bytes.

* [Execution proofs](../verification/LinkReferenceDynamicResolverExecutionProofs.lean)
  give the actual eager prefix, the selected resolver's instruction
  path and the RAX used in its stored value. `irelativeSlot` starts from an
  IRELATIVE relocation. `namedSlot` uses the selected versioned symbol and also
  handles deferred sites. A hit uses the first call's target.
* [Demand proofs](../verification/LinkReferenceDynamicResolverDemandProofs.lean)
  show that the slot cache and the byte contents of **all** relocation
  sites agree with the reference loader after every successful history.
  A cache miss retains the resolver's other effects. Cache hits leave
  the entire session unchanged. With `--uncached`, `uncachedAt`
  recovers an instruction path for each occurrence, even at a repeated
  site. The next resolver receives the preceding execution's final
  memory. `noInstalls` keeps every relocation word at its startup
  value while ordinary writes by the resolver remain visible.
* `stablePages` combines the instruction-level `Machine.relro` result
  with the loader's [page check](link-dynamic.md#read-only-pages-after-relocation).
  After startup, a demand preserves every protected byte in every
  image, including bytes outside the relocation slots.

## Shared effects under interleaving

[DynMachineThreads](../verification/DynMachineThreads.lean) gives each
caller a private PC, return stack and registers. A command starts a
callback, demands a slot, executes one instruction, or completes a
returned call. Every instruction sees the current shared memory.
Publication and the start of its corresponding implementation are one
scheduler transition. A thread can retain an earlier result while
another thread replaces the cached target for the same slot.

`turn_iff` and `run_iff` characterize legal events and histories.
`private_regs` preserves other callers' local state. `memory` reconstructs
the shared bytes from all instruction stores and publications. For a
valid group and correctly owned outstanding resolvers, `slot` projects
one slot's cache state and bytes from its own publication history. A
fresh pool has no outstanding tasks. With caching disabled no publication
changes the slot.

`xadd` proves a single locked fetch-and-add returns the old shared word
and updates just that word in the same transition. For any prefix in
which only locked increments write the counter, `tickets` and `ticket`
give the final counter and the next issuer's old value, modulo 2^64.
Other threads may write elsewhere throughout that prefix.

## Native comparison

[The driver](../verification/dyn_machine.py) builds real Bald DSOs
and runs them in fresh glibc processes. [The replay](../verification/DynMachineReplay.lean)
parses those same bytes using the observed load biases. It follows
each exported wrapper's branch to the cold PLT entry and checks the
indirect jump address, pushed relocation ordinal, matching JUMP_SLOT
record and two reserved PLT0 references relative to DT_PLTGOT. The model
predicts and compares the GOT slots, immediate words, RAX results,
shared data and callback effects. The driver holds a provider reference
across client unload so finalizer writes remain observable.

* Twelve sequential loads cover lazy binding, LD_BIND_NOW and
  LD_BIND_NOT across three assembly variants and an optimized C
  provider. They include counter wraparound, two named IFUNC pointers
  per load, an addend of seven, and a local IRELATIVE resolver with its
  own side effect. The NOW case compares the two early PLT resolutions
  with a full eager batch.
* Twelve more loads hold three callers inside resolvers after their
  locked increments. Two miss the same slot and choose different
  implementations. All six release orders run under both cache
  policies. The replay executes a closed-gate loop once, then executes
  release code as a fourth task. Native busy-wait iteration counts are
  unobserved. Both slots are called again after all workers complete.
* The 24 loads comprise 96 init/fini calls and 120 implementation calls.
  There are 96 negative controls across cache policy, insufficient
  fuel, an immediate RET with an unknown return value, and an unsupported
  instruction. The replay also rejects early publication and reuse of
  an active caller. Mutated code is interpreted only in Lean.

From the repository root on glibc Linux x86-64, use Lean 4.36.0, GNU
binutils, Python 3, the Rust toolchain and Clang with an x86-64 backend.
The C case was tested with Clang 22 at -O2. A different compiler's
instruction selection can require additional decoder cases.

```sh
scripts/check-relr-proof.sh --dynamic
```

With the verification modules already compiled on LEAN_PATH, the
individual comparison is also available.

```sh
python3 verification/dyn_machine.py --linker target/debug/bald-elf
```

## Execution boundary

The supported integer encodings include register and immediate MOV,
ADD, SUB, AND, XOR, TEST and CMP, selected memory-source forms, 32-bit
loads and tests, byte, dword and qword memory comparisons with an
immediate, 64-bit loads and stores, LEA, direct CALL and RET, relative jumps, unsigned
carry and zero branches and conditional moves, locked XADD, NOP,
PAUSE and ENDBR64. Memory addressing supports RIP-relative and base
plus displacement forms without SIB. The model tracks ZF and CF and
permits writes to the System V caller-saved integer registers. Registers
and flags start unknown. An unknown input required by a computation,
unsupported instruction, failed access check or exhausted fuel stops
the evaluator without a successful result.

The model assumes a private return stack, low canonical addresses,
naturally aligned data accesses, and sequentially consistent instruction
interleavings. It checks PT_LOAD permissions and conservatively excludes
instruction stores to GNU_RELRO ranges, any extra bytes on the
protected first page, the three reserved GOT words and relocation
reservations. The dispatch proofs start at a requested
slot. The wrapper and PLT0 checks are additional replay tests. The
function-entry ABI and transfer through glibc are assumed. Callback lists
are fixed when their execution starts.

These proofs are relative to the Lean decoder, instruction semantics,
group checker and scheduling rules. They do not establish equivalence
to a CPU specification, every x86 instruction or memory ordering,
arbitrary loader relocation orders, or glibc internals. Native stack
access, floating point, syscalls, signals, CET enforcement, page
protection changes, async cancellation and progress of spinning
threads are outside this model. The native comparisons give independent
evidence for the linked binaries and the observed schedules.
