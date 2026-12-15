# glibc lazy binding at instruction level

The reference loader is Debian amd64 `libc6 2.41-12+deb13u4`, build ID
`86f7eb4ff495ed3f2831c6d3d662e4321762a2a3`. Its SHA-256 digest is
`c8438e4fde1934e61c88311633f00949ff645d5c04cdb8671fa3d78164d2f307`.

## Scope of the proofs

`verification/DynGlibcCode.lean` pairs instruction encodings with the
register, memory, flag and control-flow effects used here. Addresses in
objects and the stack are absolute. PCs and RIP-relative loader globals
are offsets within the loader. The thread pointer, multiple-thread field
and global-scope flag are distinct parts of the machine state.

`DynGlibcImage.lean` lists all 167 instructions in the 668 bytes from
`0x110d0` through `0x1136b` of `_dl_fixup`. The checker compares each
encoding with the supplied image. `Glibc.executed` proves that a successful
run on a matching image has a byte-backed step at every visited PC and
has reached a return. A branch to the cold assertion handler outside the
listing cannot yield a successful run.

The following theorems symbolically execute fragments for arbitrary
states satisfying the stated preconditions.

* `Glibc.indices` computes the PLT ordinal, RELA address, relocated slot
  and symbol address. `Glibc.version` handles a missing VERSYM table, the
  hidden bit, indexing into the 24-byte version records and zero hashes.
* `Glibc.acquire` and `Glibc.release` cover the multiple-thread test, GSCOPE
  flag and lookup flags, atomic exchange, and the exact Linux
  `FUTEX_WAKE_PRIVATE` arguments when the old flag is 2. `DynFutex.lean`
  connects release to the waiter protocol.
* `Glibc.dispatch` selects IFUNC from the low four bits of `st_info`.
  `Glibc.resolved` proves the indirect call and storage of the result.
* `Glibc.audited` checks the call at `0x1130c` with distinct symbol and
  target arguments. At `0x112ff` the caller loads the symbol pointer
  into RCX. At `0x11307` it places the address of the saved target in
  R8. The audit summary takes the relocation-result record address
  in RSI and the target read through R8, writes the replacement back
  through R8, and resumes at `0x11311`. The caller subsequently reloads
  the same stack word at `0x11317`. This projection is covered by the
  theorem independently of the native fixtures, which clear `LD_AUDIT`.
* `Glibc.publish` proves the `LD_BIND_NOT` branch and store.
  `Glibc.publication` connects that store to `Concurrent.advance`.
  `Glibc.group_slot` relates the actual publication block to the
  `Runtime.Group` memory of a checked, resolved, lazy JUMP_SLOT.
  Given the site in R13, the plan's answer in RAX and matching cache
  policy, it preserves agreement at every previously agreeing address.
  A first cached demand establishes the complete eight-byte slot even
  if the old slot differed. A non-caching demand requires no freshness.

`DynGlibcLookup.lean` checks 38 instructions in `_dl_lookup_symbol_x`
and 30 instructions in `do_lookup_x`. `Lookup.called` connects the
direct CALL bytes at `0x111cf` to the callee entry at `0xae90`. For
every NUL-terminated name disjoint from the call frame, `Lookup.entry`
and `Lookup.hash_name` prove that execution reaches `0xaef8` with
`HashIndex.gnuHash` in R15 and preserves memory outside the frame.
The proof follows the pair-unrolled 32-bit multiply and shifts, both
termination branches, the odd tail and the empty string. The GNU probe
proofs cover the bloom bit pair against a decoded table, division and
empty-bucket detection, the fingerprint comparison ignoring bit zero,
and advancing or terminating the chain. Each block requires its input
registers and link-map fields to represent the corresponding data.

## Replaying Bald images

Run the dynamic suite with `BALD_GLIBC_LOADER=/lib64/ld-linux-x86-64.so.2`
to require the exact reference loader. The same replay can be run after
building the Lean modules and setting `LEAN_PATH` to their output directory.

```sh
python3 verification/dyn_glibc.py --linker target/debug/bald-elf \
    --loader /lib64/ld-linux-x86-64.so.2
```

Without the option, a matching system loader still enables the full
comparison. On another build the script reports a reference-listing run.
That mode uses native ABI observations and reconstructed private metadata.
It makes no claim about the host loader's instructions. Only the exact
pinned build permits reading private fields of the fixture's link maps.

The fixture runs 32 calls to two versioned functions in eight fresh
processes. It varies ordinary versus IFUNC providers, initial versus
worker thread, and cached versus `LD_BIND_NOT` binding. Lean checks both
GOT words before and after calls using the decoded runtime group and
machine replay. On the pinned host it compares the real dynamic pointers,
version hashes, scope, GNU hash metadata and thread fields. For every
miss, replay checks the lookup arguments, executes the name hash and GNU
probe fragments, and checks the resulting trace, stack, saved registers,
return PC and answer. A separate injected waiter exercises the wake
branch. Corruptions of 25 instruction bytes and 40 observations must fail.

## Remaining assumptions

The instruction semantics, including the modeled register widths, FS
layout and atomic exchange, are trusted. The listing is specific to the
reference build. Execution assumes accessible, disjoint mappings,
nonwrapping stack operations and returning calls. Only live flags and
observable effects of external calls are modeled. The replay uses a
synthetic stack and thread pointer.

The universal proofs cover the listed fragments. The full successful
`_dl_fixup` paths are checked by execution on the fixtures. Traversal
between scopes, candidate matching and version policy inside glibc,
loader dependency updates and other lookup paths still use a returning
lookup summary. The fixture supplies the selected symbol from
`Runtime.choose` and checks the corresponding GNU probes separately.
IFUNC bodies, audit callbacks and the kernel syscall are also call
boundaries. The waiter is injected during lookup and does not establish
kernel scheduling or eventual progress. These results leave a full
implementation refinement of the dynamic loader open.
