# Dynamic ELF output from Lean

[LinkReference.Dynamic](../verification/LinkReferenceDynamic.lean) builds
Linux x86-64 shared objects from an ELF relocatable object. The only
inputs for a fresh link are object bytes and the requested SONAME.
The producer writes ELF headers, load segments, payloads, both hash
formats, dynamic symbols and strings, the dynamic directory and the
section table. File offsets double as addresses before rebasing.
The read-only tables, executable code and writable data start on
separate pages. The stack is non-executable.

## Run it

Use the pinned Lean toolchain on Linux x86-64 with GNU binutils and GCC.

```sh
export LEAN_PATH=$(mktemp -d)
(cd verification && python3 ../scripts/compile-lean.py --deps --exe LinkReferenceDynamicMain LinkReferenceDynamicProofs)
ref="$LEAN_PATH/LinkReferenceDynamicMain"
echo 'long count = 17;' | gcc -x c -fPIC -c -o count.o -
"$ref" -o count.so -shared -soname count.so count.o
"$ref" --check count.so -shared -soname count.so count.o
python3 verification/link_dynamic.py "$ref" --bald target/debug/bald-elf
```

The [replay](../verification/link_dynamic.py) can also run without
`--bald`. It checks a writable aligned data export using glibc through
Python ctypes, compares a GCC function and multiple data symbols with
GNU ld and optionally Bald in fresh processes, checks determinism and
rejects damage to both hash tables, SONAME, symbol size and data.
Both image modes of `scripts/check-relr-proof.sh` include the replay.

## Scope and guarantees

The [input reader](../verification/LinkReferenceDynamicInput.lean)
accepts one ordinary initialized .data and one .text contribution,
each optional, with alignment up to 4096. Exports are unique strong
default-visible names. It rejects relocations, groups, nonempty BSS
and other allocated sections. Use `-fno-asynchronous-unwind-tables`
for simple C functions without unwind information.

[The proofs](../verification/LinkReferenceDynamicProofs.lean) distinguish
construction from validation. The shared cell writer establishes all
planned field values on success. Before publishing, the linker also
runs the [dynamic reader](dyn-group.md) on those bytes. The certificate
connects each exported input row to its physical dynamic symbol and
lookup through every emitted hash table. Each contribution is aligned
and its initialized bytes are visible through the decoded load segments.
`--check` runs the same validation on an existing file. It checks the
reference layout and ignores unused padding. The host loader and the
semantics of the supplied machine code are tested experimentally.
