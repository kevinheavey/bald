# Dynamic ELF output from Lean

For shared libraries exporting thread-local variables, see [dynamic TLS providers](link-tls.md#dynamic-providers).

[LinkReference.Dynamic](../verification/LinkReferenceDynamic.lean) builds
Linux x86-64 shared objects from an ELF relocatable object. Supply a
SONAME, optionally a default symbol version, and any direct shared
libraries in lookup order.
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
echo 'extern long count; long *ptr = &count;' | gcc -x c -fPIC -c -o ptr.o -
"$ref" -o libcount.so -shared -soname libcount.so --version COUNT_1 count.o
"$ref" -o libptr.so -shared -soname libptr.so ptr.o libcount.so
LD_LIBRARY_PATH=. python3 -c 'import ctypes as c; print(c.POINTER(c.c_long).in_dll(c.CDLL("./libptr.so"), "ptr")[0])'
python3 verification/link_dynamic.py "$ref" --bald target/debug/bald-elf
```

The [replay](../verification/link_dynamic.py) can also run without
`--bald`. It checks a writable aligned data export using glibc through
Python ctypes, compares a GCC function and multiple data symbols with
GNU ld and optionally Bald in fresh processes, checks determinism and
rejects damage to both hash tables, SONAME, symbol size and data.
Two providers export the same name. Reversing their order changes
the selected address. The replay checks positive and negative addends,
a consumer that defines and requires versions, successful and failed
`dlvsym` lookups, mismatched providers, and links with GNU ld and
Bald on either side of the shared-library boundary.
Both image modes of `scripts/check-relr-proof.sh` include the replay.

## Scope and guarantees

The [input reader](../verification/LinkReferenceDynamicInput.lean)
accepts one initialized .data or .data.rel contribution and one .text contribution,
each optional, with alignment up to 4096. Exports are unique strong
default-visible names. It rejects groups, nonempty BSS
and other allocated sections. Use `-fno-asynchronous-unwind-tables`
for simple C functions without unwind information.

[Import selection](../verification/LinkReferenceDynamicImports.lean)
retains every supplied library as a DT_NEEDED entry in command order.
Each strong undefined symbol must be referenced and match a public
default definition. R_X86_64_64 data references become .rela.dyn
records with their original addends. [Version tables](../verification/LinkReferenceDynamicVersions.lean)
assign fresh indices to the output version and each distinct pair of
provider SONAME and version name. `--version NAME` applies to all exports.
The replay models a closed group, with a zero root bias and library
biases spaced 4 GiB apart. Actual load addresses are chosen by glibc.

[The proofs](../verification/LinkReferenceDynamicProofs.lean) distinguish
construction from validation. The shared cell writer establishes all
planned field values on success. Before publishing, the linker also
runs the [dynamic reader](dyn-group.md) on those bytes. The certificate
connects each exported input row to its physical dynamic symbol and
lookup through every emitted hash table. Each contribution is aligned
and its initialized bytes are visible through the decoded load segments
before relocation. For a versioned import the named provider in the
discovered group must define the version. For every planned pointer,
the physical record has its expected ordinal and the word in the
[loader model](dyn-lazy.md) equals the resolved address plus its addend
modulo 2^64 after every call history.
`--check` runs the same validation on an existing file. It checks the
reference layout and ignores unused padding. The host loader and the
semantics of the supplied machine code are tested experimentally.
