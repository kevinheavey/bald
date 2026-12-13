# Static ELF32 validator

Check a little-endian i386 or ARMv7 executable against all direct objects supplied
in original order. Include the startup assembly defining `_start`.

```sh
cargo run --release -p bald-validate-elf32 --example validate-elf32 -- \
    ./out start.o work.o values.o
cargo run --release -p bald-validate-elf32 --example validate-elf32 -- \
    --arm ./out start.o bridge.o compute.o
```

Exit 0 means verified under this profile. Exit 1 indicates contradictory
output. Exit 2 indicates unsupported inputs, layout, or invocation.

## Scope

* Ordinary text, read-only data, writable data and BSS. Unstripped static
  output with strong global definitions and a non-executable stack.
  Input and output must use ELF32 headers and 32-bit extents.
* Check aligned placement, load permissions, ordinary bytes, padding, symbol
  values, symbol sizes and the entry point. File symbol and comment contents
  are outside the claim.
* Each R_386_32, R_386_PC32 or direct static R_386_PLT32 field takes its
  implicit addend from the four input bytes. Check the word modulo 2^32.
  Segment and section extents cannot wrap around the address space.
* No GC, archives, scripts, requested bases, dynamic loading, GOT, TLS,
  weak resolution, debug information or general unwind tables are covered.

## ARMv7 profile

The `--arm` profile accepts the Clang ARMv7-A EABI5 soft-float attribute
sets in the fixtures. Each text section must be fully covered by aligned,
contiguous functions and have one ARM or Thumb mapping symbol. Check the
Thumb bit on function symbols, entry and R_ARM_ABS32 callbacks.
Decode BL and BLX with the appropriate PC bias and call state.
A direct A32 tail call must remain
an unconditional B to an ARM function. Check split MOVW/MOVT immediates
and unchanged register fields. Reject veneers and noncanonical call addends.

Each C object must have one PREL31-linked CANTUNWIND entry per function,
in address order. Earlier assembly has one function per object and no
unwind entries. The linked index must end at the end of text and
may extend CANTUNWIND to cover the assembly prefix. Check both records
and PT_ARM_EXIDX separately from the reported ordinary field count.
General EHABI merging, personalities and exception handling are outside
this profile.

## Incremental images

Use `--reserved` after the optional `--arm` for layouts with text slots
and four trailing unused program headers. The validator checks slot size,
fill bytes, zeroed headers and the ARM index bound at the end of the last
reservation. Moved sections and archives are outside this profile.

## Cross-toolchain controls

The ignored i386 test needs Clang and GCC with i386 support, `ld.lld`, a Bald
ELF driver and `qemu-i386`. It links both compilers' freestanding objects
with both tools, executes every original image and checks altered addends,
fields, headers, symbols and padding. It needs no 32-bit system libraries.

The ARM test uses Clang with ARMv7 support and `qemu-arm` to execute all
eight combinations of ARM and Thumb code for the entry, bridge and C body,
linked separately with Bald and LLD. Each image must reject changed state,
callback, immediate, index and attribute bytes.

The edit test uses both emulators on an executable tmpfs. Set `TMPDIR`
accordingly. It changes a data initializer, repeats the same link, then
changes the i386 call target or the ARM bridge instruction set. Check the
reported paths independently of the bytes. On these fixtures the i386
data edit patches in place and the ARM data edit falls back to a full link.

```sh
BALD_INTERNAL_TEST_GC_LINKER="$ld" cargo test --release -p bald-validate-elf32 -- --include-ignored
```

## Zlib application probe

Use the pinned [Debian zlib archive](https://deb.debian.org/debian/pool/main/z/zlib/zlib_1.3.dfsg+really1.3.1.orig.tar.gz)
shared with the Wasm probe and a fresh destination. The script needs
Clang 18, LLD and both QEMU runners. It also accepts their `-static` names.

```sh
cargo build --release -p bald-validate-elf32 --example validate-elf32
python3 scripts/verify-validator-elf32.py --linker "$ld" --zlib "$archive" \
    --validator target/release/examples/validate-elf32 --destination "$dest"
```

Each link uses assembly startup, a C wrapper and zlib's `adler32.c`.
The wrapper computes nine checksums spanning the 16-byte and 5,552-byte
loop boundaries. The script compares the results with Python's zlib and
checks the executable against all three objects. It changes the seed,
then switches the target to `adler32_z`. The two interfaces return the same
values, but the stale call must fail validation. ARM controls also alter
the tail call, shorten the unwind index and duplicate an input entry.
