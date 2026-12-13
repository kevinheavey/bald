# Separate DWARF files

`verify_split` checks the executable and its companion against the same
ordered compiler objects. This is a separate, opt-in T7 claim. A regular
`bald-validate` runtime pass still excludes non-allocated DWARF.

## Run

Build the example from the workspace. The compiler-driver test uses a
Bald executable capable of GNU ELF linking and a temporary `ld.bfd` name.

```sh
cargo build --locked -p bald-validate-debug --example verify_split
BALD_INTERNAL_TEST_GC_LINKER="$PWD/target/release/bald-elf" \
  cargo test --locked -p bald-validate-debug --test split
```

For a matching two-file freestanding application, provide `_start`, an
explicit filename for Bald's companion, and all objects in link order.

```sh
gcc -O1 -gdwarf-5 -ffunction-sections -ffreestanding -fno-pie \
  -fno-stack-protector -fcf-protection=none -c entry.c library.c
gcc -B/path/to/bald-ld-directory/ -fuse-ld=bfd -static -nostdlib \
  -Wl,--no-incremental,--build-id=none,--separate-debug-file=app.debug,-e,_start \
  entry.o library.o -o app
/path/to/verify_split app app.debug entry.o library.o
```

Supply the expected debug file explicitly. The checker never follows a
path taken from the executable. It compares the requested basename,
terminator, padding and GNU CRC32, checks the stripped debug payload is
absent from the program, and compares the companion's allocated-section
mirrors, segment projection and symbol table with the checked executable.

## Checked scope

The profile is a fresh, statically linked x86-64 GNU-mode executable with
default placement, no section GC and no build ID. Use direct objects with
one complete DWARF 5 compilation unit each and a unique strong, named
function occupying each nonempty code section. The ordinary runtime pass
must succeed first. The companion must retain all ordinary DWARF sections
with input-order concatenation and alignment, except for deduplicated
string tables. The checker validates every referenced string and the set
of complete strings. It checks every debug relocation and all ordinary
payload bytes against the original objects. Supported fields are DWARF32
section offsets and 64-bit addresses relative to defined code sections.

The checker then uses `gimli` to compare each compilation unit's ranges,
its address index when present, and every concrete named subprogram range
with the final function extents from the runtime pass. Tests change both
the input and companion while preserving the CRC and field relationships
to exercise these independent range checks.

This does not validate the compiler's line numbers, source paths,
expressions or inline call trees. It does not cover split compilation
units (`.dwo` or `.dwp`), stripped symbol tables, garbage collection
tombstones, compressed DWARF, suffix-merged pools or incremental edits.
