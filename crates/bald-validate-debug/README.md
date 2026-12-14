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

## GNU map and build ID

When the link requests a map or build ID, give the checker those
requirements explicitly. Run in the link directory with the original
spellings and order of all object paths.

```sh
gcc -B/path/to/bald-ld-directory/ -fuse-ld=bfd -static -nostdlib \
  -Wl,--no-incremental,--build-id=sha256,-Map=app.map,--separate-debug-file=app.debug,-e,_start \
  entry.o library.o -o app
/path/to/verify_split --build-id=sha256 --map=app.map app app.debug entry.o library.o
```

Bald stamps the ID before splitting the image. The verifier combines
the loaded prefix from the program with aligned nonallocated payloads
and section headers from the companion to recover the exact pre-split
hash input. It applies the [requested digest](../bald-validate-build-id/README.md)
and requires the same checked descriptor in both files. The regression
compares these recovered bytes with a separate unsplit Bald link for both
`sha1` and `sha256`. Ordinary verification never invokes a linker.

The optional GNU map check parses fields independently of wrapping and
column widths. It requires the complete ordered output sections, input
rows, paths, function symbols and boundary addresses. Merged string rows
give the first string's location and the original size. Unwind rows follow
the actual checked FDE boundaries after CIE sharing. This profile requires
one FDE per function for objects supplying unwind records, simple UTF-8
paths without whitespace and the default memory configuration.

## Checked scope

Use direct x86-64 objects with one DWARF 5 compilation unit each.
Functions may share a section if their names, extents and final addresses
identify a single placement. The GNU map check requires one function per
section. The ordinary runtime pass must succeed first. The companion must retain all ordinary DWARF sections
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

The line program must describe a sequence for each code section. Rows use
valid file indices, stay ordered within the section and terminate at
its exclusive end. A GCC row at that end may have zero length. Rebuilding
with a larger preceding function moves a second function to a new address
and source line. Both GCC and Clang tests check the two fresh links,
compare with `addr2line` and reject a stale companion or old line address
even after recomputing the checksum.

For static links, `verify` also checks GC tombstones, compressed DWARF
and split units. Keep `CompilerPins::record` from compiler completion
separately and call `CompilerPins::verify` to distinguish changed or
missing inputs from a bad link.

For standalone GNU PIEs and shared libraries without a build ID,
`verify_dynamic` takes the runtime invocation, the unstripped image,
the companion name and bytes, and optionally a subsequent stripped
image. It revalidates the stripped image and compares allocated sections.
The compiler's source locations and inline decisions remain trusted.
