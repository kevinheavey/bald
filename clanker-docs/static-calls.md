# Does a stripped call land on the winning definition?

Two objects can provide byte-for-byte identical implementations of `foo`.
Running the binary or comparing the bytes at the destination would miss a
call to the wrong copy. The test checks the address as well as the bytes.

## Run the experiment

Use Linux, Python 3, GNU `as`, the repository Rust toolchain and Kani 0.68.0
for the optional symbolic check. From the repository root run

```sh
python3 scripts/verify-static-calls.py --with-proofs
python3 scripts/verify-static-calls.py --linker target/debug/bald-elf
python3 scripts/verify-static-calls.py --check-image ./program caller.o left.o right.o
```

The first command runs Kani and builds the ELF linker. The second runs the
native matrix against an existing build. The third only reads the image and
the direct objects in their original command order. Nothing runs on the
production link path.

## What the native checker establishes

The checker reuses the [static link reference model](static-link-core.md)
to select ordinary definitions and place aligned input contributions.
It reads the base from a dedicated read-execute load and checks the entry,
mapping, initialized input bytes and every supported direct call. It adds
the signed displacement to the address just after the instruction and
compares that destination with the selected definition. It can do this
without output symbols or section headers.

Use cold, static x86-64 ELF executables whose only nonempty allocated input
section kind is ordinary `.text`. The entire executable load must be the
ordered text contributions and their alignment gaps. The only supported
relocations are `R_X86_64_PLT32` with addend -4 immediately following an
E8 opcode. The caller supplies well-formed objects with actual call sites.
The checker does not establish instruction boundaries, validate arbitrary
ELF, constrain padding or certify other loads. Archives, GC, folding,
dynamic linkage and custom layout policies are outside this experiment.

The native matrix varies object order, provider alignment, symbol offset
and binding. It checks missing and duplicate strong definitions as link
failures. For each accepted link it clears the section table references in
a copy, then separately changes the entry, opcode, callee bytes and execute
permission. Where two providers exist it also retargets the displacement
to the losing copy, preserving both implementations.

## Where the symbolic claim starts and ends

The [Kani harness](../crates/bald-elf-replace-reloc/tests/loaded_call.rs)
uses Bald's ELF symbol and RELA readers, ordinary definition selector,
patch cursor, relocation target lookup, replacement writer and segment
encoder. It follows the selected definition through a direct call into a
144-byte sectionless image. An independent decoder reads the emitted
program header, maps the entry and call destination and checks the exact
winning slot and its return opcode.

There are three eight-byte slots, one caller and two providers. Kani
varies both binding strengths, all three caller positions, the common
provider prefix from zero to three bytes and the reference index between
two target slots. Two strong definitions must report a collision.
The first weak definition wins a tie. A successful proof must reach a
backward weak tie and a forward call to a later strong provider.

The harness supplies the one-name grouping, the target table construction,
the fixed ELF header and the copy schedule. Diagnostics are replaced with
panics. The native run exercises the cold linker. The symbolic run uses
the replacement writer and does not prove the cold driver, its parser,
its scheduling or equality of the two writers. An attempt to include the
general ELF parser in the proof was stopped during symbolic execution.
The independent decoder avoids allocating tables for a fixed one-load image.

## Results on the change based on `95ba1e7e51`

Kani 0.68.0 with CBMC 6.11.0 passed in 112 seconds with all three covers,
unwind checks enabled and a symbolic base of `(u32 + 1) * 4096` in wide
arithmetic. In a separate source copy, changing `Rela::resolve` from
`targets.get(self.sym as usize)` to `targets.get(1)` failed the assertion
`reached == base + expected as u64`. This checks sensitivity to a caller
whose reference uses the second target slot.

The fresh debug ELF build passed 33 stripped links and the same 33 images
with section table references removed. It refused nine duplicate strong
cases and one missing definition. The checker rejected all 159 corruptions,
including 27 redirects to a byte-identical losing definition.

The next useful extension is to check the cold writer and the replacement
writer against the same decoded destination for the same resolved inputs.
The current result leaves their agreement open.
