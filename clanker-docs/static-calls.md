# Does a stripped call land on the winning definition?

Two objects can provide byte-for-byte identical implementations of `foo`.
Running the binary or comparing the bytes at the destination would miss a
call to the wrong copy. The test checks the address as well as the bytes.

## Run the experiment

Use Linux, Python 3, GNU `as` and the repository Rust toolchain. From the repository root run

```sh
python3 scripts/verify-static-calls.py
python3 scripts/verify-static-calls.py --linker target/debug/bald-elf
python3 scripts/verify-static-calls.py --check-image ./program caller.o left.o right.o
```

The first command builds the ELF linker and runs the native matrix on it. The second uses
an existing build. The third only reads the image and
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

[link_agrees](link-reference.md#from-translated-rust-to-loaded-bytes) proves in Lean that the
replacement writer puts into a caller what the loader needs to reach the selected definition. It uses
Bald's symbol and RELA readers, definition selector and writer, for any number of definitions. The
first strong definition wins, or else the first weak one, and two strong ones collide.
[patch_slot](../verification/aeneas/LinkTargetPatch.lean) covers the lookup in a target table by symbol
index. Until 2026-12 a Kani harness checked this for two providers and one caller in a small image.

The native run exercises the cold linker. The proof is about the replacement writer. It does not
prove the cold driver, its parser, its scheduling or equality of the two writers.

## Results on the change based on `95ba1e7e51`

The fresh debug ELF build passed 33 stripped links and the same 33 images
with section table references removed. It refused nine duplicate strong
cases and one missing definition. The checker rejected all 159 corruptions,
including 27 redirects to a byte-identical losing definition.

The next useful extension is to check the cold writer and the replacement
writer against the same decoded destination for the same resolved inputs.
The current result leaves their agreement open.
