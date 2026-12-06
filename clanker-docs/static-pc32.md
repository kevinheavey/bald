# Static ELF PC32 verification

Run `python3 scripts/verify-static-pc32.py` on x86-64 Linux with the repository
Rust toolchain, Kani 0.68.0 (`cargo kani setup`), GNU `as` and an executable
temporary filesystem. The command checks the production PC32 calculation,
builds the standalone ELF linker without LTO, and checks every link below.
`--linker PATH` runs just the end-to-end check against a specified binary.

## End-to-end claim

For every member of the following **finite input family**, a fresh, single-threaded
static link must either produce the specified executable or diagnose an overflowing
PC32 relocation. Both input objects are ELF64 little-endian x86-64 ET_REL. The
assembler templates and the precise command-line flags are in
`scripts/verify-static-pc32.py`.

| Input dimension | All values checked |
| --- | --- |
| Reference object | Global entry `_start`, 0 or 3 NOP bytes, a RIP-relative LEA referencing `alpha` or `beta`, then Linux exit with the computed address |
| Definition object | An 8-byte-aligned one-byte function and a 16-byte-aligned data section with a prefix and two distinct one-byte global definitions, in either name order |
| Command line | Both object orders, explicit entry, static, incremental linking disabled, one thread, fresh output directory per case |
| Layout | Default layout, or fixed text/data VMAs at (0x401000, 0x405000) or (0x408000, 0x402000) |
| Relocation | One ELF64 RELA record of type R_X86_64_PC32, with a nonzero sentinel in the input instruction field |
| Addend | Every signed 8-bit integer. For each fixed layout, also the addends producing displacements −2³¹−1, −2³¹, 2³¹−1 and 2³¹, and the minimum and maximum signed 64-bit addends |

The checker predicts the two input contributions' placements from their sizes,
alignment and input order. It uses the requested bases in the fixed layouts.
In the default layout Bald chooses the bases, and the checker reads them from
the emitted sections and checks their mappings. It computes the reference
and definition addresses independently of the output symbol values.

On success the checker reads the ELF header, section headers, program headers,
symbol table and section payloads. It checks the entry point, four global
definitions, input alignment, the non-overlap and permissions of load mappings,
the complete function and data payloads, and the exact little-endian field for
`S + A − P`. Here `P` is the address of the first relocated byte. It also runs
the emitted ELF and checks the process's exit status against the low byte of
`S + A + 4`, accounting for the LEA's next-instruction address. Inter-function
alignment padding has no prescribed byte value. Overflow cases must name the
PC32 relocation and target symbol in an out-of-range diagnostic, exit with an
error, and leave no output image in the fresh directory.

## Arithmetic proof and limits

Kani calls the production `pc32_value` used by the ELF relocation writer.
Symbol address, addend and place vary independently across all 64-bit patterns.
The oracle evaluates the expression in 128 bits, reduces it to the ELF64 address
space, and tests whether sign-extending the low 32 bits reproduces that value.
It checks agreement on acceptance, the encoded word, and reconstruction of the
target from the place and signed displacement.

The universal proof covers the relocation calculation. Resolution, layout,
serialization and Linux loading are checked by exhaustive execution of the
12,480 specified jobs on the built binary. This is a single-threaded execution
check for each input, with the assembler, kernel, hardware and independent
Python ELF reader in the trusted environment. Other object encodings, arbitrary
programs, dynamic linking, relaxation variants, incremental state and concurrent
schedules are outside the end-to-end claim.

## Mutation checks

During verification, advancing the place passed by the production relocation
loop by four bytes made the executable checker reject the first default-layout
link. The checker expected a displacement of 3965 for that case. Independently,
subtracting four inside the PC32 calculation made Kani reject both its range
and field-value assertions. Changing just the published address of `beta`, or
removing execute permission from the text load, also failed image validation.
