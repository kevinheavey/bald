# Static instruction relocations in the Lean linker

These stages link programs without a C library or thread-local storage. Anything
else on these machines uses the [system link stages](system-link.md#other-machines).

[LinkReferenceMain](../verification/LinkReferenceMain.lean) selects the
backend from the first object's ELF machine, including the first
member of an archive. It accepts little-endian ELF64 objects and GNU
regular and thin archives. The output uses the [static
linker's](link-reference.md) packed layout with 4 KiB
pages. Use `-o` for a new file and `--check` to validate its directory and
live fields against the inputs. Use `--audit` or `--audit-stripped` to
validate another linker's placement.

## Run the checks

Follow the [build instructions](link-reference.md#static-links-and-audits) for the reference
and Bald. From the repository root, run

```sh
python3 verification/link_arch.py "$LEAN_PATH/LinkReferenceMain" --bald target/debug/bald-elf
```

Clang's integrated assembler supplies the objects. Set `CLANG` to a
cross-capable Clang if needed. The tests decode instruction words from
the actual loads and damage individual fields. The
[audit tests](../verification/link_arch_audit.py) check independent Bald
and LLD links when supplied or installed. With `qemu-aarch64`,
`qemu-riscv64`, `qemu-loongarch64` and `qemu-ppc64le` on PATH the suite
executes the corresponding images. The `-static` names of Debian's
`qemu-user-static` work too. CI's `static` job has QEMU and the pinned
reference LLD. The suite reports missing LoongArch or
PowerPC targets in Clang and requests a Power10 CPU for PCREL34 code.
Each linker chooses its own layout. To run the Rust frame tests,
install the cross targets in the repository toolchain.

```sh
rustup target add aarch64-unknown-linux-gnu riscv64gc-unknown-linux-gnu
rustup target add loongarch64-unknown-linux-gnu powerpc64le-unknown-linux-gnu
```

The test reports when it uses an assembly callee for a missing target.

### Optional compiler comparisons

The [compiler matrix](../verification/link_arch_matrix.py) compares
Lean, Bald, LLD and GNU ld. It requires Clang, GNU cross GCC and
binutils, QEMU and the relevant Rust targets. The default runs all
five suites with Bald at `target/debug/bald-elf`. Select a suite with
`--suite weak`, `--suite schedule`, `--suite workers`, `--suite rust` or
`--suite virtual`.

```sh
python3 scripts/test-subreaper.py python3 verification/link_arch_matrix.py "$LEAN_PATH/LinkReferenceMain"
```

To exercise both optional RV64 optimizers on the compiler inputs, run

```sh
python3 scripts/test-subreaper.py python3 verification/link_arch_matrix.py "$LEAN_PATH/LinkReferenceMain" --suite policies
```

This separate suite needs Clang, RV64 GCC with its assembler, and
`qemu-riscv64`. It links 72 weak-call cases, 192 scheduling cases
and four C++ virtual calls with each of `--relax-fast` and
`--optimize-layout`. It checks and audits every reference image and
executes it with its expected exit status. Cases with unwind tables
also check that each worker's unwind record covers its full code range.

The weak suite compiles the optional RV64 call for RV64IM and RV64GC,
with PIC, medlow and medany addressing. The schedule suite compares
eight GCC callers on RV64G and RV64GC, including arithmetic between
address fields and a loop with an optional call. It tests three optimization
levels with and without unwind tables. The worker and Rust suites exercise
LoongArch64 and little-endian PowerPC64 with six C optimization levels,
public and hidden data, and static and PIC Rust with and without GC.
The [virtual call](../verification/link_arch_virtual.py) crosses C++
translation units on all four targets. It uses a static vtable and
a separate dispatch function with public and hidden symbols, with
and without PIC. It needs no C++ runtime.
Each variant runs with and without relaxation. The tests execute all
four linkers' outputs and audit the named images. When an unwind
table does not require the section directory, they also test a copy
without that directory.

### Broader instruction checks

The [optional sweeps](../verification/link_arch_sweep.py) use the
same reference executable and run the resulting programs under QEMU.
Each command runs independently from the repository root.

```sh
python3 scripts/test-subreaper.py python3 verification/link_arch_sweep.py "$LEAN_PATH/LinkReferenceMain" --suite layouts
python3 scripts/test-subreaper.py python3 verification/link_arch_sweep.py "$LEAN_PATH/LinkReferenceMain" --suite branches
python3 scripts/test-subreaper.py python3 verification/link_arch_sweep.py "$LEAN_PATH/LinkReferenceMain" --suite isa
python3 scripts/test-subreaper.py python3 verification/link_arch_sweep.py "$LEAN_PATH/LinkReferenceMain" --suite objects
```

The layout sweep needs only the reference linker, Clang and
`qemu-riscv64`. It enumerates instruction sizes, alignment and shared
GOT storage independently of Lean. For each of 160 feasible combinations
of symbol values and branch bounds it checks both orders of the
relocation groups, including cases where several layouts tie.
It then enumerates three adjustable tails on opposite sides of a
cross-input transfer. For all four control fields, in both directions,
it checks 88 minimum-size links and 24 infeasible placements.

The [branch sweep](../verification/link_arch_large.py) needs Clang
and QEMU for AArch64 and RV64. It places six AArch64 tests over a
megabyte from either end of the same contribution, then checks their
return paths, flags, operands and destinations. A second program
executes an RV64 call and a backward tail jump across a megabyte of
instructions. Both programs run with and without relaxation and pass
through the canonical, named and stripped checks. A third program
jumps in both directions to untyped RV64 labels with a live scratch
register and a fixed branch across an otherwise usable relay site.

The other sweeps compare all four linkers. The ISA sweep mixes Clang
and GNU assembler inputs from 15 RV64 ISA strings, reads each pair
with GNU readelf and compares the expected version union with Lean's
output. The [four-object sweep](../verification/link_arch_objects.py)
varies assembly tools, input order, relaxation, GC, alignment and a
direct or GOT-based load spanning a call. It runs 240 cases on each
of AArch64 and RV64 by default. Every link is checked before and
after stripping with LLVM and GNU tools. Use
`--suite objects --arch riscv64 --start 12 --count 1` to repeat a case.
These sweeps use Clang and llvm-strip 22, LLD 23 and GNU cross
binutils 2.44, including `--strip-section-headers`.

## Shared construction

[Arch](../verification/LinkReferenceArch.lean) uses the ELF reader with
an explicit machine, the same section and symbol checks as the x86-64
reference, and the shared winner selection, COMMON allocation and GC.
[Archive search](../verification/LinkReferenceArchArchive.lean) uses
the same index and member checks, ordered groups, whole-archive mode
and extraction policies. Even a lazy member must match the selected
machine. The [selection proof](../verification/LinkReferenceArchArchiveProofs.lean)
relates each successful search to the exact sequence of extracted bytes
used by the backend. For each RELA row it retains the original instruction, operand and signed
addend. A dependency edge keeps the target live before placement. Only
bytes outside the relocation spans become literals. The backend computes
the instruction fields at final addresses. The common writer checks
bounds and disjointness, then emits the directory, literals and fields.

The [literal reader](../verification/LinkReferenceArchLiterals.lean)
uses one constant field per group of eight untouched bytes in
sections longer than eight bytes. Smaller sections keep the individual
bytes expected for script directives such as QUAD. Partial groups and
groups around relocations also keep individual bytes, including the
other half of a relocated PowerPC64 instruction. The [proofs](../verification/LinkReferenceArchLiteralProofs.lean)
show exact coverage of the gaps, preservation of all 64 bits through
signed addends, and recovery of the input bytes from the final ELF.
The RV64 scanner can also read a single byte inside a packed field.
The [tests](../verification/link_arch_literals.py) straddle two groups
with an unaligned pointer and damage bytes on either side.

[The field proofs](../verification/LinkReferenceArchProofs.lean)
show that successful construction preserves the ELF machine and flags
and writes each live byte, halfword and 32-bit instruction that fits.
[Materialization](../verification/LinkReferenceArchOutput.lean) checks
that installing the encodings preserves placement and carries every
requested write into the live plan.

[The loader proof](../verification/LinkReferenceArchLoad.lean)
covers the executable operation used by the CLI, a successful
`--check` and either audit mode. It proves the ELF machine and flags,
an aligned entry inside a file-backed executable load, and the
correspondence between each live field's file offset and its bytes in
memory. A zero-fill byte has no file offset and loads as zero. A
successful construction also passes the canonical checker. This uses
the same machine-parameterized ELF and script proofs as x86-64.

## Checking independent placements

[Placement recovery](../verification/LinkReferenceArchInfer.lean)
starts with the entry address. In a named audit it can also use symbols
and unambiguous section headers. It follows address-bearing fields,
including page pairs, calls, branches and absolute pointers. A stripped
audit reads no section directory or symbols. It can fail if a contribution
has no recoverable address, for example when GC is disabled and a section
is never referenced. A stripped audit checks loaded code and data. Symbol
publication requires the named audit.

GNU strip can leave an empty RV64 load at the first page boundary
after the end of the file when removing the section headers. The static
[audit proof](../verification/LinkReferenceArchLoad.lean) shows that
without an [over-aligned BSS reservation](link-reference.md#packed-layout)
in that load, both sizes must be zero and the offset must equal that
boundary. Removing such a header preserves every file translation and
loaded byte. The [tests](../verification/link_arch_empty.py) exercise
both machines, including rejection of missing file bytes, unclaimed
BSS, wrong offsets, permissions and virtual addresses.

The [audit](../verification/LinkReferenceArchAudit.lean) only tries
shortened RISC-V instructions at eligible input sites. It accepts a
longer encoding even if a shorter one would fit, and allows different
orders of complete NOPs in ALIGN padding. For distant AArch64 branches
it recognizes executable x16 literal-load and ADRP/ADD veneers. It
also checks a single unconditional B island outside the input
contributions when the destination is already known. An ordinary
tail-calling function must remain discoverable as a function. At an
unresolved weak CALL26 it accepts both BL to the next instruction and
a NOP. The latter preserves LR. This is an ABI fallthrough check, with
no claim that the two forms produce identical register state.
The external static GOT may be read-only or writable and use a
different slot order. The checker reconstructs the slots from the
references and validates all pointers.

The [audit proof](../verification/LinkReferenceArchAuditProofs.lean)
requires the ELF machine, ABI flags, entry alignment and static mapping
contract. It relates every re-encoded write to bytes read from the
candidate's PT_LOAD segments. It also proves agreement with a fresh
full write at the recovered addresses and encoding choices. Discovery
can reject unfamiliar optimizations or ambiguous layouts. Validation
is independent of how the candidate placement was found.

### Programs from other linkers

The [program tests](../verification/link_arch_programs.py) link the same
objects with the reference, Bald and LLD, audit each file, run it and then
damage it. Each damaged file must be rejected for the expected reason.
They cover calls and veneers in both directions, address pairs, ADR
relaxation, GOT slots, branch protection and RV64 code with and without
compression and relaxation.

The [edit tests](../verification/link_arch_edits.py) check files that Bald
patched in place. Each must match its current inputs, and the file it
replaced must fail. They also check the spare program headers and code
space that Bald leaves for edits. The audit does not require these, since
other linkers have no such rule.

- **Startup code.** `.init` and `.fini` are accepted on every machine and
  kept by GC. Their fragments must stay in input order without gaps.
- **Property notes.** AArch64 objects can carry `FEATURE_1_AND` with the BTI,
  PAC and GCS bits. The output must keep only the bits that every input
  has. The same type number means something else on x86-64, so the
  [reader](../verification/LinkProperty.lean) records the machine with it.
  The [proofs](../verification/LinkReferenceArchPropertyProofs.lean) cover
  the audited note.
- **Fallthrough.** Without a script, code at the end of an output section
  has no neighbor to fall into, so no guard branch is demanded there.

The audit accepts some differences that do no harm: the name of a veneer
symbol, bytes in padding that nothing reaches, GOT slots left over after
relaxation, and the size of `PT_GNU_RELRO` in a static program with no
loader to apply it.

## Script values after instruction layout

[Script resolution](../verification/LinkReferenceArchScript.lean) reserves
names before searching archives. A veneer can grow an output section,
a RISC-V edit can shrink it, and direct addressing can eliminate the GOT.
The linker replays the script on those sizes, including generated data
commands. If an assignment changes, it rebuilds from the original inputs
with the new values. It rejects a repeated state or a change in the
selected inputs. An audit uses the observed instruction widths and ELF
header sizes, so an unshortened external call can be valid even when
the reference producer would shorten it.

The [proofs](../verification/LinkReferenceArchScriptProofs.lean)
connect a stable replay to the resolver, the actual ELF symbol rows
and the private input containing each generated word. They also tie
the replay used for an audit to the layout that passed its load checks.
The [tests](../verification/link_arch_script_relax.py) cover the end of
code, a moved input symbol, generated sizes, final-size assertions and
a script whose result would alternately remove and restore an RV64 LUI.

## Static global offset table

[The shared table](../verification/LinkReferenceArchGot.lean) allocates
an eight-byte read-only slot on first live use of each key, after
archive selection and GC. No dynamic loader is required. The slots
are ordinary ABS64 fields, so they follow any later change to a
symbol value. The [GOT proofs](../verification/LinkReferenceArchGotProofs.lean)
show that the planned keys are exactly the requested keys without
duplicates, and that a successful address lookup identifies the
eight bytes containing the final symbol value or zero for an
unresolved weak reference.

The instruction forms use a symbol and zero addend. AArch64 uses
ADR_GOT_PAGE with LD64_GOT_LO12_NC, LD64_GOTPAGE_LO15, or a literal
GOT_LD_PREL19. RISC-V uses GOT_HI20 with anchored PCREL_LO12_I/S.
The tests include Clang PIC and a script that puts two adjacent
slots on opposite sides of a page boundary.

When a reference needs `_GLOBAL_OFFSET_TABLE_`, the resolver supplies
a local object at the table base before archive search. An explicit
definition takes precedence. The synthetic table starts with a reserved
zero word in this case. AArch64 MOVW_GOTOFF_G0 through G3 and
LD64_GOTOFF_LO15 use the byte displacement of the slot from that base.
GOTREL32 and GOTREL64 instead measure the symbol plus its addend from
the base, even when no slot is needed. GOTREL32 is signed.

The [table proofs](../verification/LinkReferenceAArch64GotProofs.lean)
recover both data widths and the pointer reached by an offset load from
the actual file. The [tests](../verification/link_arch_gotoff.py) check
the GNU mode of Bald and GNU ld when available. Both can use a writable
GOT and a different order of slots.

## Relative pointer tables

AArch64 PREL32 and RV64 32_PCREL share a signed 32-bit field with
PLT32 on both targets. A defined PLT32 target in a static executable
is the function itself. For an unresolved weak PLT32, the reference,
LLD and Bald in LLD mode use the field address on both targets.
The [signed word](../verification/LinkReferenceArchLoad.lean) then
contains just the addend, even in a table above 4 GiB. Bald in GNU
mode uses the field address on AArch64 and zero on RV64. The
[audit proof](../verification/LinkReferenceArchAuditProofs.lean) limits
the RV64 alternative to the exact signed displacement of an unresolved
weak PLT32. A plain 32_PCREL word still uses zero for a missing weak
definition. Out-of-range offsets fail in either form.

AArch64 GOTPCREL32 and RV64 GOT32_PCREL use the same check with the
address of the GOT slot.
The addend applies to the slot address, even during code relaxation.
The [readback proof](../verification/LinkReferenceArchLoad.lean)
recovers the exact target plus addend from the signed word and its
mapped address. The [table tests](../verification/link_arch_tables.py)
call functions through the words, including a GOT lookup linked to
a compressed tail call, and check the signed limits.

## AArch64

[The backend](../verification/LinkReferenceAArch64.lean) handles
CALL26, JUMP26, ADR_PREL_LO21, both ADR_PREL_PG_HI21 variants,
ADD_ABS_LO12_NC and unsigned-offset LDST8/16/32/64/128_ABS_LO12_NC.
It checks the integer or SIMD transfer size. ADRP takes the page of
the symbol **after** adding the addend.
[Additional fields](../verification/LinkReferenceAArch64Extra.lean)
include literal loads, TSTBR14, CONDBR19, MOVW_UABS, MOVW_SABS,
MOVW_PREL and 16-, 32- and 64-bit ABS and PREL data. The checked
signed move forms choose MOVN for negative values.

Both NONE codes (0 and 256) can keep a referenced section alive under
GC without writing a field.
[PATCHINST](../verification/LinkReferenceAArch64Patch.lean) can replace
an instruction, including a CALL26. It must come after any other
relocation at that offset. Every resolved replacement needs an absolute
symbol and an unsigned 32-bit result after adding the signed addend.
The last resolved replacement wins. An undefined weak symbol or the
null symbol leaves the preceding result intact. Original references
still participate in archive selection and GC. Only surviving fields
can request slots, form pairs or trigger veneers.

The [proofs](../verification/LinkReferenceAArch64PatchProofs.lean) cover
resolution order, validation of superseded expressions and the aligned
word in the final image with or without relaxation. The
[tests](../verification/link_arch_patch.py) include script assignments,
a suppressed GOT pair and a patched call. They compare the call with
LLD when it supports PATCHINST. Native Bald currently rejects type 316.

[Pair relaxation](../verification/LinkReferenceAArch64Relax.lean)
is enabled by default. A matched ADRP/LDR can become ADRP/ADD to
a defined symbol. Only remaining indirect uses reserve GOT slots.
If the direct plan cannot reach the symbol or satisfy the placement
contract, the original indirect plan is retried. An adjacent ADRP/ADD
within signed 21-bit byte range of the second instruction can become
NOP/ADR. Both transformations require the same register throughout,
matching symbol and addend, and no separate label or incoming reference
to the second instruction. Use `--no-relax` to keep the original pairs.
The [pair proofs](../verification/LinkReferenceAArch64RelaxProofs.lean)
recover the destination register and address of each shortened pair
and check branch targets even when the GOT changes the layout.
The [full pair proofs](../verification/LinkReferenceAArch64AddressProofs.lean)
read the ADRP and its ADD or scaled load/store from the final file.
For a checked high and a low using the same symbol and addend, they
recover the full byte address and the unchanged register fields. They
also cover full direct pairs left after the GOT optimization.

The [branch theorem](../verification/LinkReferenceAArch64Output.lean)
starts with successful backend relocation and image construction.
It reads the output opcode and displacement at each surviving CALL26 or
JUMP26 and proves that the destination is correct, including the
instructions and 64-bit target of any veneer. It also covers the
unresolved weak CALL26 fallthrough case. Its scope starts with the
selected relocations and ends with the loaded instruction fields.
It makes no assumption about the CPU executing them.

An out-of-range BL or B gets an eight-byte-aligned veneer at the end of
its caller's contribution. The veneer loads the absolute target into x16
and branches through it, preserving LR. Calls and jumps with the same
symbol and addend in one contribution share a body. Placement repeats
when growth puts another branch out of range. Each pass removes all
newly extended branches from the worklist. The
[placement proofs](../verification/LinkReferenceAArch64Veneers.lean)
show that reusing a body leaves the job unchanged, and that every
branch still distant at the final placement has a veneer. A caller
unable to reach its own veneer fails. Unresolved weak jumps and same-section veneers to
non-function symbols are unsupported. The forward and backward tests
request 256 MiB alignment on a code contribution to force veneers
without creating large files. The
[scripted tests](../verification/link_arch_veneers.py) also cover
branches moving into and out of direct range after other callers grow.
The checker replays the script with the original contribution sizes
or with the caller's contiguous literal veneers included. It checks
the path in the file even if a direct branch would also fit.

### Returning past ordinary veneers

A BL in the last word of an input can return to the first word of the
next one. Inserting a literal veneer there would send the return back
through the callee. The [planner](../verification/LinkReferenceAArch64Return.lean)
uses the packed order, including script reordering. At an adjacent pair
of executable contributions it guards the veneers on both sides unless
the first input ends with an unconditional JUMP26. This works by default
with either setting of `--relax`. Each guard branches over one body.

A new four-byte alignment gap before the caller gets a NOP. If the guard
chain ends in natural alignment padding before the next contribution in
the same executable load, the linker writes a NOP for four bytes or a
single in-range B across a larger gap. The layout must remain unchanged.
The [proofs](../verification/LinkReferenceAArch64ReturnProofs.lean)
cover guard selection, gap endpoints and the instruction in the ELF.
The [transfer proof](../verification/LinkReferenceAArch64Conditional.lean)
reads the guard around each selected indirect body for a protected B or BL.

The [tests](../verification/link_arch_returns.py) return across two bodies,
aligned continuations and separate executable output sections. They check
that the audit also accepts a linker placing its veneer after the continuation,
and rejects a veneer entered directly at the return address.

Even an input without branches can move when an earlier caller grows.
The planner saves the original fallthrough pairs before reserving space
at either end. It checks each pair after the last retry. The two inputs
must still touch or have a bridge across the new alignment gap. A new
output section uses the maximum alignment of its inputs. The bridge
must stay within one executable load and fit the signed B range. To
preserve live registers, the linker rejects a longer transfer here.

The [continuation tests](../verification/link_arch_continuations.py)
exercise a displaced input after a BL, a tail jump and a leading
test-bit island. They also check that a damaged bridge fails both
audits and an unreachable continuation prevents publication.

### Conditional range extension

By default TSTBR14 and CONDBR19 must reach their targets directly.
[AAELF64](https://github.com/ARM-software/abi-aa/blob/main/aaelf64/aaelf64.rst#call-and-jump-relocations)
limits linker-generated veneers to specific relocation types. The
reference offers an explicit `--extend-branches` extension for TBZ,
TBNZ, CBZ, CBNZ and conditional branches. It works with either setting
of `--relax`. Supply the same option to the checker and auditor.

The [planner](../verification/LinkReferenceAArch64Islands.lean) keeps
the original condition and registers and can redirect several branches
to one B instruction near the caller. This path preserves all registers
and flags. Beyond B range, the extension permits the literal IP0 sequence
only for a function symbol with zero addend. Use the option only where
such transfers can clobber x16. The short instruction must reach the
island and the island must reach its target at final placement. Each
appended body, including ordinary veneers in this mode, gets a branch
around it so a fallthrough path skips the padding, code and literal.

A leading reservation or a literal veneer can raise a caller's
alignment to eight. When that leaves one instruction between two
executable contributions, the linker fills the gap with an AArch64
NOP. It checks that all addresses and file positions stay unchanged.
The auditor accounts for the NOP when recovering scripted addresses
and validates the instruction even in a stripped file.

If growth pushes an island's B out of range, the planner starts again
from the original sizes. All users of that body in the same contribution
switch together. Each retry removes at least one possible B destination.
Other branches can still use a register-preserving B. The
[placement proof](../verification/LinkReferenceAArch64Veneers.lean)
checks each remaining B at the final addresses.

If the short instruction cannot reach its assigned body after the
caller, the [planner](../verification/LinkReferenceAArch64Prefix.lean)
reserves space before that contribution and retries. The guard at the
start of this space jumps to the original first instruction. Several
branches can share a body at either end. The two ends may have separate
bodies for the same target. The planner packs leading bodies backwards
from the original first instruction, giving priority to the branches
with the least reach remaining. A guarded B takes eight bytes. A guarded
literal veneer takes 24. Both leave an aligned boundary for the next body.

Moving the entire contribution by a multiple of its alignment preserves
internal distances, including those encoded without relocations. If a
test reaches neither end, the [dispatcher](../verification/LinkReferenceAArch64Dispatch.lean)
uses a B from the original site to a copy of the test in the leading
reservation. A taken test reaches a private guarded island. The B after
the test returns to the next original instruction. Neither B writes LR,
changes flags or needs a scratch register. The original contribution
stays contiguous. Both B instructions must fit their signed 26-bit
word displacements.

When a dispatch branch would overflow, a [local reservation](../verification/LinkReferenceAArch64Interior.lean)
can put the island immediately before the original test. It is also
preferred when it saves space over a two-way dispatch. A guard skips
the reservation on fallthrough. With this cut the test stays within
20 bytes of the target instruction even hundreds of MiB into the section.

A fixed branch, ADR or literal load across the test can block that
cut. The planner collects the intervals where insertion would separate
the endpoints. It also accounts for relocation fields, fixed addends
and frames. It walks these intervals from right to left to find an
earlier eight-byte boundary in range. Both ends of each fixed reference
must stay inside the input and on the same side of the cut. Unknown
ADRP consumers prevent insertion. A cut must keep earlier islands
together with their callers. The original dispatcher remains available
when its branches fit.

The [proofs and sparse regressions](../verification/LinkReferenceInteriorProofs.lean)
cover both local placements. They exercise the planner and encoder
with 128 MiB through 256 GiB on each side of a TBNZ without materializing
the unused bytes. A fixed B forces the test to the last reachable
backward instruction at −32,768 bytes. The checks cover the guard, IP0
sequence and pointer relocation and reject a further crossing edge.

The [proofs](../verification/LinkReferenceAArch64PrefixProofs.lean)
cover the retry candidates, preservation of all relocation rows during
sorting, body extents, original offsets and bytes, and the entry guard
in the ELF. The [long input tests](../verification/link_arch_leading.py)
exercise fallthrough from a preceding contribution, sharing, the last
reachable slot, and both outcomes of tests beyond the reach of either
end. The [dispatch proofs](../verification/LinkReferenceAArch64DispatchProofs.lean)
show that the original condition, registers and target survive the move
and read both additional branch destinations from the ELF.

The [proofs](../verification/LinkReferenceAArch64Conditional.lean) read
the preserved fields, taken path and guard displacement from the ELF
under both backends. The [tests](../verification/link_arch_islands.py)
execute forward, backward and fallthrough paths, check scripted sizes
and damage each part of the transfer in named and stripped images.

## RISC-V

[The RV64 backend](../verification/LinkReferenceRiscV.lean) takes
little-endian soft-, single-, double- or quad-float ABI inputs. The
float ABI and TSO flag must agree across selected files. The output
takes the union of their RVC bits. An unextracted archive member
does not contribute flags. Instructions may start at halfword
addresses in a compressed image.

[File attributes](../verification/LinkReferenceRiscVAttributes.lean)
are checked after archive selection. Stack alignment must agree
(default 16 bytes). A6C and A7 atomics cannot be combined. A file
with unknown x3 usage can mix with global-pointer or shadow-stack
code. Other nonzero uses must match. Even with `--relax-gp`, every
selected file must allow x3 as gp (usage 0 or 1) before either
the producer or the auditor can use gp-relative instructions.
The [proofs](../verification/LinkReferenceRiscVAttributeProofs.lean)
relate that choice to every selected file. The
[tests](../verification/link_arch_attributes.py) also check archive
extraction, optional and mandatory tags and malformed extents.
The [ISA parser](../verification/LinkReferenceRiscVExtensions.lean)
requires an explicitly versioned RV64I base. It handles compact
single-letter sequences and underscores, including extension names
containing digits. The [merge](../verification/LinkReferenceRiscVMetadata.lean)
takes the highest major/minor pair for each name and writes standard
single letters, Z groups, supervisor extensions and vendor extensions
in canonical order. It preserves explicit ABI tags, takes the union of
unaligned access requirements and retains the newest recognized
privileged specification. Unknown optional tags do not propagate.

The writer places `.riscv.attributes` outside all LOADs, between file
data and the aligned symbol table. Automatic layouts include a
read-only PT_RISCV_ATTRIBUTES header. Explicit PHDRS retain the
declared header count. The [proofs](../verification/LinkReferenceRiscVMetadataProofs.lean)
connect selected objects to the decoded union and read the section,
program header and bytes back from the executable. A named audit
checks the required extensions and ABI values, allowing extra implied
extensions and either common segment memory size. A stripped audit
does not depend on the section directory. The
[tests](../verification/link_arch_metadata.py) include mixed compiler
ISAs, reordered records, archive extraction and metadata corruption.

[Local ISA selection](../verification/LinkReferenceRiscVIsa.lean)
uses the latest local `$xrv64…` mapping at the original offset. A
mapping without C or Zca disables compressed edits in that region.
A later mapping can restore compression if the file permits it.
The proof identifies the controlling markers independently of symbol
table order. When the assembler emits no ISA mapping, the file flag
applies.

[Instruction fields](../verification/LinkReferenceRiscVFields.lean)
cover BRANCH, JAL, CALL, CALL_PLT, RVC_BRANCH, RVC_JUMP, RVC_LUI,
HI20 and LO12_I/S. A PCREL_LO12_I/S names the symbol at the final
PCREL_HI20 site. Each user takes its low bits from the displacement
of that AUIPC, even when intervening calls have changed size. A RELAX
hint must immediately follow a supported relocation at the same offset
with zero symbol and addend. Calls without a hint keep AUIPC/JALR.

For a missing weak function, a call or direct branch uses the place
plus the addend, as in LLD. A pointer to that function still uses
zero plus the addend. A hinted absolute LUI group can drop the high
instruction when its matching lows can use x0 and the signed addend.
The [proofs](../verification/LinkReferenceRiscVOutput.lean)
separate these two results and show that a definition restores the
usual symbol address. The audit also checks GNU ld’s absolute jump
and its AUIPC followed by JALR through x0, including the original
registers and signed low addend. A program must guard the call if it
expects to continue when the function is absent. The
[tests](../verification/link_arch_weak.py) run such a guard compiled
from C, with and without a definition and with both relaxation modes.

[GOT load relaxation](../verification/LinkReferenceRiscVGot.lean)
recognizes an adjacent AUIPC/LD pair with both RELAX hints, one
anchored user, the same register throughout and no alternate entry
to the load. A relative address can use AUIPC/ADDI. A signed 12-bit
absolute address or an unresolved weak reference can use ADDI from
x0, or C.LI for a signed six-bit value when compression is permitted.
A remaining indirect user or GOT32_PCREL word keeps its slot.
The linker considers each eligible pair independently. Each choice
of direct loads gets its own table and its own instruction search.
At equal total size, it prefers more direct loads. The
[size bound](../verification/LinkReferenceRiscVLoadBound.lean) reserves
one slot per key still needed if every undecided load becomes direct.
Keeping an undecided load cannot reduce that count. For each field
it takes the larger possible saving between the original and
all-direct forms. The [instruction proof](../verification/LinkReferenceRiscVSavingProofs.lean)
bounds the sum even with mixed choices, shortened calls, compressed
immediates and ALIGN. When a complete plan attains this bound with
every eligible load converted, no other subset can improve it.

RV64 and LoongArch64 share a [range check](../verification/LinkReferenceGotReach.lean)
for direct loads. They bound addresses twice, once with a table
of variable size and once without the table. They drop a bypass
only when both intervals miss the range of a direct address sequence.
The [proofs](../verification/LinkReferenceGotReachProofs.lean) include
the rounding of AUIPC and PCALAU12I. With section GC, the linker
first checks that the same contributions survive in the same order
with an empty table and, when possible, with no table at all. Adding
slot edges can only increase reachability. If either check fails, the
linker keeps all candidates. Potential gp and x0 loads, nonzero
addends and size-dependent scripts also go to the full encoder. On
RV64 the compiler shares the symbol index across each scan for
matching low relocations and alternate entries.

The [proofs](../verification/LinkReferenceRiscVGotProofs.lean)
check pair eligibility, solver selection and the original calls
after the GOT changes. The [base proofs](../verification/LinkReferenceRiscVBaseProofs.lean)
also read the destination register and signed immediate of C.LI.
The [tests](../verification/link_arch_rvgot.py) cover signed limits,
a mixed direct and distant link, alignment, shared slots and
external images with both forms of address load.

The data fields include 32, 64 and 32_PCREL. The
[arithmetic evaluator](../verification/LinkReferenceRiscVData.lean)
applies consecutive ADD and SUB operations of the same width in
order, includes SET and six-bit fields and preserves the reserved
byte length of a SET_ULEB128/SUB_ULEB128 pair. All operands supply
GC edges. Unrelated writes that overlap a field are rejected.

[Relaxation](../verification/LinkReferenceRiscVRelax.lean) tries JAL
with the original JALR destination register. With RVC, a tail call or
hinted JAL to x0 can use C.J. A hinted LUI can use C.LUI if the upper
immediate fits and the destination is neither x0 nor sp. Each pass
recomputes ALIGN padding in input offset order, section sizes, symbol
values and sizes, section-relative addends, literal and relocation
offsets and final placement from original coordinates. Labels or address
references into an instruction prevent its deletion.

The [instruction search](../verification/LinkReferenceRiscVOptimize.lean)
considers every combination of eligible widths, including unmodified
instructions and intermediate forms such as a four-byte JAL for a
tail call. Each trial must encode every field and reach a
[fixed point](../verification/LinkReferenceRiscVProgress.lean) at
the resulting addresses. Neither the original widths nor the
shortest widths need to give a valid link. At equal size, within one
choice of GOT loads, it prefers removing more instruction bytes.

The [optimality proof](../verification/LinkReferenceRiscVSelection.lean)
compares the result with every feasible combination of load and width
choices for the same input plan. The measure is the sum of the sizes
of live contributions, including ALIGN padding and the rebuilt GOT.
Section order, gaps between contributions, ELF tables and the search
for script symbol values are outside this measure.

The [search](../verification/LinkReferenceRelaxSearch.lean) keeps the
best complete layout and skips branches that cannot beat it. The
[alignment proof](../verification/LinkReferenceRiscVBound.lean)
shows that using the shortest remaining instructions gives an upper
bound on savings even when rounding requires more NOPs. The checked
load allocator starts at 0x400000 even for a script without a
declared file header. A live section address without an addend
cannot use x0 or C.LUI. Possible gp bases still require range checks.
For a jump inside one contribution the base cancels.
The producer bounds movement inside each input by all hinted field
widths plus ALIGN reservations. For cross-input jumps and absolute
destinations, it packs the current GOT configuration at both unchanged
sizes and sizes reduced by those bounds. Both placements use the
same section order and alignments. This applies to automatic layouts
and to scripts using plain selectors and constant addresses and
assignments. Both endpoint placements must satisfy the script.
A computed address that depends on section size can be much closer
at intermediate widths, so those scripts keep all cross-input
choices. The linker shares the bounds across
the relocation scan and drops a short form only when the entire
displacement interval misses the signed range. The [proofs](../verification/LinkReferenceRiscVFastProofs.lean)
cover monotonic packing within a group, constant assignments to
the location counter and the signed endpoint checks. The [range tests](../verification/link_arch_optimize.py)
exercise 64 distant transfers in each direction, fixed and computed
script addresses, absolute targets and both endpoints of C.J reach.

A BRANCH, JAL, C.BEQZ, C.BNEZ or C.J to another input or an
absolute address can also constrain edits **before** the transfer.
The [width search](../verification/LinkReferenceRiscVOptimize.lean)
bounds the possible instruction offsets after each partial assignment.
It recomputes ALIGN twice, first with all remaining edits and then
without them. If neither endpoint nor any offset between them can
reach the target, the whole subtree is infeasible. This test works
before the first successful link and in the whole-layout search.

A positive minimum offset also caps the total possible saving in
the preceding bytes. For example, with the target 4094 bytes ahead
of a fixed B-type branch, moving the branch back by even two bytes
would put it out of range. When the remaining choices save only whole
words and there is no preceding ALIGN, the search rounds the unused
budget down to a multiple of four. It preserves any halfwords already
saved. A backward branch can impose a minimum saving. The search
rejects a subtree if that minimum exceeds the total still possible.

The [proofs](../verification/LinkReferenceRiscVBound.lean) cover both
offset bounds, rounding and the saving limit, including edits outside
the constrained prefix. Each success checks the placement estimates
for the source base and destination. The [encoding proof](../verification/LinkReferenceRiscVWindowProofs.lean)
derives the permitted offsets from those estimates and the actual
instruction fields. The tests pin a branch between both signed limits
after 64 tail calls and distinguish 128 bytes of attainable call
savings from an impossible 130. They check each control field at its
last reachable halfword and move the destination itself. The worst
case remains exponential.

The [tests](../verification/link_arch_global.py) compare the results with
independent enumeration, including simultaneous edits, mixed GOT
references, fixed branches and reversed relocation groups. In one
case 22 bytes of instructions need an eight-byte slot. A 24-byte
sequence removes the slot and wins by six bytes.

### Choosing a search policy

The default `--relax` retains the exact width and GOT objective above.
For large RV64 inputs, [`--relax-fast`](../verification/LinkReferenceRiscVFast.lean)
widens all invalid instructions together. Each retry gives back at
least one byte of optional savings. The [fixed point proof](../verification/LinkReferenceRiscVFastProofs.lean)
uses that measure even when ALIGN grows. If a fixed branch still
fails, the linker uses its displacement bounds to try one joint
assignment. At each site it chooses the shortest form whose prefix
can still meet the bounds. This can recover an intermediate layout
when neither endpoint works. The [proof](../verification/LinkReferenceRiscVFastProofs.lean)
shows that the assignment uses only eligible widths and respects
every offset interval. The fallback tries individual edits from the
original widths and skips assignments outside those intervals.

The linker tries all GOT bypasses first and, on failure, admits them one
at a time. Every accepted assignment passes the usual encoder. This bounds
width and GOT search polynomially, but can miss a smaller or even the
only feasible assignment. Branch extension and script iteration are
separate. Retry with the default policy when necessary.

For small RV64 links, [`--optimize-layout`](../verification/LinkReferenceRiscVLayout.lean)
minimizes the page-rounded file extent of the loads, then their
file-backed byte count including internal padding. Equal costs keep
the first plan. It compares permutations of eligible `.data.*`,
`.rodata.*` and separately named `.text.*` functions within their
permission class. It requires explicit function entries and terminal
transfers and keeps script order fixed. A raw AUIPC, an undecodable
instruction stream or an unrelocated branch leaving its contribution
keeps the original order. Reordering must also preserve adjacent
fallthrough paths. With `--extend-branches` the search compares direct,
inline and guarded routes, including register-preserving relays.
Each candidate rebuilds the GOT and searches all eligible widths.
The [inner proof](../verification/LinkReferenceRiscVLayoutProofs.lean)
covers a fixed placement and route. The [outer proof](../verification/LinkReferenceRiscVOrderProofs.lean)
shows that any eligible section order and generated route that links
bounds the cost of the selected, checked plan. The search is factorial
in movable sections and exponential in route and relaxation choices.
It is incompatible with `--relax-fast`.
The [placement tests](../verification/link_arch_layout_search.py)
enumerate 24 orders independently and check a one-page saving, a
branch expansion avoided by moving the target, and two cases where
reordering would break an instruction or its fallthrough path.

### Address relaxation

[Base relaxation](../verification/LinkReferenceRiscVBase.lean)
can remove a hinted LUI or AUIPC when all its low users can use x0 and
a signed 12-bit displacement. With `--relax-gp`, the linker also tries
gp-relative addressing. This option assumes that the program reserves
gp and initializes it to a live definition of `__global_pointer$`.
Use an unrelaxable sequence for that initialization. The default is
`--no-relax-gp`. The linker does not invent a gp value.

A straight-line group needs matching hinted integer loads, stores, ADDI or ADDIW
and a final use that overwrites the high register. A store cannot
use the high value as its data. All anchored PC-relative lows must
participate. Stack saves (SW, SD, C.SWSP or C.SDSP) may separate the
fields if the base is sp and neither operand reads the high register.
[Integer additions, subtractions and moves](../verification/LinkReferenceRiscVArithmetic.lean)
may also intervene if they neither read nor overwrite the high register
and leave gp intact. The auditor locates the first rebased low past these
unchanged instructions. The entry point, a function definition or an
incoming reference into a low or an intervening instruction prevents rebasing. Such
a path could enter with its own register value. The
[group proof](../verification/LinkReferenceRiscVBaseProofs.lean)
checks the operands of these instructions and excludes incoming references to each low.
A checked SET/SUB pair that advances the CFA program in read-only
`.eh_frame` measures the distance between labels. The linker updates that
distance as instructions shrink. FDE ranges and analogous pairs in
ordinary data still count as incoming references. The linker also checks
direct branches and jumps encoded without relocations. It cannot recover
arbitrary indirect control flow.
Out-of-range groups can regain C.LUI or the full
upper instruction as placement changes. The
[effective address proof](../verification/LinkReferenceRiscVBaseProofs.lean)
reads each rebased instruction from the final ELF, proves that the opcode
and data registers are preserved and recovers the target address modulo
2⁶⁴ from the new base and signed immediate.

GCC can also hoist a missing weak function's LUI into a saved register
before a loop. The [control-flow check](../verification/LinkReferenceRiscVFlow.lean)
traces both arms of each local conditional branch until the register is
restored from the stack. The low ADDI may run repeatedly. Its incoming
edges must come from within the checked region. An entry from elsewhere,
a use of the register outside a matching low or an unknown exit keeps
the upper instruction. The [proofs](../verification/LinkReferenceRiscVFlowProofs.lean)
cover successors, fallthrough, incoming edges, load operands and the
matching low instructions. The [tests](../verification/link_arch_schedule.py)
exercise the loop and independent arithmetic with both instruction widths.

A [fixed transfer](../verification/LinkReferenceRiscVImplicit.lean)
without a relocation keeps the original distance between its endpoints.
For example, Clang can invert a condition over a hinted four-byte JAL.
Shortening that jump would skip the first instruction after it. The
solver excludes edits crossed by a fixed transfer and checks the final
displacements after ALIGN. An unpaired AUIPC or an undecodable instruction
boundary prevents shortening the contribution. The
[proof](../verification/LinkReferenceRiscVProgress.lean) relates each
checked displacement to the moved target. The
[tests](../verification/link_arch_implicit.py) cover forward and backward
transfers, alternate entries and damaged named and stripped images.

Use `--no-relax` to disable optional RISC-V edits. Mandatory ALIGN rows
are still processed. The padding must contain complete 32-bit or
compressed NOPs. The final byte count aligns the following instruction
and never exceeds the original reservation. If the reservation
cannot accommodate the proposed width changes, the search discards
that assignment. For example, a tail call may need to keep JAL or
AUIPC/JALR for an ALIGN elsewhere in the section. An audit checks the
observed widths and does not retry with different instructions.

The [offset search](../verification/LinkReferenceArchOffsets.lean)
recovers a contribution even when its first visible label moves. It
uses the observed widths and mandatory padding before the entry, a
symbol or a target reached by a branch or GOT pointer. The
[search proofs](../verification/LinkReferenceArchOffsetProofs.lean)
show that every aligned base consistent with those widths is in the
search range. The maximum number of bytes that can be removed before
the label, plus one, bounds the number of probes. This does not imply
uniqueness. The [tests](../verification/link_arch_offsets.py) place
both the entry and a callee after ALIGN and relaxable calls, and
check named and stripped images.

[The call image proof](../verification/LinkReferenceRiscVOutput.lean)
relates every selected CALL or CALL_PLT to the final remapped site.
It reads the C.J, JAL or AUIPC/JALR fields from the actual file and
proves that they encode the destination and preserve the link register. The
[address pair proofs](../verification/LinkReferenceRiscVAddressProofs.lean)
identify the live AUIPC named by each unrebased PC-relative low. They
decode both final instruction words to recover the address of the
symbol or GOT slot, including the split store immediate.
[The field proofs](../verification/LinkReferenceRiscVFieldProofs.lean)
recover the discontiguous branch, compressed branch, compressed jump
and store immediates.
The [control-flow proof](../verification/LinkReferenceRiscVControlProofs.lean)
starts at backend selection. It decodes the final BRANCH, JAL,
RVC_BRANCH and RVC_JUMP instructions after GOT changes and all width
and padding edits. It checks the displacement, condition and register
fields, including the x0 requirement when JAL becomes C.J.
[The call proofs](../verification/LinkReferenceRiscVProofs.lean)
recover the displacement of JAL and AUIPC/JALR and relate the shifted
return label to the shortened call. With `qemu-riscv64` on PATH the
tests also run direct, relaxed, unrelaxed, mixed, distant and tail calls,
plus Clang's medlow and medany addressing sequences.

The compiler fixture links a freestanding C caller and callee with a
small assembly entry point on both architectures. An AArch64 script
also puts writable data before code to exercise a negative ADRP page
delta and nonzero low offsets.

### Extending fixed RV64 control transfers

Use `--extend-branches` for the producer and both audits. The default
keeps the input ranges. The [planner](../verification/LinkReferenceRiscVRange.lean)
first tries the normal link, including any permitted shortening.
For a distant C.BEQZ or C.BNEZ it can use a full branch. Otherwise a
conditional test can skip a transfer on the opposite condition. C.J
can become JAL. Beyond JAL range the transfer uses AUIPC and JALR.
Beyond that range it skips an aligned pointer, loads the address
and ends with JALR. A call can use its own link register for the
address. A jump without a link may introduce t1 only for a function
entry with zero addend. The linker rejects transfers for which no
safe form reaches.

The [expansion](../verification/LinkReferenceRiscVExpand.lean)
moves symbol boundaries, section-relative addends and frame fields
with the code. It preserves alignment before rerunning relaxation.
When an unrelocated PC-relative reference could cross the insertion,
a [guarded island](../verification/LinkReferenceRiscVIsland.lean)
at a section edge can keep the original instructions together. The
caller and island offsets follow subsequent width changes. A trailing
island needs no additional alignment padding. The planner prefers it
over a more expensive inline expansion and tries it when even the
shortest possible branch to an aligned prefix would overflow.

For a JAL too far from an interior label to reach directly, the
[relay planner](../verification/LinkReferenceRiscVRelay.lean) can
append a guard and a JAL x0 to each of several intervening live
executable inputs. It advances to the farthest reachable host in
the direction of the target, using each host at most once. Only the
original instruction may write a return address. Host offsets follow
relaxation independently, and the stripped audit recovers each host
from the jump and its original landing offset. The
[tests](../verification/link_arch_rv_relay.py) follow five hops in
both directions and exercise a compact tail on a 512 KiB-aligned
input.

When the target lies in the same input, the planner can insert
a chain of guarded JAL x0 instructions at checked interior cuts.
It tries several boundaries up to 1 MiB minus 4 KiB away, leaving
room for other relays. Each [accepted step](../verification/LinkReferenceRiscVRangeProofs.lean)
reduces the remaining distance by at least 256 KiB after accounting
for the inserted bytes. The [large-section test](../verification/link_arch_large.py)
jumps both ways across a MiB with a live t1 and an unrelocated
branch across the first proposed cut.

An intervening input can start within JAL range but end beyond it.
The planner also samples interior cuts in the reachable part of an
executable input. It checks the source jump after growing the host
and measures progress again at the new addresses. The
[relay tests](../verification/link_arch_rv_relay.py) place two such
inputs at consecutive JAL limits in both directions. A fixed jump
across the first input blocks every interior cut there. A gap without
usable cuts or hosts can still prevent the link.

If neither end fits, the [interior planner](../verification/LinkReferenceRiscVInterior.lean)
tries instruction boundaries around the site, implicit branches and
frame endpoints. It checks the old raw displacements, relocation
extents, section alignment and fixed references before inserting a
guarded transfer. Every layout still passes the complete encoder.
A site with no safe cut or scratch register can still fail.

A transfer inside a fixed unwind range must also use an island. A
different call in the same contribution can grow in place. The planner
moves the island request past that growth and checks the final placement.
The [frame tests](../verification/link_arch_rv_frame_ranges.py) compare
both kinds of frame with the function symbol and check the CFA advance
when the return address moves. The [proofs](../verification/LinkReferenceRiscVRangeProofs.lean)
cover test inversion, registers, continuation offsets, the guarded
branch displacement, fixed frame lengths and reading the far sequence
from the final ELF.
The [tests](../verification/link_arch_rv_range.py) exercise both
directions, both outcomes, mixed relaxation, preserved raw branches,
returning calls and damage to the instructions and pointer.

### Returning across RV64 alignment gaps

After a call returns, execution can continue into the next input.
An untaken test can reach it too. The
[instruction scan](../verification/LinkReferenceRiscVStream.lean)
follows the remaining 16- and 32-bit instructions after the last such
relocation. It skips whole relocated fields and stops at a jump without
a link, including JR and C.JR, or an environment transfer.
The [shared ordering](../verification/LinkReferenceArchFlow.lean)
records adjacent code in packed order, including any script reordering.
The [RV64 planner](../verification/LinkReferenceRiscVReturn.lean)
follows these paths across intermediate inputs. When a branch needs
extension, it also protects adjacent code displaced by that extension.

After choosing widths the linker fills a new two-byte gap with C.NOP
and a four-byte gap with ADDI x0,x0,0. It jumps across a larger gap
using JAL x0. This step consumes existing alignment space outside
the relaxation objective. It requires a reachable successor in the same
executable load and cannot move other inputs or extend a function's
symbol or frame. A script can pin the return point at a specific address.
If shortening leaves a gap outside the natural alignment padding, the
search can keep the wider call. The [proofs](../verification/LinkReferenceRiscVReturnProofs.lean)
cover the original successor, placement and the loaded instruction.
The [tests](../verification/link_arch_rv_returns.py) use both shortening
and growth, execute the continuations and damage each kind of bridge.

## LoongArch64

[The backend](../verification/LinkReferenceLoongArch.lean) accepts
ELF64 object ABI v1 with one common floating-point ABI (soft, single
or double). It links B16, B21 and B26 transfers, CALL30 and CALL36,
PCADDI, PCALA and GOT PC-relative high/low fields, absolute address
sequences and 32/64-bit absolute and PC-relative pointers. ADD and SUB
relocations include six-bit CFA operands and byte through doubleword
differences. GNU and LLVM `zR` frame ranges follow the final code labels.

CALL36 splits a signed displacement at a rounded 256 KiB boundary.
CALL30 uses an unrounded high field and ten low word bits. The
[encoder](../verification/LinkReferenceLoongArchFields.lean) checks
alignment, signed reach, opcodes and the matching JIRL source register.
A hinted call that fits B26 can become B or BL. A PCALAU12I and ADDI.D
pair can become PCADDI, including after bypassing an eligible GOT load.
Deleting a low instruction requires matching hints on both rows, a
single register and no interior entry. Optional changes use the
[shared width search](../verification/LinkReferenceRelaxWidths.lean)
and recompute ALIGN reservations. The producer maximizes the number
of hinted GOT bypasses, trying sites in address order. Each subset
rebuilds the shared slots and runs its own width search. An unreachable
page can keep its indirect load while nearby addresses use PCADDI.

`--no-relax` keeps the input instruction widths while still removing
excess ALIGN NOPs. The [audit](../verification/LinkReferenceLoongArchInfer.lean)
allows a same-width GOT bypass by another linker in either mode. It
checks every final instruction and retained slot. With `--extend-branches`,
a distant B16, B21, B26, CALL30 or CALL36 can reach a guarded stub
at either end of its input or beside the branch. A B preserves
registers within B26 range.
For longer transfers, a call or a jump to a function entry can
construct the 64-bit address in t8 and jump without linking.
The original instruction still decides the condition and writes
the return address. A stub must be within
reach of the original instruction. Older stack-machine relocations
remain unsupported.

An ALIGN relocation without a symbol gives its padding in bytes. GCC 14
emits the other form, which names a symbol and gives log2 of the
alignment in the low byte of the addend. The remaining bytes limit the
padding, and past a nonzero limit none is kept. The
[bound proof](../verification/LinkReferenceRiscVBound.lean) covers this
rule because limited padding never ends earlier when it starts later.
The tests write the relocation directly, so they need no cross GCC. On
2026-12-22 the padding matched GNU ld 2.42 and Bald in 288 cases, with
and without relaxation.

The [field proofs](../verification/LinkReferenceLoongArchProofs.lean)
recover the signed immediates and register operands. The
[transfer theorem](../verification/LinkReferenceLoongArchOutput.lean)
tracks an input branch or call through GOT selection, width search,
alignment and installation to the loaded ELF words. The
[tests](../verification/link_arch_loongarch.py) exercise cross-object
C, signed address boundaries, unresolved weak calls, jumps in both
directions, a distant callee and bad instructions, ABI flags and NOPs.

## PowerPC64 ELFv2

[The little-endian backend](../verification/LinkReferencePPC64.lean)
takes unmarked or ABI v2 input objects and writes an ABI v2 executable.
It supports ADDR32/64 and REL32/64 data, halfword absolute and relative
fields, adjusted high halves, DS loads and stores, TOC16, TOC, REL14,
REL24 and Power10 PCREL34. GNU and LLVM `zR` frame records use REL32 for their
initial PC. The [instruction fields](../verification/LinkReferencePPC64Fields.lean)
preserve branch condition, link and DS opcode bits. A prefixed instruction
stores its high displacement in the first word and its low half in the
second. It cannot span a 64-byte boundary.

A function pointer uses the global entry. A direct call that shares r2
can skip the callee's TOC setup using the offset encoded in `st_other`.
The linker checks the offset against the executable input and emits
the selected function's entry bits alongside its resolved visibility.
REL24_NOTOC and REL24_P9NOTOC can target functions that need no TOC.
With `--extend-branches`, the [planner](../verification/LinkReferenceBranchRange.lean)
can relay REL14 through a REL24 branch. For longer calls and NOTOC
calls into TOC code, the stub constructs the global entry in r12,
sets CTR and jumps with BCTR, leaving LR intact. A REL24 call into
a function marked as clobbering r2 saves the TOC at 24(r1). The
return path must supply a reserved NOP for the restoring LD.
The [restore check](../verification/LinkReferenceBranchInterior.lean)
rejects alternate entries into that NOP. It accounts for the ELFv2
local-entry offset as well as the addend and scans for branches
resolved by the assembler without a relocation. An alternate path
could load r2 from an unsaved stack slot. A branch that skips both
the call and the NOP remains valid. The check declines the rewrite
when it encounters an absolute branch or an incomplete branch field.
Unsafe tail calls, reserved local entries and ELFv1 descriptors still fail.

Both backends check the guarded stubs again after layout changes.
If a caller cannot reach a trailing stub, the planner tries a leading
reservation aligned to the input. It moves the original instructions
together and keeps trailing bodies for sites that still need them.
A guard at each occupied end preserves sequential execution.

If neither end is reachable, the [interior planner](../verification/LinkReferenceBranchInterior.lean)
can put a guard and transfer just before the branch. It tries later
sites first and can combine these reservations with edge stubs.
The [shared scanner](../verification/LinkReferenceInterior.lean) checks
complete literal instructions. It rejects cuts across fixed branch
displacements, frame ranges and ELFv2 entry sequences. Unrelocated
Power prefixes, LoongArch PC-relative upper words and incomplete
instructions also prevent insertion. For example, two adjacent
conditional tests in the middle of a 256 KiB LoongArch input can
each reach a stub 28 bytes behind the test. The original execution
path skips the reservation before testing the branch condition.
The [field proofs](../verification/LinkReferenceBranchStubProofs.lean)
recover all 64 target bits and check the guard destination. The
[shared proof](../verification/LinkReferenceInteriorProofs.lean) shows
that accepted raw branch displacements survive the cut.
The [execution tests](../verification/link_arch_branch_stubs.py)
cover both TOC directions, partial-range hops, distant calls and
damage to the generated fields in named and stripped images.

The first GOT word holds the TOC base, 32 KiB past that word. Place
input `.toc` words first in the following signed addressing window so
a small-model load can reach them. The [audit](../verification/LinkReferencePPC64Infer.lean)
accepts equivalent same-width ADDIS and ADDI instructions when a
linker bypasses a load through an actual table pointer. It checks the
target and the retained pointer. In a stripped file, a single bypassed
table may be found at the aligned address just past the GOT header.

GNU ld can replace the r12-relative TOC prologue with an absolute
LIS and ADDI. It can also omit the reserved word and anchor the TOC
on the sole input table or the entry contribution. The
[prologue audit](../verification/LinkReferencePPC64Setup.lean) checks
the original pair, rebases the synthetic definition and re-encodes
both immediates. The [proof](../verification/LinkReferencePPC64SetupProofs.lean)
relates the observed value to both register fields, the loaded words
and the two input relocations.

GNU ld can also delete a [fully bypassed pointer](../verification/LinkReferencePPC64Omit.lean).
The [eligibility proof](../verification/LinkReferencePPC64OmitProofs.lean)
requires one anonymous ADDR64 word, no other content and no remaining
relocation that targets its section. The TOC origin minus 32 KiB can
mark an empty writable load or the 256-byte-aligned end of a RELRO
load. With no input table, GNU ld can place this base on the 256-byte
boundary at or just before RELRO. Both RELRO cases require an initialized
`.data.rel.ro` contribution covering the exact file and memory extent
of the writable load and its matching PT_GNU_RELRO header.

For a signed 16-bit TOC displacement, GNU ld can replace ADDIS and
ADDI with NOP and ADDI from r2. The [audit](../verification/LinkReferencePPC64Short.lean)
checks the original instructions, their common target and register,
any intervening constant loads and stack stores, and the final address.
It rejects a second entry into the sequence through a label or relocation.
The [proofs](../verification/LinkReferencePPC64ShortProofs.lean) relate
the scheduled instructions to their operands and show that the signed
displacement has zero adjusted high half. The C++ tests check a vtable
pointer in RELRO and damage the address fields, headers and pointer.

The [ABI table proofs](../verification/LinkReferenceAbiTables.lean)
keep string and section offsets stable. The
[instruction proofs](../verification/LinkReferencePPC64Proofs.lean)
read branch destinations, the local-entry byte and prefixed targets
from the final ELF. The [tests](../verification/link_arch_ppc64.py)
exercise local and global calls, small, medium and large code models,
PIC, Power10, frame selection, damaged instructions and table entries.

## Compiler frame records

[Frame selection](../verification/LinkReferenceArchFrames.lean)
accepts the 20-byte `zR` common information entries (CIEs) emitted by
Clang, Rust and GCC. GNU and LLVM use different alignment factors,
and GNU RV64 uses version 3. The RV64 reader distinguishes
`DW_CFA_def_cfa` with offset zero from the `DW_CFA_def_cfa_register`
and padding byte emitted by GNU Binutils 2.42. GNU LoongArch CIEs have
data alignment -4 in Binutils 2.42 and -8 in later versions. The writer
preserves each encoding and the audit rejects a substitution.
Each frame description entry (FDE) uses
a four-byte PC-relative initial address in a local executable section.
GC first selects code, then keeps only its FDEs. The linker groups them
under one CIE per format, with new backward references and a final zero
terminator. The audit also accepts interleaved FDEs in input order. The
[frame proofs](../verification/LinkReferenceArchFrameProofs.lean)
cover record selection and extent, header fields, and the initial
PC read from a loaded field.

RISC-V ADD32/SUB32 ranges and SET/SUB advances track the edited code
labels. A fixed range prevents optional shortening inside it and
conflicts with mandatory ALIGN there. The producer copies the remaining CFA program verbatim. This profile excludes
exception tables requiring personality routines or LSDA pointers.
An audit usually needs the section directory to locate the frames.

[Compiler tests](../verification/link_arch_frames.py) link a freestanding
C++ caller with exceptions disabled and a `no_std` Rust callee with
`panic=abort`. They check live and discarded functions, range lengths
against the output symbol table, changes to CFA advances, and rejection
of damaged records. The [mixed compiler tests](../verification/link_arch_gnu.py)
use `aarch64-linux-gnu-gcc` and `riscv64-linux-gnu-gcc` when on PATH.
Otherwise they assemble the same GNU CIE conventions directly.

The [LoongArch and PowerPC tests](../verification/link_arch_cross.py)
also call a PIC Rust function from assembly and read its frame range
after section GC. The Rust code loads a global and calls back into the
entry object.

The [GNU cross tests](../verification/link_arch_gnu64.py) use the
LoongArch64 and PowerPC64LE GCC and binutils cross tools when available.
The LoongArch assembler can mark its local frame endpoints hidden.
These labels still determine the FDE range even if the final linker
discards their names. PowerPC inputs and outputs can request four-byte
frame alignment.

On all four targets the [named audit](../verification/LinkReferenceArchFrameExtent.lean)
accepts a standalone frame section ending at its last FDE. GNU ld can
also change an FDE by one word of alignment NOPs. In that case both
CFA programs must decode to the same instructions. The
[proofs](../verification/LinkReferenceArchFrameExtentProofs.lean)
preserve each code interval and require every location update to fit.
The [tests](../verification/link_arch_frame_padding.py) distinguish
trailing NOPs from a zero operand of DW_CFA_def_cfa_offset. They
also move the section name table to index 65,536. Frame and RV64
attribute checks use the extended index in section zero to locate it.

### Scripted frame placement

A script can place the compacted `.eh_frame` before or after code
and use its final size in `SIZEOF(.eh_frame)`. The reservation proof
shows that the second selection keeps the original live parts in order
and appends exactly one compacted part when records survive. A
section-symbol addend in a frame PC tracks the same input byte across
RV64 deletions. In the [section addend test](../verification/link_arch_frame_scripts.py)
a call shrinks by four bytes before the function. Bald and Lean move
the PC with the function. LLD 23 can leave the old offset in the FDE,
which both audit modes reject.

In a stripped image the script can locate the frame section and
otherwise unreferenced code. The audit replays placement when these
addresses reveal new instruction widths or an interleaved frame order.
The [replay proof](../verification/LinkReferenceArchAuditProofs.lean)
shows that the independently discovered addresses survive and that
measuring with the final script addresses reproduces the chosen layout.
A replay that fails to stabilize within the input count plus two
passes is rejected. All the normal byte and load checks still apply.
