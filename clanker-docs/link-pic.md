# Static x86-64 GOT and PIE links in Lean

The [reference linker](link-reference.md) detects x86-64 GOT references,
including archive members. It uses the [PIC front end](../verification/LinkPic.lean)
for these links and for `-static-pie`. The ordinary static and incremental
readers still reject relocation codes they cannot lower.

## Try a static PIE

Build `ref` as in the [run instructions](link-reference.md#static-links-and-audits).
In a fresh directory on Linux x86-64, run

```sh
as --64 -o start.o <<'ASM'
.globl _start
_start:
    mov answer@GOTPCREL(%rip),%rax
    mov answer@GOTPCREL(%rip),%rcx
    mov (%rax),%edi
    add (%rcx),%edi
    mov $60,%eax
    syscall
.data
.globl answer
answer: .long 21
ASM
"$ref" -o pie -static-pie --no-relax start.o
"$ref" --check pie -static-pie --no-relax start.o
readelf -lW -dW -rW pie
./pie
echo "$?"  # 42
```

Both loads use one eight-byte slot. Omit `--no-relax` to let the linker
turn eligible loads into LEAs. If there are no moving pointers left,
the ELF entry is the requested function and there is no bootstrap or
relocation table. Omit `-static-pie` for an ordinary fixed-address executable.
Use the same inputs and options with `--check` to verify the reference
layout. For a different static layout use the [GOT audit](#audit-a-static-got).

A fixed-address GOT link can use a linker script. Include a selector
such as `.got : { *(.got) }` for the synthetic table. The same script
can select custom sections from the input objects. Conditional
assignments such as `PROVIDE_HIDDEN` see requests from selected
GOT-bearing members of ordinary and thin archives. A file selector
such as `*.a:provide.o(.text)` still matches the selected member when
the script inserts generated data with `LONG` or `QUAD`.
For a separate load address such as `>RAM AT>ROM`, the instruction
and the slot use virtual addresses. The physical address in the
program header matches `LOADADDR(.got)`.
[Script assignments and data](../verification/LinkPicScript.lean)
see the size of the live table. If a direct displacement overflows,
the linker restores the slots and reevaluates the script, including
the values of generated words. Use `--check` for such layouts. The
external GOT audit does not recover unlabeled script data.

## What moves

The [planner](../verification/LinkPicGot.lean) retains the symbol edge
and the raw relocation code through archive selection and section GC.
It takes the first occurrence of each surviving indirect key. Global
uses across objects share that key. A local key includes the file and
symbol table index. A slot contains the winner's address, or zero for
an unresolved ordinary weak name. The displacement is the slot address
plus the RELA addend minus the address of the field.

For a lazy archive, only selected members contribute input requirements.
An unused member can request an executable stack without preventing a
GOT link. Extracting it with `-u` makes the same request an error.
[Pic.inspected_inputs](../verification/LinkPicImageProofs.lean) covers
every regular object and every selected physical slot in the final
archive group, including repeated occurrences of identical bytes.

A symbol at an empty section or zero-size COMMON definition still
has an aligned address. Its GOT word moves with the image. The
[placement check](../verification/LinkReferenceSpec.lean) permits
the endpoint to lie outside a load. It requires storage for every
nonempty contribution and every retained slot.

* Plain GOTPCREL (9) always uses a slot. GOTPCRELX (41) and
  REX_GOTPCRELX (42) allow relaxation. The recognized instructions
  are RIP-relative indirect calls, jumps and 64-bit MOV loads with
  REX.W or REX.WR. The replacements preserve instruction size and next RIP.
  The code bytes must be literals in an executable contribution and
  the addend must be -4. Other forms keep their slots. A possible
  extra prefix immediately before the recognized instruction also
  disables relaxation. For example, FS and GS affect an indirect
  memory operand but a direct branch ignores the segment base.
* Relaxation defaults on. The last of `--relax` and `--no-relax` wins.
  A failed range check retries the whole placement with relaxation
  disabled. A displacement that still does not fit fails the link.
* In a [static PIE](../verification/LinkPicPie.lean), GOT slots and
  absolute 64-bit fields targeting image definitions need the bias.
  Absolute symbols, command-line constants, absent weak values and
  symbol sizes stay fixed. Direct PC fields can only target moving
  definitions. The linker rejects narrow absolute addresses of moving
  definitions and relative pointers in read-only loads.
* The [function pointer arrays](../verification/LinkArrays.lean)
  for preinitialization, initialization and finalization survive
  section GC in selected objects. Each moving pointer gets the same
  relative relocation as a data pointer. The caller supplies its own
  labels and dispatches the arrays after the bootstrap.
* PIC links can retain ordinary GCC and Clang `.eh_frame` contributions
  intact, including Clang's SHT_X86_64_UNWIND sections. Use the runtime
  profile below for compaction. Explicit PHDRS, constant pooling and
  synthetic load boundary symbols remain unsupported.

## Local-exec TLS and unwind indexes

The [combined planner](../verification/LinkPicRuntime.lean) handles
GOT references and static PIE together with `--runtime` or
`--eh-frame-hdr`. It also runs for selected TLS objects and when
GC or a script needs live frame records. It shares the runtime
planner's TLS template, variant-II thread-pointer calculation, frame
reader, FDE compaction and checked binary search index. Its default
placement uses the standard SECTIONS anchors. A custom script can
place the TLS template and each unwind section explicitly. The
combined profile currently excludes ordinary allocated notes.
GNU property notes still have both program-header views.

R_X86_64_TPOFF32 and R_X86_64_TPOFF64 stay fixed at load time.
A pointer to ordinary data inside `.tdata` gets a relative relocation
before the caller copies the template. Freestanding startup still
installs the thread pointer. The [runtime fixture](../verification/link_pic_runtime.py)
locates PT_TLS through AT_PHDR, installs two independent copies, then
switches back to the first one. It checks a live and a discarded FDE
in assembly and in objects from GCC and Clang. A comparison through the
GOT keeps its slot even when a load of the same address can be relaxed.

[Pic.Combined.linked](../verification/LinkPicRuntimeProofs.lean)
connects the chosen script layout and the bootstrap trace to the linked
PIE. `header_views` reads the TLS and unwind program headers back from
the file. `local_exec` recovers the addressed byte for an installed
thread pointer, and `lookup_frames` checks coverage of the retained PC
ranges. `equivalent` relates repair to a fresh combined link.

For a scripted runtime PIE, `--audit` and `--audit-stripped` replay the
chosen layout, including GOT retries and the load address of `.dynamic`.
PT_DYNAMIC must name the same file, virtual and physical bytes as the
covering PT_LOAD. The [audit](../verification/LinkPicScriptAudit.lean)
reads the unwind index through PT_GNU_EH_FRAME and checks the retained
PC ranges even after the section table is removed. With `-T` this audit
accepts the reference layout only. Without a script, use the
[external audit](#audit-external-tls-and-unwind-tables) for a file from
another linker.

## Relaxed TLS access

A fixed executable or static PIE owns every TLS definition, so no access
needs `__tls_get_addr` or a descriptor. [TlsLower](../verification/LinkTlsLower.lean)
rewrites the selected objects before the linker picks a profile. It runs
after archive selection and applies to fixed, scripted and PIE output.
Like GNU ld, LLD and Bald, it ignores `--no-relax`.

| Input | Output |
| --- | --- |
| TLSGD with a direct, `-fno-plt` or large-model call | load `%fs:0`, then LEA |
| TLSLD with the same calls | padded load of `%fs:0` |
| GOTPC32_TLSDESC and TLSDESC_CALL | load the offset, two-byte NOP |
| GOTTPOFF in MOV or ADD, including the REX2 and EVEX forms | an immediate offset |
| DTPOFF32 and DTPOFF64 in code | TPOFF32 and TPOFF64 |

Each replacement has the length of the original sequence and the bytes
GNU ld writes. The freed relocation rows become NONE rows with symbol zero,
so they cannot keep a section alive.
DTPOFF in allocated data keeps its offset from the start of the TLS block.
GNU ld and Bald do the same. LLD writes an offset from the thread pointer.

Other GOTTPOFF instructions, such as SUB and CMP, read a GOT slot
holding the offset from the thread pointer. The slot is fixed at load time,
so a static PIE adds no relative relocation for it. GNU ld and LLD
reject these instructions while Bald accepts them. An altered
general-dynamic, local-dynamic or descriptor sequence fails with
"unrecognized TLS instruction sequence".

The [relaxation proofs](../verification/LinkTlsLowerProofs.lean) decode the
replacement and show that it leaves the variable's address or offset in
the register the original sequence used. For the REX2 and EVEX forms they
cover the register encoding only. `lowered` shows that no byte outside the
planned replacements changes. The pass itself rejects a result with a
different section table or symbols, or whose relocations of loaded sections
are not the planned ones, which takes an object with overlapping sections.
So [LinkTlsRows](../verification/LinkTlsRows.lean) can say what the original
rows were (`lower_rows`, `handled`): each has a type that the result still
has, or belongs to a rewritten access.
[tls_slot](../verification/LinkPicRuntimeProofs.lean) covers the kept slots.
The [tests](../verification/link_pic_tls.py) compare every register form with
GNU ld, LLD and Bald, and run each GCC and Clang access model.

## Relocation codes

Static links accept every x86-64 code that Bald accepts in an executable.
[The code test](../verification/link_pic_codes.py) puts each one in data and
compares its field with a value computed from the symbols, in fixed images and
static PIEs from the reference, Bald and GNU ld.

| Codes | Handling |
| --- | --- |
| 64, 32, 32S, 16, 8 | An absolute value. In a PIE only 64 can name a moving definition |
| PC64, PC32, PC16, PC8, PLT32 | A direct distance. PLT32 needs no table |
| SIZE32, SIZE64 | The size of the winning definition |
| GOTPC32, GOTPC64, GOTOFF64, PLTOFF64 | A distance to or from the table base, without a slot |
| GOT32, GOT64, GOTPLT64, GOTPCREL64, GOTPCREL | A slot |
| GOTPCRELX, REX_GOTPCRELX | A slot, unless the instruction relaxes |
| CODE_4, CODE_5 and CODE_6 with GOTPCRELX | A slot. Bald relaxes the CODE_4 form |
| TPOFF32, TPOFF64, DTPOFF32, DTPOFF64 | A fixed thread-local offset |
| GOTTPOFF, TLSGD, TLSLD, GOTPC32_TLSDESC, TLSDESC_CALL and the APX forms | [Relaxed](#relaxed-tls-access) |
| NONE | No field. Its symbol still keeps a section alive |

These inputs fail, for the reasons given:

- CODE_5_GOTPC32_TLSDESC and CODE_6_GOTPC32_TLSDESC. EVEX instructions
  have no local-exec replacement. Bald rejects them in executables too.
- COPY, GLOB_DAT, JUMP_SLOT, RELATIVE, DTPMOD64, TLSDESC and IRELATIVE.
  These belong in output tables, and Bald rejects them in objects.
- The retired codes PC32_BND and PLT32_BND, which Bald also rejects.
- A pointer to a moving definition in read-only memory of a static PIE.
  No loader can unprotect the page. LLD and Bald reject it by default.
  Bald's GNU flavor warns and sets DT_TEXTREL, which leaves the startup code
  to write to a read-only page.

In a PIE, a guarded call to an absent weak function uses link-time address
zero, as LLD and Bald do. PLT32 and PLTOFF64 are the only relative codes that
allow this. PC32 and GOTOFF64 to an absent symbol fail in Bald as well.

## Scripted PIE

A static PIE accepts `-T` and the same SECTIONS placement rules as
fixed GOT links. Start the first output on a page after the ELF headers.
For example, use this script with the object above.

```ld
SECTIONS {
  .text 0x440000 : { *(.text) }
  . = 0x450000;
  .got : { *(.got) }
  .data : { *(.data) }
}
```

Assigning the location counter before the GOT keeps the data on a
separate page even if relaxation removes the entire table. An address
on an empty output section can be ignored.

[Placement](../verification/LinkPicPlacement.lean) supplies missing
outputs for the bootstrap, GOT and dynamic tables. A script may include
`*(.pic.start)` in its text. Keep `.dynstr`, `.dynsym`, `.hash`,
`.dynamic`, `.relr.dyn` and `.rela.dyn` in their own unpadded outputs
with matching names. The linker accounts for PT_DYNAMIC in
`SIZEOF_HEADERS`, measures both relocation tables after placement and
rejects sizes that fail to settle in 16 passes. It replays the original
expressions at the emitted header size. If assigning a symbol to an
output adds the first relative pointer, the linker recalculates the
header count and the assignment together. A range retry repeats
script resolution. Fill patterns apply to gaps in the output, including
after a repair.

An input pointer to an assignment with an output section follows the
image. GOT accesses to such assignments retain a slot so that calculating
the assignment cannot change the size of the GOT. A command-line
constant stays fixed. Data directives such as LONG and QUAD write
link-time values. Use an input relocation for a pointer that needs the
load bias.

### Load addresses and audits

For example, `.dynamic 0x450000 : AT(0x550000) { *(.dynamic) }`
puts the table at a different load address. The [program header proof](../verification/LinkPicPropertyProofs.lean)
shows that the writable load and `PT_DYNAMIC` describe the same
file bytes at the same physical address. An external audit replays
explicit placement with the observed table size. Changing both headers
together still fails if the new address disagrees with the script.

Use `--check` for the exact reference image. Both `--audit` and
`--audit-stripped` support a scripted static PIE. The
[bootstrap audit](../verification/LinkPicScriptAudit.lean) checks
the generated entry, program table, initialized extents, fill and
relocation fields. It repeats the assignment and GOT range decisions
that determined the final tables. The [audit proof](../verification/LinkPicAuditPieProofs.lean)
identifies the request and relaxation mode used on each path.
The [readback proof](../verification/LinkReferenceLoad.lean) recovers
the program table without reading the four fields erased by stripping.
On both paths through the [bootstrap check](../verification/LinkPicScriptAuditProofs.lean),
the selected placement determines the script header size, the dynamic
load address, the relocation manifest and the destination reached by
the startup code. For a runtime PIE, the index recovered from the
program table must also cover exactly the PC ranges from the chosen
frame compaction.
An [external PIE](../verification/LinkPicAuditPie.lean)
can start at the user entry instead. Its audit checks the script at the
observed header size, including load addresses and fill bytes.

The [external table reader](../verification/LinkPicScriptTables.lean)
reconstructs each selected table from the dynamic tags, hash table
dimensions and observed GOT uses. A GOT can order keys differently,
but it must cover the dense range of recovered slots. A selected
`.got.plt` must contain the address of the dynamic directory and two
zero words. Relaxing the last GOT access can leave an empty `.got`
in LLD or remove it entirely in Bald. Either choice must reproduce
the actual addresses of the other tables. Both audits use the same
placement, load and fill checks on those tables and the original
contributions. Moving just the `.dynstr`, `.got` or relocation table
in the script invalidates an old image even after stripping.
The tests exchange two slots in a packed PIE and update both
PC-relative displacements. The same RELR sites still work. Restoring
just one of the slot values causes both audits to reject the image.

The [tests](../verification/link_pic_script_pie.py) exercise both
audits with Bald and LLD. LLD needs `--apply-dynamic-relocs` to
initialize explicit RELA words. GNU ld can produce an ET_EXEC at fixed
addresses, so its output serves as a layout comparison. The tests also
move the reference image to four load biases and repair damaged bytes.

## Alignment after loading

The [header load](../verification/LinkPicAlignment.lean) advertises the
largest required output alignment, at least one page. Its file offset
is zero. For alignment above 4 MiB the header load starts at virtual
address zero and the GNU property views move with it. This keeps the
initial mapping and the first link-time address aligned on kernels that honor
large `p_align` for interpreter-free ET_DYN. This behavior is in
[Linux 6.11](https://github.com/torvalds/linux/blob/v6.11/fs/binfmt_elf.c#L1141-L1162)
and some older stable releases. The [alignment fixture](../verification/link_pic_alignment.py)
probes a GNU-linked static PIE to detect host support. It always tests
forced, aligned mappings. A NOBITS reservation needs no file padding.
The independent audit checks the program headers against every live
input. [Pic.link_placement](../verification/LinkPicPropertyProofs.lean)
connects the emitted fields and the load alignment to the same layout.
`Aligned.bias` derives a compatible bias from the first mapping.
`Aligned.rebased` proves that each live input keeps its alignment
through 64-bit address wrap.

## Relative relocations

By default, even pointer sites use RELR. The low bit of a RELR word
distinguishes a bitmap from an address. An odd site goes in an
`R_X86_64_RELATIVE` record in `.rela.dyn` instead. This can happen in
packed C structs. Pass `-z nopack-relative-relocs` to use explicit
addends for every moving pointer. The last packing flag wins, so
`-z pack-relative-relocs` restores the default.

The linker measures both tables after placing the startup code,
read-only tables and writable dynamic directory. If placement changes
the number of bitmap words, it repeats the calculation and checks the
final sizes before publication. The output has no interpreter or
dependencies. The [entry routine](../verification/LinkPicStartup.lean) subtracts a
link-time RIP from the corresponding runtime RIP, walks direct words
and 63-bit windows, then installs the explicit addends with the
same bias. It omits loops for empty tables and jumps to the requested
entry with the original stack and %rdx.

The dynamic directory links to a read-only `.dynstr` containing just
the empty string. The `.dynsym` table has only the null symbol, and
its SysV `.hash` has an empty bucket. Static PIE reserves the `.hash`
name for this table.
[Pic.link_tables](../verification/LinkPicTableProofs.lean) reads the
section headers back from the file. The dynamic directory and symbol
table link to the allocated strings. The hash table and all RELA
sections link to the dynamic symbols. These links survive removal of
the ordinary `.symtab` and `.strtab` sections.

## Large code model

Let `G` denote the address of `_GLOBAL_OFFSET_TABLE_`, `O` the byte
offset of a symbol's slot, `S` the selected symbol address, `P` the
field address and `A` the signed RELA addend.

| Input relocation | Value before encoding |
| --- | --- |
| GOTPCREL, GOTPCREL64, unrelaxed GOTPCRELX variants | `G + O + A - P` |
| GOT32, GOT64, GOTPLT64 | `O + A` |
| GOTPC32, GOTPC64 | `G + A - P` |
| GOTOFF64, PLTOFF64 | `S + A - G` |

In a closed static link, the selected function supplies the PLT target.
Both widths and all addressing forms for a symbol use the same slot.
GOT32 requires a signed 32-bit offset after applying the addend.
The CODE_4, CODE_5 and CODE_6 GOTPCRELX variants retain the indirection.
A program that needs the base alone gets an addressable zero word and
no relative relocation for it. The PIC reader accepts the large-model
`.ltext`, `.lrodata`, `.ldata` and `.lbss` families marked SHF_X86_64_LARGE.
In a PIE a fixed target cannot supply a bias-invariant `S - G`.

## Audit a static GOT

For example, with the same `start.o` as above, run

```sh
ld.bfd -static --no-relax -o external start.o
"$ref" --audit external --no-relax start.o
```

The [audit](../verification/LinkPicAudit.lean) uses symbols to locate
the input contributions in a fixed-address ELF. For each key, a first
surviving PC-relative use suggests a slot. The checker validates the
displacement of every use, the slot's alignment and writable mapping,
the selected definition's address and the remaining input fields.
The slots can be reordered. They need no special section name.
[Audit.follows](../verification/LinkPicAuditProofs.lean) connects each
next-RIP operand to the word read through the actual load map.

The named audit starts with unambiguous labels. It can also locate
an anonymous contribution through a direct displacement or the word
in a PC-relative GOT slot. For a [link-order table](../verification/LinkOrderAudit.lean)
the audit first finds the owners, then checks the section flags,
`sh_link`, record order and extent. These checks apply to both fixed
and position-independent files.

For fixed executables, the [direct load audit](../verification/LinkPicDirectLoad.lean)
also recognizes GNU ld's direct `lea` and sign-extended immediate
`movq` encodings of a RIP-relative GOT load. It checks the ModRM and
REX register bits and the entire relocated operand. A candidate opcode
can suggest the encoding during address discovery. The subsequent byte
and load checks still apply. A standalone flat segment prefix has no
effect on these loads in long mode. An FS, GS or address-size override
prevents this rewrite. With `--no-relax` only missing weak addresses
can use this path. The reference writer continues to use its own
instruction choices.

For a GOT base or offset use, the audit
takes `_GLOBAL_OFFSET_TABLE_` as a candidate base and checks that it
is aligned and mapped in a writable load. It recomputes the GOTPC and
GOTOFF fields and compares every slot displacement to that same base.
The GOT can lie below the symbol, as when the symbol names the start of
`.got.plt`. The audit reads GOT32 as a signed offset and GOT64 modulo
2^64. [Audit.pie_offset](../verification/LinkPicOffsetProofs.lean)
follows that offset from the runtime base to the slot and checks its
loaded value at any bias.

For an executable with no section directory, pass `--audit-stripped`.
The [placement search](../verification/LinkPicHints.lean) starts with the
entry point and mapped note records. Direct displacements locate
definitions. For an indirect use, it first recovers a slot, then reads
the address in that slot. The search may follow a long chain of
[archive members](../verification/link_reference_lazy.py). It shares
the selected definitions and instruction decisions across rounds and
indexes the known addresses once per round. `discover_indexed` proves
that this gives the same candidates in the same order as list lookup.
The same load map and field checks apply to every proposed placement.
An otherwise unreachable contribution or a base-relative GOT use
requires the named audit. This search
also works for an external PIE when its entry names the user function.

## Audit an external PIE

The same inputs can produce an interpreter-free PIE that expects a
runtime to apply the relative relocations before entering `_start`.
For example, with the `start.o` above, run

```sh
ld.bfd -static -pie --no-dynamic-linker --no-relax -z pack-relative-relocs -o other-pie start.o
"$ref" --audit other-pie -static-pie --no-relax start.o
```

The [PIE audit](../verification/LinkPicAuditPie.lean) checks the entry
address, permissions, initial fields and loaded values. It obtains the
slot addresses from the instructions and the actions from PT_DYNAMIC.
It requires the selected packing policy, the link-time pointer values
in the file, and a relative-only directory. It accepts a permutation of
the explicit actions. [Audit.pie_slot](../verification/LinkPicAuditPieProofs.lean)
gives the same loaded-pointer guarantee as the reference linker at each
recovered slot, for all biases and action orders.
[Pic.agrees](../verification/LinkPicAgreement.lean) compares the linked
PIE and an audited PIE made from the same inputs. For each key retained
in both GOTs, the loaders agree on the number of writes and the symbol
offset within the winning contribution. The comparison removes the
respective section bases and any load biases from the observed pointers.

[Pic.link_data and Pic.data_agrees](../verification/LinkPicDataProofs.lean)
cover the ordinary R_X86_64_64 sites in every live input contribution.
After loading, the value is the winner plus the site's signed addend,
plus a bias only for a moving definition. This includes offsets into
a symbol and arithmetic that wraps modulo 2^64. The linked and audited
files can use different relocation formats for the same site.

[Pic.operand_agrees](../verification/LinkPicOperandProofs.lean) compares
a next-RIP use even if only one file keeps its slot. It reads the signed
displacement at the original field and follows a slot only on an indirect
path. A direct use requires a moving definition and a recognized edit.
After removing the load bias and the winning contribution's base, the
two observations agree. This result concerns the displacement and GOT
word. It assumes the usual flat address space and addend of -4.

This is a check of the image after relative loading. It does not show
that an external file supplies its own loader. The reference PIE's
startup code, when required, changes the ELF entry. Use `--check` for
that file. GNU ld can replace a missing weak load with an immediate
and leave a no-op relocation even with `--no-relax`. These forms are
outside the audit.

## Audit external TLS and unwind tables

`--audit` and `--audit-stripped` also accept a fixed executable or static PIE
from another linker that combines GOT references with a TLS template or
compact unwind tables:

```sh
ld.bfd -static -pie --no-dynamic-linker --eh-frame-hdr --gc-sections -z pack-relative-relocs -o other start.o code.o
"$ref" --audit other -static-pie --eh-frame-hdr --gc-sections -z pack-relative-relocs start.o code.o
```

The [audit](../verification/LinkPicRuntimeAudit.lean) reads the template,
the unwind index and the relative relocations through the program headers.
It lowers each TLS reference against that template, then checks every
input field, slot, live FDE and relative action. It allows these differences
from the reference output:

- Bald computes the module base for local-dynamic code by subtracting a
  distance from the thread pointer. The distance is the size of the block
  in its LLD flavor, or zero if that is 2 GiB or more, and zero for the
  large model in its GNU flavor.
  `TlsLower.sub_result` executes these sequences.
- GNU ld can keep the slot and relocation of a `__tls_get_addr` call that it
  relaxed. A relative action that no input explains must be on file-backed
  bytes of a writable load, outside every contribution and used slot. A PLT
  relocation table may only hold R_X86_64_NONE rows.
- GNU ld turns GOT loads of a fixed executable into direct ones, as in the
  [static audit](#audit-a-static-got).

[External.loaded](../verification/LinkPicRuntimeAuditProofs.lean) gives the
value of every relocated word for all biases and action orders, and
`slot_declared` shows that these words include each used slot.
Like the plain audit, it does not show that the file has working startup code.

Some images still need `--check`, or fail:

- A file linked with a different `-T` layout, or with ordinary notes.
- A stripped file with large-model GOT offsets, which need the symbol of
  the GOT base.
- An LLD PIE with RELA relocations, unless it was linked with
  `--apply-dynamic-relocs`. LLD otherwise leaves the relocated words at zero.

The [tests](../verification/link_pic_audit.py) audit each GCC and Clang TLS
model and a mix of GOT, TLS and frames from GNU ld, LLD and Bald. They run
the images at two biases and reject changed code, slots, templates and tables.

## Allocated ELF notes

ABI and application notes can have no symbols or incoming relocations.
Both audit modes [locate their records](../verification/LinkReferenceNoteAudit.lean)
in read-only `PT_NOTE` segments. The named audit checks the corresponding
`SHT_NOTE` section in the fixed executable or PIE.
[Pic.link_notes](../verification/LinkPicPropertyProofs.lean) proves that
the linked PIE's program table contains the note view and the owning
load for every retained note contribution, including contributions
combined in one output section.

## GNU property notes

Fixed and PIE links follow the [x86 property merge](link-reference.md#gnu-x86-properties)
for the selected objects. With a nonempty result, the linker places
one note just after the program header table. The PIE includes its
extra `PT_DYNAMIC` header in that calculation.
[Pic.link_property](../verification/LinkPicPropertyProofs.lean) reads
the table from the linked PIE. Both `PT_NOTE` and `PT_GNU_PROPERTY`
describe the same range, and every property byte is the one computed
from the selected files.

Both audit modes check the note through the program headers and the
read-only load. The named audit also checks the section header. The
GCC and Clang tests combine different control-flow protection flags
through a thin archive and exercise a repair that removes the note.

## Repair a previous image

Pass `--repair PREVIOUS` before `-o NEW` with the current options and
objects. The [sparse writer](../verification/LinkPicRepair.lean) uses
the new placement and final instruction edits. It compares directory
cells, input fields, GOT slots, startup bytes and relocation tables
with the previous bytes. It also clears nonzero bytes in new padding.
It never needs to parse the old image. The relative relocation check
runs on the result before publication.

`Pic.Repair.equivalent` proves that every predecessor gives the same
bytes or error as a fresh link. `Pic.Repair.edits` extends that result
to successive edits. A failed link preserves the previous publication.
`Pic.Repair.no_stores` characterizes a zero-store update. The previous
bytes must already match after truncation or zero extension.

## Checks and proof boundaries

[Field readback](../verification/LinkPicWriter.lean) covers the ELF
directory, instruction bytes, slots, table and startup code. The
[PIC proofs](../verification/LinkPicProofs.lean) relate live uses to
keys, compare the indirect and direct next-RIP calculations to the
selected value and show how rebasing affects a signed displacement.
`Pic.slot_offset` and `Pic.from_base` recover the slot and symbol from
the rebased GOT, including negative offsets modulo 2^64.
[Pic.link_fields](../verification/LinkPicImageProofs.lean) recovers
the selected input job, the actual relaxation mode and the inclusion
of all lowered fields in the successfully written file.
For a successful link with a relative manifest, `Pic.link_loaded`
uses the [independent program-header reader](../verification/RelrElf.lean)
and [relative loader theorem](relr-proof.md) to establish the expected
word values and visit counts for every bias and permutation of actions.
[Pic.link_rebased](../verification/LinkPicLoadProofs.lean) derives the
manifest from the successful PIE link. Each shared GOT slot holds
the selected value plus the bias modulo 2^64 for a moving definition,
or its original value for a fixed definition or absent weak symbol.
These cases receive one visit and zero visits respectively.
`Pic.shared_after_load` shows that each retained key occurs exactly
once in the allocation. At any bias, the signed 32-bit displacements of all
its next-RIP uses with addend -4 reach the same loaded slot.
[Bootstrap.addresses](../verification/LinkPicStartupProofs.lean)
connects the carry, shift and cursor steps of the RELR loop to the
actual table via the program headers. It allows every initial value
of the cursor register.

[Bootstrap.linked](../verification/LinkPicBootstrap.lean) models both
loops in runtime coordinates. It uses the RELR walk and reads the
offset and addend of each 24-byte RELA record from the mapped table.
At every bias and for any initial cursor, the stores reach exactly
the rebased sites and leave the intended words there. The proof uses
the loader's word-indexed memory and wraps addresses modulo 2^64.

[Pic.X86.linked](../verification/LinkPicMachineProofs.lean) starts from
a successful static PIE link. It checks the entry mapping, the prologue
and both pairs of table bounds in the file. A [decoder](../verification/LinkPicMachine.lean)
reads each loop instruction and its branch displacement.
[Loop proofs](../verification/LinkPicMachineLoops.lean) relate the
resulting instruction trace to the same stores. `X86.read_only` checks
every byte of each store against the code and both tables, including
unaligned sites and rebased ranges that wrap. The final near jump
reaches the selected user entry at the given bias with the original
stack pointer and %rdx. An image without relative relocations goes
directly to that entry. The combined runtime path uses the same check.

The model covers these instructions, the flags used by their branches
and the mapped, word-indexed memory above. It assumes ordinary readable
tables and writable destinations. It omits faults, concurrent writes and
kernel setup. Native execution tests those assumptions on Linux.

For all three table combinations, an assembly test sets %rdx to the
initial stack pointer and %r8 to an invalid cursor, then jumps to the
original bootstrap. The user entry checks %rdx, the stack argument count
and the relocated pointers at both a negative and a positive bias.

From the repository root run

```sh
python3 verification/link_pic.py "$ref" --bald target/debug/bald-elf
python3 verification/link_pic_large.py "$ref" --bald target/debug/bald-elf
python3 verification/link_pic_order.py "$ref" --bald target/debug/bald-elf
python3 verification/link_pic_notes.py "$ref" --bald target/debug/bald-elf
python3 verification/link_pic_rela.py "$ref" --bald target/debug/bald-elf
python3 verification/link_pic_languages.py "$ref" --bald target/debug/bald-elf
python3 verification/link_pic_arrays.py "$ref" --bald target/debug/bald-elf
python3 verification/link_pic_repair.py "$ref"
python3 verification/link_pic_alignment.py "$ref"
python3 verification/link_pic_script.py "$ref" --bald target/debug/bald-elf
python3 verification/link_pic_runtime.py "$ref" --bald target/debug/bald-elf
```

The [fixtures](../verification/link_pic.py) run assembly and PIC code
from GCC and, when available, Clang. The [large-model cases](../verification/link_pic_large.py)
exercise `-mcmodel=large` with both PLT policies and audit both fixed
and PIE outputs, including negative slot offsets. They compare static
executions with GNU ld and optionally Bald, and corrupt individual
fields to exercise rejection. They execute
the PIE directly and also force four placements, including one below
the link-time base. These tests change only
the kernel-facing ELF type, entry and segment addresses. The pointer
contents, bootstrap, user code and relocation table stay unchanged.
GNU ld and Bald also link the same objects as interpreter-free PIEs.
For these two controls the fixture independently decodes the RELR
sites, checks their symbol-relative values and applies the load bias
before execution. These files rely on a runtime for relocation. The
Lean-linked PIE performs those writes itself.

The [link-order cases](../verification/link_pic_order.py) use two
GOT loads to reach the owner of a retained record. Section GC removes
an unreferenced function with an unresolved GOT use and its associated
record. Restoring the function must fail the link. Changing just the
association or the section flags must fail the audit.

The [note cases](../verification/link_pic_notes.py) combine an ABI tag,
two contributions to a custom note section and a GNU property. Both
audit modes reject a changed record or segment permission. Only the
named audit checks a change confined to the section header.

The [mixed-table cases](../verification/link_pic_rela.py) exercise an
even pointer site two bytes past an eight-byte boundary next to an odd
site. They also replace the file contents of explicit targets with a
sentinel before loading.
The program checks the relocated values and neighboring bytes. This
catches a bootstrap that adds the bias to the old word at a RELA site.
Another case puts a negative addend beside two missing weak references.
It checks the signed RELA record and rejects a change to just its addend.
The [stripping tests](../verification/link_pic_strip.py) check the
dynamic tables before and after removing static symbols with GNU and
LLVM tools. When LLVM objcopy is available, they also remove the
section directory and execute the result.

The [C++ and Rust fixtures](../verification/link_pic_languages.py)
use G++ and rustc without a language runtime. The C++ object contains
a pointer to the address point inside a virtual table. Its first
method slot points to the implementation in a COMDAT group. The
Rust `no_std` object reads a function pointer from a static. The
tests check the initial addresses, the complete RELR site set and
the observed calls with relaxation both enabled and disabled.

The [array fixtures](../verification/link_pic_arrays.py) place a GCC or
Clang constructor between two assembly entries. They run preinitializers
and constructors in forward order and finalizers in reverse order. The
test checks the exact pointer sequence and relocation sites, including
the compiler's GOT slot when relaxation is disabled.

The [script tests](../verification/link_pic_script.py) move a pointer
past the last bit of a RELR bitmap. In one layout the table grows and
the addresses settle. Another layout would shrink the table again.
Both fresh and repair links reject this cycle. The test also moves
a GOT target beyond the reach of a direct displacement and checks
that the retry restores the slot and updates the generated words.

The [repair history](../verification/link_pic_repair.py) changes a weak
winner, switches from fixed to position-independent code, corrupts the
old image and changes the packing and relaxation policies. It compares
each update with a fresh link and runs the repaired images at forced
addresses. It also checks zero-store updates after rejected edits.
