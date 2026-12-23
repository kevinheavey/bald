# bald-validate

Check one x86-64 ELF executable against its ordered objects and regular GNU archives.
Supply the exact objects in command order, including repeated objects. Keep
the files unchanged between linking and checking. The checker reads bytes
and never runs the executable. Neither the library nor the command invokes
Bald, Python or another linker.

```sh
cargo build --locked -p bald-validate
target/debug/bald-validate app start.o left.o right.o
target/debug/bald-validate --gc-sections app start.o left.o right.o
target/debug/bald-validate --reserved relinked-app start.o left.o right.o
target/debug/bald-validate --gc-sections --replaced app entry.o provider.o
target/debug/bald-validate --replaced --history earlier.tsv app entry.o provider.o
target/debug/bald-validate --pie-relr app start.o pointers.o
target/debug/bald-validate --stripped --text 0x420000 --data 0x480000 app start.o left.o right.o
```

Use `--stripped` for strip-all. Both modes require section headers. Set
`--text` and `--data` when those addresses were requested. Otherwise their
observed bases are free within mapping constraints. Addresses accept decimal
or hexadecimal with a `0x` prefix. The library takes the same facts in
`Options` and accepts byte slices via `bald_validate::validate`.

| Exit | Meaning |
| --- | --- |
| 0 | All required checks passed. Counts include BSS and exclude alignment gaps. |
| 1 | The image or its metadata contradicts the invocation or inputs. |
| 2 | Unsupported case or invalid input object. |
| 3 | Command usage or file error. |

Treat every other outcome, including a timeout, as a failed check.

Put `--json` first to emit one `bald.validate.v1` record with the same exit
code. Only `verified` supplies final-image `counts`. `stages` and
`verified_totals` describe the accepted prefix even on failure.
`failed_stage` is one-based. `malformed_input` is a zero-based operand index.
For incremental extensions, per-stage `extensions` subdivides the mapped
section into live, newly reused, retired and unused bytes relative to
this history. Do not add these bytes to the enclosing load totals.
`observed` reports selected input relocations before collection and load sizes
separately. Missing measurements are null. Replay lists capture hashes oldest
first and numbers failures from one. For final links, the sum of
`counts.checked_relocations` by source ELF type and disposition equals
`counts.relocation_fields`. Both rows of a relaxed TLS pair count. Unwind,
dynamic writes and retained records have separate counters.

For a small contradictory replay, run
`cargo run --locked -p bald-validate --example reduce_capture -- NEW_DIR --replay-capture DIR SHA256 [--after DIR SHA256]...`.
This drops publications and expanded arguments while preserving the failed
image and exact diagnostic. The synthetic fixture in `NEW_DIR` contains
only surviving inputs and lookup evidence. Pass the `validator_args` array
from `regression.json` to `bald-validate`, or run `relative_validator_args` from
the saved directory after moving it. `retained_stages` indexes the original
ordered pins from one. Keep the original pins separately.

## Linux x86-64 V1 scope

The Rust validator is an independent test-time check of **one successful
native link**. Choose a profile below. For a real build, preserve the
command, ordered inputs, file lookups and output together. A history needs
every relevant predecessor, in order. Replay establishes only the
properties covered by that profile for the supplied bytes.

| Question | Evidence and limits |
| --- | --- |
| Did this link use the right definitions and values? | Check selected inputs, placements, copied bytes, relocations and the supported generated tables. The static, hosted and replacement profiles below specify which layouts qualify. |
| Did this build use those exact files? | The harness checks lookup order and snapshot digests. Trust the capture process and independent pins. An omitted digest is invalid, while explicit `null` records a failed lookup. |
| Did the program behave correctly? | Execution tests exercise the compiler, loader and runtime separately. The checker assumes trusted source compilation and native objects. Non-allocated DWARF may be excluded and counted separately. |
| Did every link in a build pass? | The [Cargo harness](../../scripts/validator-corpus.md#check-the-native-links-in-a-fresh-cargo-build) pairs the application, build scripts and proc-macro libraries with their captures. A single final-image check cannot certify an entire build. |

The runtime check excludes recognized non-allocated DWARF sections, including
`.debug_pubnames`, only after checking section headers, symbols, relocation
bounds and isolation. RELA and explicit-addend CREL tables must account for
every field without overlaps. A zero-addend 64-bit address in `.debug_info` or
`.debug_addr` may name an external symbol. Its symbol table entry and all
runtime references still participate in resolution. The embedded debug checker separately verifies the
relocated contents.

[Smoke CI](../../.github/workflows/validator-smoke.yml) checks the Cargo
graph and the source paths Cargo lists for the two binaries. This catches
direct source inclusions across the boundary as well as crate dependencies.
It cannot detect copied algorithms, mistakes shared by independent code
or incorrect assumptions about the ABI. [Deep validation](../../.github/workflows/deep-validation.yml)
exercises histories and compiler-driven links. The [Mold replays](../../scripts/validator-corpus.md)
track scalability separately.

## Checking an actual linker command

```sh
# Run in the original working directory with unchanged files.
target/debug/bald-validate --invocation ld.bfd --no-incremental --build-id=none -static -e _start -o app start.o -Lfirst -Lsecond -lprovider
# The digest is the separately preserved SHA-256 of the snapshot manifest.
target/debug/bald-validate --replay-capture moved "$pin"
```

The first command interprets the arguments without invoking the linker. The
second reads [frozen inputs](../bald-validate-capture/README.md), including
response files, missing earlier library candidates and external thin archive
members. Replay reconstructs the invocation using only those recorded
lookups. Both forms reject output options that were recorded only for
inventory. Choose the layout explicitly. For [static replacements](#captured-static-replacements),
use `-static --incremental --eh-frame-hdr` and keep the output unstripped.
A valid digest alone cannot establish that the current inputs produced
the executable.

Static `-T` scripts support ordered `SECTIONS` rules for ordinary code,
read-only data, writable data and BSS. Outputs can have custom names,
numeric addresses and power-of-two `ALIGN` expressions. A selector such
as `*(.text .text.*)` preserves input order. Separate selectors such as
`*(.text.hot*) *(.text*)` give the first match priority. Patterns support
`*`, `?` and bracket classes. File patterns match direct object basenames.
The checker accounts for `SORT`, `SORT_BY_NAME`, `SORT_BY_ALIGNMENT` and
`KEEP` during garbage collection. It places unclaimed sections by name
and driver-specific ordering, then checks order, addresses, alignment,
padding, permissions and each contribution. A leading `ENTRY(_start)`
selects the entry symbol. Without an explicit entry GNU uses the start
of `.text` (zero if absent) and LLD uses `_start`.

This layout grammar excludes general expressions, `MEMORY`, `PHDRS`,
archive-member patterns, folded code, mergeable sections and TLS.
Outputs must preserve section type and permissions and satisfy the
same load-page checks as other static executables.

For embedded DWARF, check every supported relocation against its selected
definition, including code and data addresses, module-relative TLS offsets,
discarded-section tombstones and references to other debug contributions
or merged strings. Debug references never keep runtime sections alive.
The exclusion counters describe the runtime pass. Separate debug files
have their own checker.

Both drivers accept `--compress-debug-sections=zlib`, `zstd` and `none`
on supported executable, PIE and shared-library layouts, including
incremental executables. The final switch controls the codec. The checker
bounds expansion by the selected files, validates headers, streams and
alignment, and checks whether raw sections would have shrunk. Build the
validator and linker with matching `native-zstd` settings (enabled by
default on GNU/Linux). Encoder sizes can differ at the shrink threshold.
The validator decodes zstd with the Rust reader in both builds. The evidence
covers relocation values and intervening bytes. It does not certify the
source-level meaning of DWARF expressions or debugger behavior.

## Contract

On Linux x86-64 the checker accepts System V and GNU ELF identification
with ABI version zero, zero identification padding and no processor flags.
Later GNU ABI extensions are unsupported.

Use little-endian ELF64 ET_REL inputs, static ET_EXEC output by default, ordinary
input-order layout, separate page mappings and `_start` in text. For Bald
use `--no-incremental --build-id=none -static -e _start`. The test driver
must supply the intended mode. The checker cannot infer all original flags
or prove it received the correct files.

* Ordinary output families `.text`, `.rodata`, `.data.rel.ro`, `.data` and `.bss` are in
  scope. Check aligned contribution placement, load permissions and extents,
  section-to-file mapping, BSS zero fill and entry. Check all unchanged input
  bytes and all non-overlapping RELA fields. Padding bytes are unconstrained.
  In hosted links with section collection, a zero-addend `R_X86_64_NONE`
  record in code can retain a defined function or object. Count these
  records under `gc_edge` and compare all bytes at their offsets.
* For each ordinary global name require the unique strong definition or the
  first weak definition. Combine default, hidden and protected visibility
  from references and definitions. Undefined weak references resolve to zero. Local
  references use the defining file and symbol index. In unstripped images
  check input global definitions and retained named local symbols, including
  repeated names. Extra linker-defined names are outside the claim.
* Decode x86-64 64, PC32, PLT32, PC64, 32 and 32S fields from the image
  with their ABI widths and signedness. PLT32 binds directly. Compare the
  reconstructed target with the input-derived definition. A matching output
  symbol cannot excuse a misdirected call.
* Absolute 8 and 16 fields and signed or bitfield PC8 and PC16 fields must fit before truncation. PC8 is
  signed. GNU accepts the full bitfield range from −2ⁿ through 2ⁿ−1 for
  the other three. LLD accepts signed PC16 and either signed or unsigned
  absolute values. Without a captured driver, the LLD limits apply.
* Static and standalone PIE `R_X86_64_SIZE32` and `R_X86_64_SIZE64` fields use the winning
  input definition's size plus the signed addend. For COMMON, use the
  largest surviving declaration. GNU mode checks unsigned 32-bit range
  and LLD mode checks signed range. The path-only command uses the LLD
  range. Defined TLS sizes are independent of the template address.
  Static unresolved weak declarations with zero size contribute zero.
  Static IFUNC references require the input resolver's IPLT entry even
  when the only use is a size field.

* Check x86 GNU property reduction across the selected input objects before
  section GC. Combine masks by union across notes within one object.
  Across objects FEATURE_1_AND intersects, including absent masks as zero.
  GNU_PROPERTY_1_NEEDED indirect access combines by union. Require the
  single resulting note or its omission and matching note and property headers.
  Check the union of x86 ISA-1 needed masks and the Linux ABI tag
  including its note header. Forced features are unsupported.
  A hosted shared library may place a Mozilla toolkit timestamp immediately
  before the GNU build ID. Check the original note bytes, timestamp format
  and exact extent of their combined read-only `PT_NOTE`. Hosted LLD
  executables may have a Crashpad note between the Linux ABI tag and
  build ID. Check its header, position and single PC-relative
  64-bit descriptor against the input relocation and resolved target.
* Require a read-only-after-relocation prefix for `.data.rel.ro`, including
  page rounding and no ordinary writable data in the protected range.

* For static targets including unresolved weak names, check GOTPCREL, GOTPCRELX and REX_GOTPCRELX
  at instruction boundaries decoded with iced-x86. Accept addend −4 and
  allow −5 for an unrelaxed CMP, TESTB or PINSRQ with a trailing immediate.
  RIP-relative MOVQ, MOVSD, MOVHPS, PUSH, CMP, TESTB, CMOVcc and PINSRQ slot reads must
  preserve their opcodes and any immediate and address a verified eight-byte slot. Check the original
  instruction, its direct rewrite or indirect slot, exact effective target
  and every unaffected byte. Account for all generated slots including
  incremental spare capacity. Other rewrites are unsupported.
  Captured full executable links and standalone incremental static links
  honor the final `--relax` or
  `--no-relax` setting. When disabled, GOTPCREL(X) loads and indirect
  branches must keep their slots. TLS model transitions are checked separately.

* Static links and standalone PIEs check GOTPC32 and GOTPC64 against the GOT anchor,
  GOTOFF64 and PLTOFF64 against direct targets, and GOT32, GOT64, GOTPLT64
  and GOTPCREL64 through their aligned slots. An offset to another valid
  slot must still lead to the right input definition. Standalone PIEs require exactly
  one RELATIVE or packed RELR adjustment per live local slot. The first
  GOT PLT word names the dynamic section. PC8 and PC16 displacements
  between local definitions survive load bias, as do absolute narrow
  fields referring to absolute definitions.

This profile excludes general code folding, TLS,
LTO, custom scripts, unlisted generated sections, dynamic imports and sectionless
images. A pass does not certify arbitrary ELF metadata, loader behavior or
execution. The binary reader uses the low-level ELF API of `object`. No
validator package uses Bald's parsers, resolver, layout or relocation code.

The native-only GNU profile accepts GCC's usual initial `-plugin` and
`-plugin-opt` sequence. It requires the installed GCC plugin and wrapper
from the same directory and matching linker operands for pass-through
libraries. A capture saves both tool files. The checker trusts the compiler
toolchain's native-only contract and never loads the plugin. Reject LTO
objects, including unselected archive members, before checking the image.

## Static musl executable

Run this on x86-64 Linux with musl-tools installed. Override
`BALD_INTERNAL_TEST_MUSL_CC` for another musl-gcc location.

```sh
cargo build --locked --profile ci-test -p bald-validate-capture --example link_snapshot
BALD_INTERNAL_TEST_GC_LINKER="$PWD/target/release/bald-elf" \
BALD_INTERNAL_TEST_SNAPSHOT="$PWD/target/ci-test/examples/link_snapshot" \
    cargo test --locked --profile ci-test -p bald-validate --test musl -- --ignored
```

The tests compile C programs with GCC, musl's normal startup files, the
compiler runtime and libc. The link runs once in GNU mode with GCC's
normal linker plugin options and with fork and incremental paths disabled. Replay uses the captured temporary
object after the compiler has removed it. GNU placement handles unlikely, exit, startup and hot code before
ordinary text, and writable `.data.rel.local`.
Check GCC's empty clone table markers and the final unwind terminator.
Mutations change the entry, a live libc instruction, a string, a GOT word
and the destination of the call to `puts` or `printf`. Execution is a separate smoke
test. Coverage depends on the SDK's generated inputs. The printf case also
checks a floating-point constant in a pool with mixed widths. Fixed atoms
(2, 4, 8, 16 or 32 bytes) require a unique aligned occurrence and must
not overlap. Only necessary zero alignment padding between blocks is admitted.

## Identical code folding

```sh
target/debug/bald-validate --icf=safe app entry.o a.o b.o
target/debug/bald-validate --icf=all --keep-unique=process app entry.o a.o b.o
```

These modes check unstripped static links of ordinary code and data with
one movable body per nonempty code section. A selected global or weak
function spanning the section can propose a placement. For standalone
links a zero-size function or untyped label at offset zero can also
supply the address. The input section always supplies the extent.
Functions at a shared address must agree on size,
bytes outside relocation fields, and the type, position and target of
each field. Code targets may identify the same position in another shared
group, including a cycle. Data targets must identify the same input
section and offset. Check each group independently, then check every
original contribution and field against the loaded bytes. Counts still
include every folded input. No particular pair has to be folded.

Safe mode relies on LLVM's `.llvm_addrsig` compiler contract. It preserves
the selected address of each listed symbol and conservatively treats all
symbols of objects without the table as significant. This also applies
to undefined references resolved in another object. Decline a safe fold
if a live code or data reference lacks the shape of a direct call or jump.
Decode instruction boundaries from each function start in both the input
and the output. This does not prove the compiler's metadata correct. In either mode, repeat `--keep-unique=NAME` to preserve
specified global functions. The same options work with `--invocation`.

Outside folding mode, a detached `.llvm_addrsig` table with `sh_link=0`
can carry stale indices after symbol stripping. The checker requires
an isolated, excluded table of complete nonzero ULEB128 records. It
never uses these indices to justify sharing storage.

After COMDAT selection and optional section GC, folded functions must agree
on all unwind records, including resolved exception handlers and tables.
The profile excludes incremental layouts, merged and TLS sections, startup fragments and arrays,
GOT rewrites, absolute and common definitions, and retained relocations.

For hosted executables, invocation and snapshot checks accept `--icf=all`
on full, unstripped LLD links. Whole-function symbols can propose shared
addresses. Distinguish file-local and hidden functions by extent and
visibility. For repeated file-local rows with no global definition, try
the symbol-table order and verify each candidate's bytes, references
and exact symbol multiplicity. Ordinary placement still packs each
representative with the remaining code, including startup fragments.
Members of a folded class must agree on `SHF_GNU_RETAIN`. An output
retain flag requires a corresponding live retained input.
In a folded body, PLT and GOT references to an import must agree on the
name, binding, type and addend. For regular GOT and dynamic TLS references,
the definition offset and addend must agree separately. References to
pooled literals may start at unrelated input offsets if the full atom,
element width, string flag and effective offset agree. Each member still
needs independent checks of the pool placement, relocated fields, slots
and TLS sequences.

Hosted LLD retains the first member of a folded class and raises its
alignment to the maximum requested by any member. Check that position
in the ordinary file order even if a later object requires the stronger
alignment.

Hosted LLD may also fold read-only objects and relocation-bearing
tables in `.data.rel.ro`. A full-size local output symbol, a PC-relative
code reference or an absolute pointer in a read-only-after-relocation
table can propose a location. Check the representative against the
ordinary placement order and reject folds of publicly defined objects. Compare the bytes and relocation targets of every member.
A folded pointer occupies one address, so require exactly one loader
write there while checking each input field against the shared bytes.

## Section garbage collection

Pass `--gc-sections` only when the linker was asked to collect sections.
The checker starts with the winning `_start` section and allocated sections
marked `SHF_GNU_RETAIN`. It follows input RELA records through the selected
definition of each name or the referenced local section. A detached cycle
is dead even when every member has an incoming edge. Unresolved weak names
add no edge. An unresolved strong reference in discarded code is harmless.
Duplicate strong definitions are checked across all selected objects.

Placement, contribution counts, byte counts and relocation coverage refer to
the resulting live set. Unstripped images must also omit discarded definitions.
Ordinary inputs may use per-function and per-data suffixes such as
`.text.stage0` and `.rodata.table`. Group surviving inputs by output family
in object and section-table order, respecting individual alignments.
LLD executables and shared objects can align a file's first contribution
to its strongest live member. Verify every intervening padding byte and
the resulting extents before checking symbols and references.
Special ordering classes such as `.text.hot` remain out of scope.
Before resolving symbols the checker selects the first COMDAT group per
signature. It checks group membership, associated relocations, reachability
of the entire winning group and supported link-order metadata.
A hidden object or function definition in a discarded copy still restricts
the winner's visibility. GNU unique objects and TLS definitions require
a selected data group without competing definitions. TLS signatures must
fit their member's template. For hosted executables with `--export-dynamic`, the
validator checks the exact GNU unique binding, address and size of exported
objects. Dynamic exports of GNU unique TLS symbols remain unsupported.
The supported startup roots include `.init`, `.fini`, winning hook
definitions and preinit, init and fini arrays. Verify pointer order by
priority and input order, generated bounds and stack declarations. The
invocation profile also checks the driver's stack convention and explicit
stack overrides. Fragment-level GC remains outside this profile. Input section identities use object occurrence and section
index. A stripped image can establish only observable equivalence when two
different inputs would produce the same bytes and addresses.

## Merged read-only data

After ordinary `.rodata`, the checker accounts for every string,
fixed-width constant and alignment gap. The inventory includes all
live input copies, even if several share one output address. It checks
one-, two- and four-byte string terminators and constants of 2, 4, 8, 16 or
32 bytes, including packed constants. The separate `rodata.cst32`
section has its own extent and alignment checks.

For byte strings with a common alignment, an omitted string may use one
unambiguous aligned suffix. Mixed pools require whole values. The checker
can reconstruct the whole pool in FxHash class order, then by first input
occurrence. The 32-class layout requires a nonzero value in every class.
The 16-class layout groups classes 0 and 16 together, 1 and 17 together,
and so on. It requires nonzero values whose order distinguishes the two
layouts. Each class starts on its strongest alignment.
A constant and a string may share a slot only if the complete bytes
including the terminator match and the slot meets both alignments.
This check accounts for the complete extent and every zero-filled gap.
If constant alignment makes an empty byte string ambiguous, the checker
also tries the ordered layouts below before reporting it as unsupported.

For other mixed layouts the checker requires disjoint values.
The checker matches exact bytes and alignment before reading dependent
fields. A byte that can belong to only one value forces its location.
Copies at different alignments must have distinct alignment requirements.
Within an ordered run, independently placed neighbours can distinguish
otherwise identical spellings and zero values from padding. A named zero
object may also propose a slot if its bytes, alignment and neighbours
agree.

For a mixed pool with an unnamed zero hidden in padding, one more profile
can establish its location. All independently located atoms must be in
strict order by the 32 classes given by FxHash bits 32 through 36, then
by first input occurrence. The observed order must rule out the smaller
16-class layout. Each proposed zero must fit a separate aligned gap and
end at an independently placed neighbour in the same class. Check every
gap and the complete extent before reading any reference. Hashes classify
atoms only. Exact bytes establish content. Unresolved ambiguities remain
unsupported.

Section-symbol addends select an input position before merging. Label
addends apply after placement. A 64-bit RIP-relative LEA on a local
byte-string label may compute a one-past-end pointer or a lookup base
before the first string at offset zero. LEA may also address the exact
end of a local or hidden global object occupying a whole atom. Each requires
an independently placed label and checked address arithmetic.
For a RIP-relative MOV or LEA
using a section symbol, both the addend and the position after the
four-byte PC bias must select the same atom. A LEA may form the end
of a section consisting of a single four-byte constant. For local
labels, the PC bias includes the trailing immediate in SIMD comparisons,
PINSRW, SHUFPS, SHUFPD, INSERTPS, BLENDPS/PD, PBLENDW, VINSERTI128, VEX blends, EVEX
broadcast compares and ternary logic, PCLMULQDQ and word comparisons. Separate
checks cover row-relative offsets in LLVM switch tables and dedicated
`.rodata.<name>.rel` arrays. The latter must have a PC32 relocation
for every four-byte row, with the row offset canceled by the addend
for each named target. In a switch table of end pointers, the remaining
addend must exactly equal the size of the named local object.
A live LEA can identify an embedded switch table whose first row
targets a pooled string or a single NUL-terminated string in its own
read-only section. When discarded COMDAT code takes the address of a live table in ordinary
`.rodata`, require a dense PC32 array through the end of the section.
The first row identifies the pooled string section. Every subsequent
row must name a local object in that section and cancel its row offset.

The [pool proofs](../bald-validate-pool/src/lib.rs) cover two predicates.
For 64-bit offsets and power-of-two alignments, candidate subtraction
agrees with signed 128-bit arithmetic. Given candidates sorted by start
and the two greatest prior ends, one sweep step identifies each uniquely
covered byte until the next start. Kani rejected separate changes to use
wrapping subtraction and to drop a longer range's tail after a nested
range. Whole-pool placement is tested separately.

## PIE without imports

Use `--pie` for RELA or `--pie-relr` for packed relative relocations with
unaligned exceptions in RELA. This profile assumes a loader rebases
the image before entry. It requires ET_DYN without a PT_INTERP, dependencies,
external symbols, fixed bases or re-placement. For a fixed-slot incremental
image combine `--reserved` with `--pie` or `--pie-relr`. Check the unused
capacity following each dynamic relocation table as zero bytes, including
the tail of a load segment. The checker verifies
the dynamic tables and pairs each relative write with a retained input
pointer or a live, independently checked local GOT slot. It checks both the pre-bias field and the RELA addend or expanded
RELR site. The dynamic count reports these same pointers separately.
For captured invocations, writable pointers to undefined weak names
may also bind to zero or require symbolic loader writes. The checker
derives that choice from the driver and explicit weak policy, and verifies
the symbol and each relocation addend. Absolute constants require no
rebasing. Tests model aligned load bases across 32-bit boundaries and near the top of the lower canonical range. The checker does not run a loader.

## Large-model fields and dynamic sizes

For shared objects and hosted executables, check GOT32, GOT64, GOTPLT64
and GOTPCREL64 against the slot selected by the input reference. A local
slot must contain the address of the selected definition and receive a
matching rebase in a position-independent image. Imported and preemptible
references must reach the checked dispatch slot for the correct dynamic
symbol. GOTPC32 and GOTPC64 require the assembler's GOT marker. GOTOFF64
and PLTOFF64 consume offsets from the same anchor. The shared-object
profile also checks local PC8 and PC16 displacements.

A local SIZE field uses the winning definition's size. For supported
writable SIZE32 and SIZE64 imports and preemptible definitions, require
zero file bytes and a RELA write with the input's exact width, destination,
symbol and signed addend. Account for the actual four or eight bytes in
the overlap check. Dynamic writes into executable code and mixed layouts
outside the supported dispatch and TLS profiles remain unsupported.

## Static dispatch and TLS

The [extended-field tests](tests/command_options.rs) cover AMD64 types
44 through 51. Check REX2 initial-exec MOV rewrites, the RAX descriptor
address and its paired call, including the exact replacement prefixes,
destination and call padding. CODE_5 and CODE_6 fields are checked in
unrelaxed forms. Check their displacement against the verified slot and
preserve the surrounding instruction bytes. The checker does not assign
semantics to arbitrary extended instruction prefixes. Shared descriptors
use the GNU lazy resolver or LLD's eager pair of protected GOT words.

For the supported GNU layout, check each live IFUNC reference against
the stub, the writable slot and the IRELATIVE record for the input-derived
resolver. Require ENDBR64 exactly when the image advertises IBT and
check the jump from its actual instruction end. The resolver's return
value depends on the runtime. Check static TLS initialization, zero-fill,
alignment, symbol offsets and local-exec fields, including the supported
initial-exec MOV rewrite. For zero-filled TLS, accept minimal alignment
or align each file to its strongest live zero-filled TLS section.
Check both the section extent and the complete TLS segment in either
case. See [IFUNC](tests/ifunc.rs) and [TLS](tests/tls.rs).

## Ordinary unwind records

The x86-64 checker accepts DWARF32 common information entries (CIEs)
of versions 1, 3 and 4 with `zR`, `zRS` or `zPLR` augmentation. It expects
RIP as the return register and 32-bit PC-relative code pointers. Version 4
requires eight-byte addresses and no segment selector. The checker reads
the code alignment as unsigned LEB128 and the data alignment as signed
LEB128. Both must fit in 64 bits. It checks the original encoding, including
padding, even when two encodings represent the same value.

Each live frame must describe the correct code range and preserve its
unwind instructions. GNU ld may shorten a CIE or ordinary frame by four
trailing no-op bytes for alignment. Two folded input functions may
differ by four such bytes when the assembler pads the last frame in a
section. In both cases the checker must establish that the retained
instructions end at an opcode boundary. An unwind record
never makes code live. The report counts these records separately.
A zero-range input frame can be omitted only for an empty executable
section named by its section symbol, with a checked PC relocation to
offset zero, no handler and no range relocation. It contributes no live
PC, and a fresh link must omit the record from both output tables.
Signal-frame markers must survive linking.
For the supported C cleanup and C++ catch records the validator locates
the personality and LSDA fields from the decoded headers and checks their
relocations, call-site ranges and type references against live code and
data. An indirect type pointer can share `.data` with other objects.
Each referenced cell must have one complete, aligned address relocation.
When the relocation identifies a local section, the validator requires
a matching local typeinfo object spanning that section.
See the [frame tests](../bald-validate-frames/tests/frames.rs) and
[exception tests](tests/exceptions.rs). Compiler correctness and general
exception handling are outside this check.

## Incremental PIE clients

`validate_client_with_layout` accepts the link options and requires PIE.
Set `reserved` for fixed text slots and incremental GOT and relocation
capacity. Use `pie: Some(bald_validate_pie::Mode::Relr)` for
`-z pack-relative-relocs`. The default format is RELA. Each writable
input pointer must have exactly one corresponding loader write.
Packed bitmaps may coexist with a RELATIVE prefix for odd
sites and a suffix of imported GOT writes in the same image.
Pass `Options { reserved: true, ..Options::default() }` to
`validate_library` for providers using fixed slots. The active dynamic
rows must name the exact imports, slots and PLT entries. Check the
zero-filled GOT tail and the reserved gaps after `.rela.dyn` and
`.relr.dyn` separately.

For unstripped incremental PIEs with an unwind
search table, use `replaced` in place of `reserved`. Every live contribution
needs a checked symbol anchor. Verify any extra PT_LOADs and the unused
space around the unwind tables. If a smaller table leaves retired rows, use
`validate_client_history` with the older images and inputs in order. The
provider set and options must be unchanged. The earlier stages must all
pass before the validator accepts any unchanged bytes outside the active
table.

A re-placed LLD-style PIE may leave a single near jump at an old entry.
Require a previously checked whole strong function there, or a previously
checked jump from that slot, and a moved body of the same name. The rest
of the retired range must contain only trap padding. Only direct PLT32
calls and jumps decoded in both input and output can use this route.
Function pointers still need the current definition's address.

For the glibc runtime prediction, a version with SysV hash zero uses
unversioned lookup, even when it has a nonempty name. The link must still
require the correct named version from the provider. The [composition
tests](tests/composition/mod.rs) check both binding modes against glibc
and reject a coordinated change to the required name and hash.

The [history test](tests/dynamic_history.rs) uses a fresh process for
each edit with two versioned providers. It checks every successful image,
including full fallbacks, then executes each client as a separate loader
probe. Two histories use lazy and immediate binding. They change
a function pointer, an import, dependency order, a symbol version and a
provider TLS size. Two further histories move a pointer with and without
packing. Negative checks restore an old GOT word, GNU hash row or RELR
bitmap and independently damage each spare area. Run on x86-64 Linux with
an executable temporary directory.

```sh
BALD_INTERNAL_TEST_GC_LINKER="$PWD/target/debug/bald-elf" \
    cargo test --locked -p bald-validate --test dynamic_history -- --nocapture
```

The [hosted application history](tests/hosted_service.rs) runs GCC and
Clang with glibc and the GNU driver. It checks each incremental DSO
against its input object and version script, and checks that the
client links the same provider bytes. Editing only the provider body
changes the loader probe's result and leaves the prior executable
valid. Changing the required version, SONAME, TLS initializer or
extent, leaf function or eager binding policy invalidates it. The
test also checks no-op restarts, full fallbacks and the next patch.

Another history links two TLS providers at module-relative offset zero.
Check initial-exec and general-dynamic references from both compilers
and GCC's TLSDESC sequences. Changing only a provider's initializer,
extent or alignment invalidates its old image. The executable can remain
valid because it names the module symbolically. Swapping the two loader
symbol indices must fail, even though each offset is still in range.

```sh
BALD_INTERNAL_TEST_GC_LINKER="$PWD/target/debug/bald-elf" \
BALD_INTERNAL_TEST_SNAPSHOT="$PWD/target/ci-test/examples/link_snapshot" \
    cargo test --locked -p bald-validate --test hosted_service -- --ignored
```

The [dynamic generator replay](../bald-test-support-fuzz/examples/fuzz-incremental-dynamic/validation.rs)
checks thirty-two saved prefixes with GCC and Clang. It uses the original
compiler options and link commands. The generated DSO is a trusted input
whose lookup tables are checked. Its unconditional dependency must remain
present before the program imports its first symbol. Verify each cached
and scratch image independently. Check the previous image against the new
inputs as well. A hidden symbol changing from strong to weak with the
same body and no competing definition still has a legal prior placement.
Two edits to discarded functions likewise leave the old image legal,
even when one adds a reference to a new import. Setting SHF_GNU_RETAIN
on the referring function makes that same image fail. All other
previous images in the saved prefixes must fail. The replay
covers regular and thin archive edits under one unconditional leading
provider. The provider has no undefined symbols and its definitions
must be disjoint from all objects, even unselected members. Check
transitive pulls and the loss of both members after the entry drops
its reference. Substituting a stale thin member of the same length
must fail the byte check. Also check import addition and removal, data via the
GOT, function calls via the PLT, ordinary byte changes and packed C
function-pointer tables. Independently corrupt an encoded loader site
and the pointer stored at the site. Five prefixes also edit the
executable’s own TLS module, including a zero-filled variable becoming
initialized and GD pairs becoming local-exec sequences. Check the
template, thread offsets, and any unused resolver declaration. A moved
template may occupy the tail of an otherwise empty, RELRO-protected
GOT reserve. Require a verified prior image and compare all other bytes
of that load, including the retired initializer. Overlapping file ranges
and unprotected templates are rejected.

```sh
BALD_INTERNAL_TEST_GC_LINKER="$PWD/target/debug/bald-elf" \
    cargo test --locked -p bald-test-support-fuzz --example fuzz-incremental-dynamic \
    -- --include-ignored --nocapture
```

## Shared library providers

A captured `-shared` link requires a SONAME, explicit hash style, no
entry and selected relocatable objects. The checker handles section GC,
COMDAT selection, unstripped ICF, mergeable data, startup arrays, unwind
records and supported local and preemptible references. It checks binding
under `-Bsymbolic` and `-Bsymbolic-functions`. Debug bytes are excluded.
Check every contributed byte, the dynamic symbol table, visibility,
version aliases, the supported exact-name version script, and loader
lookup through the requested GNU or SysV tables. The API
`validate_library` returns the checked library for client tests.
The claim covers dynamic exports. It excludes the static symbol table's
naming convention for private aliases.

## Extended section numbers

For large x86-64 relocatable inputs, read the section count and section
name table index from the null header when the ELF escape values request
them. Check each extended symbol index against the corresponding
`SHT_SYMTAB_SHNDX` row. Real sections numbered `0xfff1` and `0xfff2`
keep their section-relative addresses even when another input defines
absolute or COMMON symbols. Large inputs with absolute definitions
other than file labels, or with COMMON definitions, remain unsupported.

## Compact object relocations

For x86-64 ELF64 objects, the validator accepts explicit-addend CREL
tables alongside RELA. It decodes symbol, type, offset and addend deltas
without using the linker, checks group membership and derives the number
of live fields from the advertised record counts. Truncated records,
out-of-range symbol references and trailing bytes fail the check. This
support does not extend to compact dynamic relocations in the output.

## Hosted executables

The [C and C++ tests](tests/hosted_dynamic.rs) and [Cargo
test](tests/hosted_rust.rs) check complete native links from captured
compiler invocations. They exercise CRT startup, archive selection,
GC, executable exports, interposition, symbol versions, exception
tables and dynamic relocations. The Cargo fixture catches a Rust panic.
See [capture instructions](../../scripts/validator-corpus.md) for larger
targets and measurement runs. A separate execution probe supplements
the byte and relocation checks.

A copied object can have both direct and GOT references in one executable.
The checker requires direct fields to address the copy and GOT references
to address the same symbol's `GLOB_DAT` slot. LLD can interleave those
writes with imported pointers and `COPY` records. Each write needs an
independently derived destination, width and symbol.

For an unresolved hidden weak hook in an LLD shared object, each
guarded PLT32 reference must resolve to zero. A GOTPCREL comparison
or unrelaxed REX_GOTPCRELX load must read the hook's own zero word.
Exclude that word from both RELA and RELR adjustments. Check that
retained symbol rows have local binding and hidden visibility, and
that collection removes hooks with no surviving references.

For an executable with `--wrap=foo`, the [command tests](tests/command_options.rs)
check archive selection of `__wrap_foo` and resolution of `__real_foo` to
the original provider. LLD also redirects references through an object's
own default-visible global function definition. The checker preserves
the definition and resolves each affected relocation through the wrapper.
Versioned wrapped references remain unsupported.

In hosted LLD executables, an isolated default function alias such as
`foo@@V` can satisfy an ordinary reference to `foo`. The checker verifies
the archive index with the original names before selecting the default.
It rejects competing regular definitions, multiple defaults, explicit
version demands and shared libraries that mention the alias family.

The checker places Clang's `xray_instr_map` and `xray_fn_idx` in code
address order. It verifies the text association, record bytes, PC-relative
relocations and requested registry boundaries. LLD collection follows
the owning code. GNU collection with XRay is outside this profile.

For hosted LLD links with garbage collection, identifier-named code and
data sections use the same liveness graph as ordinary contributions.
`SHF_GNU_RETAIN` roots an input even without a reference. A live reference
to a synthesized `__start_` or `__stop_` boundary keeps all winning parts
of that section under the default `-z nostart-stop-gc`. The checker
derives permissions from the live inputs, checks alignment, and binds
the boundary symbols to the resulting extent. Code gaps require x86 NOPs
or INT3 bytes. Data gaps require zeroes. Executable and data records
cannot share a section. Empty read-only declarations with byte alignment
contribute no bytes, padding or additional permissions.

In LLD mode without wrapping, a default-visible global function in the
first block of shared libraries can satisfy an earlier ordinary strong
reference before a later archive fallback. The checker rules out an
earlier regular definition and checks the provider's default version.
A default function or indirect function with weak or global binding can
also satisfy plain calls if all regular definitions are weak, lazy and
later than that provider. Other references may still select the member.
The checker also handles the opposite direction. A strong, unversioned
function reference from a shared library can extract an earlier lazy
member when no shared library defines the name. Process these references
in dynamic symbol order, including those from as-needed libraries.
A later archive member may import a shared name when no regular input
can supply it or when a regular definition already won before the first
shared library mentioning that name. A competing member selected on
first encounter must have an independent outstanding demand.
The [selection tests](../bald-validate-archive/tests/selection.rs)
exercise both orders and ambiguous candidates.

For hosted executables, `--export-dynamic`, `-export-dynamic` or `-E` makes the visible
winning definitions in selected objects roots of section GC. The last
enable or `--no-export-dynamic` wins. Exact `--export-dynamic-symbol=NAME`
requests still apply when global export is off. The [export tests](tests/executable_exports.rs)
check functions, data, BSS, TLS, pooled constants and zero-sized CRT
labels. Hidden names stay private. GNU mode also checks the generated
`_edata`, `__bss_start` and `_end` against ordinary data and BSS sections.
The checker requires default visibility for published names and excludes
arbitrary export patterns, absolute exports and COMMON exports. A regular
object can shadow an object of matching size in a single retained shared
library. The library definition must have default visibility and be
unversioned or the default version. A strong library definition requires
a strong executable definition. The checker verifies the unversioned
executable export's binding, size, section and mapped address.

A hosted LLD executable without copy storage can have COMMON objects
at the start of `.bss`. The checker derives the live slots and verifies
each coalesced size, alignment, binding and visibility before placing
ordinary BSS contributions. Hidden objects become local. Default-visible
objects stay global and require section GC to be off. If minimal
alignment misses the BSS extent, the ordinary block starts at the
strongest live BSS alignment after COMMON. Each file then starts at
its own strongest live BSS alignment.

For a nonincremental LLD PIE with dynamic export enabled, an anonymous
version script may restrict the exported definitions to a list of exact
names and trailing-star prefixes. The checker applies the list to the
winning definitions before GC. It requires a final `local: *;` rule.
For example, `{ global: callback; public_*; local: *; };` keeps
`callback` and names starting with `public_` public. A private function
can remain live through a call, but its name must be local. The checker
accepts hash comments and requires whitespace between list entries.

These cases trust the compiler, the supplied shared libraries and the
runtime loader. The validator uses the captured lookup scope. It cannot
predict a different search path, an injected library or the result of an
IFUNC resolver. The reported byte count excludes out-of-scope debug data.
Support depends on the compiler and system library versions.

```sh
cargo build --locked --profile ci-test -p bald-elf -p bald-validate
cargo build --locked --profile ci-test -p bald-validate-capture --example link_snapshot
export BALD_INTERNAL_TEST_GC_LINKER="$PWD/target/ci-test/bald-elf"
export BALD_INTERNAL_TEST_SNAPSHOT="$PWD/target/ci-test/examples/link_snapshot"
cargo test --locked --profile ci-test -p bald-validate \
  --test hosted_totals --test hosted_rust --test hosted_dynamic --test static_cpp --test hosted_vtables \
  --test hosted_tls --test proc_macro --test hosted_ifunc --test hosted_replacement --test hosted_shared --test hosted_service \
  --test glibc --test executable_exports --test pie_local -- --ignored
```

### Rust procedural macros

The [proc-macro test](tests/proc_macro.rs) links a Linux x86-64 library,
checks it, then asks rustc to load it and expand a macro. The GNU profile
accepts full and incremental shared links with section GC, no SONAME and an
anonymous version script naming exactly two Rust exports with the same
crate hash. Other definitions become local after resolution. The checker
compares the compiler's file-only `.rustc` payload byte for byte, checks
the mapped declaration slice and its relocation, and checks both dynamic
symbols. It also checks localized GD and LD thread-local references,
including the module writes and offsets in interleaved GOT pairs.
The test also patches an independently compiled Rust helper while the
macro's own compiler inputs remain fixed. Fresh rustc processes expand
both versions and require the corresponding integer in an array length.

A later, single-use private PC-relative constant can refer to either of
two independently located, byte-identical copies when an over-aligned
input forced a second copy. The field cannot establish the existence of
either copy. The checker still rejects interior or misaligned targets.

This validates the link. Rust metadata semantics, the macro's behavior
and compiler code generation remain trusted. Arbitrary version scripts
and unrelated shared libraries fall outside this profile.

### Shared dependencies in Cargo builds

The [multi-application campaign](../../scripts/validator-corpus.md#follow-a-shared-rust-dependency-and-a-derive-macro-through-rebuilds)
checks every native link in one build using both derive libraries. It
tracks a private CLI edit and a shared archive edit across two executables.
It then changes and restores the code emitted by a private copy of
`serde_derive`. Both macro links use the full shared-library profile.
Three executables must show the current generated diagnostic in both
Cargo builds and separate incremental links made with the captured
codegen units and archives. Replays must reject the preceding image
and individually substituted stale inputs. Unrelated native artifacts
must keep their digests. In the separate `--commit-crash` replay, the
first consumer finishes before the second aborts during cache commit.
The checker validates the interrupted publication, full recovery with
identical inputs, the next replacement and unchanged restarts. It also
checks that the other consumer retains its verified bytes and behavior.

The [ripgrep campaign](../../scripts/validator-corpus.md#verify-every-native-link-across-ripgrep-edits)
follows a CLI edit and a dependency change through dev and release builds.
It checks all native links, exercises the file size filter in each executable
and verifies both reversals. It reports the incremental route separately
from the verdict on each published image.

### Incremental GNU shared libraries

The [shared-library test](tests/hosted_shared.rs) keeps one executable
linked against the original library. It checks a null link, a data patch
and a growing exported function, loading each publication in a fresh
process. The library must have no interpreter or entry point. Histories
require the same SONAME and version script bytes when present.
Script paths may change between compiler invocations.

A moved public function can keep a dynamic entry in `.text` while its
ordinary symbol moves to `.bald.text`. Both inputs must identify the
same strong, default-visible function occupying a whole section.
The validator checks the old slot's jump and trap fill, the new body
and the caller's use of the PLT. In this x86-64 profile the dynamic
symbol covers the five-byte near jump at the original entry and, when
IBT is enabled, its four-byte ENDBR64 prefix.
The ordinary symbol must cover the complete body at its new address.
A body-sized dynamic symbol is rejected even if it fits inside `.text`.
Repeated moves may reuse the verified extension or append aligned
bodies to it. Each forwarding jump must still go directly to the current
same-name body. Retired bytes in the previous extent must trap. The
checker stages new bounds and table evidence until the entire publication
passes. A rejected edit cannot supply evidence for a subsequent one.

A second history moves two exports, shrinks them, then removes and
restores a third. Its original executable checks each publication in a
fresh process, including optional lookup with `dlsym`. The section-count
change covers one changed object with ordinary text sections and a
stable non-code layout. The four relocated loader tables retain their
first reservations. Unused names can persist in an exact prefix of the
last verified string table. Live names, hash entries, symbol records and
references are checked against current inputs. Retired loader bytes and
unwind search rows must match the last verified publication.

The [publication tests](tests/hosted_publication.rs) move functions in
two objects twice, rename and remove exports and check both the original
client and newly linked clients. When a relocated table shrinks, the
retired suffix must match the last checked bytes through the largest
written extent. Space beyond that must stay zero.

When definition sets change together, archive selection supplies the
actual argument position and path for each object. Repeated archives can
share one input buffer. For archive members, also match physical ordinal,
name and regular or thin format. A changed member must retain a strong,
default-visible function spanning a whole ordinary code section. This
keeps two same-named members distinct when growth changes their offsets.
Without this evidence the checker falls back to matching definition sets
and may report an unsupported edit. The match identifies old slots only.
Current references still need independent validation. The thin archive
case patches two external objects without changing the archive, removes
the input tree and rejects either stale external object on replay.

The [winner test](tests/hosted_winner.rs) adds a reference to a strong
archive member and then removes it. Both transitions take full links.
A displaced weak body can remain valid code. A call to it still fails,
even if the symbol table agrees with the wrong call.

For hosted libraries, section GC starts from published definitions,
startup sections and explicit retain roots. The [shared GC test](tests/command_options.rs)
uses `-z defs` (also spelled `--no-undefined`). Every live strong import
must resolve against a retained provider with the required version.
Discarded calls do not require a provider. The loader write checks
enforce `-z text` by requiring writable destinations, including packed
RELR addresses. With `-z nocopyreloc` the checker also rejects COPY
records. Hosted libraries may use `-z pack-relative-relocs` and the
same glibc compatibility check as PIEs.

For hosted libraries with a SONAME, check named version nodes, exact
global and local names, the local `_*` rule and a final local `*`.
The [script test](tests/hosted_script.rs) checks both drivers. GNU emits
an absolute symbol for each node and records optional parent names.
LLD checks parent references in the script but omits both the parent
records and the extra symbols. The [shared zlib history](../../scripts/verify-validator-shared-zlib.py)
uses the upstream version map. The [version tests](tests/hosted_versions.rs)
also cover two direct strong function definitions with the same base
name. The default and non-default aliases must agree with the version
bits and code addresses, independently of row order. Aliases participating
in archive selection or input relocations remain unsupported.

The [transitive lookup case](tests/hosted_transitive.rs) checks a wrapper
and two competing providers in a fixed scope, including dependency order
and a changed set of retained libraries. The [C++ test](tests/hosted_cpp.rs)
moves a virtual method twice while an existing client dispatches to it,
checks class identity and catches an exception. For a preemptible
function pointer the symbol selected for the loader write and the
initial word in the image are checked separately.

For an independently checked client and replacement library,
[upgrade::functions](../bald-validate-provider/src/upgrade.rs) compares
the client's strong versioned function imports for that SONAME with
the replacement exports. A missing name and version can break an upgrade
even when both links are correct. The client keeps its original link-time
inputs. This check does not infer calling conventions, interposition or
general loader search order.

The interruption tests abort before the final cache marker, including
separate runs for shrink, partial regrowth and a second shrink. They
check the published image before recovery and reject an older, once-valid
retired row. A combined test replays eight saved library publications
against both clients after deleting all three build trees. The [application replay command](../bald-validate-application/README.md)
uses an independently retained digest over the event order, roles and
capture pins. Every client must have selected the latest published bytes
at its own link. A version script change starts a fresh history.

Another case shrinks a moved function and removes its sibling after two
growth steps. The original client compares a relocated function pointer
with the loader's lookup and calls the optional export while available.
Redirecting the pointer to a different valid export fails validation.
Run all ten cases with the test-hook build from the interrupted commits
step in
[deep validation](../../.github/workflows/deep-validation.yml).

Multiple functions per forwarded slot, chains of jumps and arbitrary
changes to the set of input files remain outside this case. A library
with neither a following exception table nor a CRT ABI note must end
the unwind reservation at the end of its read-only load.

### Hosted GNU replacements

The [replacement checks](../bald-validate-replacement/src/lib.rs) cover
unstripped incremental PIEs and selected shared libraries with CRT startup objects,
packed text, an unwind index and reserved loads. An identifiable live
read-only copy proposes which file released its old slots. Leading
function symbols propose whole code section moves. The checker requires aligned,
non-overlapping ownership, checked gap bytes and the original instructions
and fields at their new locations. Local references and unwind records
locate moved constants and exception tables. Every use must agree. A
pointer to the retired copy of the right string is still wrong.

For a collected object that gains or loses functions, the
[slot checker](../bald-validate-slots/src/lib.rs) enumerates the live code
separately in the verified cold input and the edit. For a code-only edit,
these sets identify the changed object even without any read-only copy.
Cold sections establish the slot boundaries. A current function needs an aligned anchor in a
released slot or in the checked extension. Unused slot bytes must be
trap fill, with one exception at a vacated entry. A direct caller may
still reach an old strong function through a near jump to the same
whole-section definition in the extension. This requires decoding the
caller before and after relocation and checking the jump target.
Function pointers still require the current address.

The current unwind search table must fit the original reservation.
Removed rows beyond its end must match the corresponding cold rows
exactly. All remaining padding must be zero. The live rows, ranges and
frame contents are checked separately against the current functions.

Run the ordinary capture check first. When a changed merged string or fixed-width
constant leaves its original bytes in the inactive pool, supply the initial
incremental capture and its independently saved manifest pin.

```sh
bald-validate --replay-capture "$edit" "$edit_pin" --after "$cold" "$cold_pin"
```

For a sequence of replacements, repeat `--after` from oldest to newest.
Each predecessor must validate before its retired copies can be evidence
for the next stage. A full fallback starts a new history.

```sh
bald-validate --replay-capture "$second" "$second_pin" \
  --after "$cold" "$cold_pin" --after "$first" "$first_pin"
```

The validator authenticates each capture independently. It can reuse
an immutable input allocation only after checking the new bytes.
The initial check retains ordered views of the selected objects and
the placement evidence. Each edit independently resolves its own
command. The previous image is released before opening the next one.
A failing prior stage is identified by its one-based position among
the `--after` arguments. Keep a trusted record
of their order. The pins identify individual snapshots and cannot show
that a history is complete.

Rust callers can initialize `HostedHistory::start(&initial)` once and
call `history.validate(&edit)` in publication order. A failed stage leaves
the last verified state intact. An independently verified image without
replacement sections becomes the new baseline.

The original pool must retain its extent and contents. A changed string
section can grow and change its atom boundaries. Fixed-width constants
keep the same element boundaries. Check every live copy against the new
input, including its new references. If an earlier copy remains inactive
after growth, require its recorded address, complete contents and owner.
Inactive bytes cannot satisfy a current use. The reported counts cover
the final link only.

The [inactive prefix proof](../bald-validate-merge/src/prior.rs) checks
arbitrary bytes with up to 4 old bytes, 6 current bytes and 8 available
output bytes. A complete current prefix wins. Otherwise only an exact,
strictly shorter old copy can consume bytes as inactive. Kani rejected
mutations that removed current-prefix priority, admitted a truncated
copy or consumed one extra byte. The caller still proves the address,
owner and live placement separately.

See the [small two-edit case](tests/hosted_replacement.rs) and the
[Cargo driver](../../scripts/validator-corpus.md#exercise-incremental-final-links-from-a-cargo-capture).
Ambiguous proposals, new writable loads and arbitrary changes in object
shape are outside this profile.

For hosted DSOs, a local-dynamic reference can name a hidden definition
in another input. Resolve it against the sole live matching TLS definition
and check its module offset including any in-object addend. Multiple
instruction paths can compute the same module base and branch to a
common offset use, including by a backward jump. In executables a
TLSLD pair requires a following DTPOFF32 or DTPOFF64 field. A direct
DTPOFF64 can also stand alone. GNU executable code uses the thread pointer.
LLD code, data and local DSO fields use the TLS template base.
Check every live pair
against the verified resolver or its exact executable relaxation.
A GOT may interleave TLS pairs with ordinary dispatch words. Each
imported global-dynamic pair needs adjacent module and offset writes
for the same dynamic symbol. Local-dynamic pairs use symbol zero with
a zero second word. If the version script localizes a global-dynamic
target, the second word must equal the winning input definition's
module-relative offset. Both words must lie in the protected GOT.

The [TLS history](../../scripts/verify-validator-hosted-tls.py) validates
both shared libraries and the executable after growth, shrinkage, provider
changes and restarts. In the supported layout, the initial TLS template
precedes the constructors and a later one can consume the end of the GOT
reserve. Replay accounts for inactive bytes from verified predecessors,
checks the remaining GOT space and still checks the current TLS fields.
The [shared library case](tests/hosted_tls.rs) combines export edits
with global-dynamic TLS, a stable `.data.rel.ro` extent and protected
dispatch pointers. Two threads check initialization and binding. Equal
offsets in different modules are distinguished by their loader records.

```sh
python3 scripts/verify-validator-hosted-tls.py \
  --linker "$BALD_INTERNAL_TEST_GC_LINKER" --snapshot "$BALD_INTERNAL_TEST_SNAPSHOT" \
  --validator target/ci-test/bald-validate
```

With a linker built using `bald-env/test-hooks`, add `--commit-crash` to
check the published image after interruption and before recovery, then
the fresh link and a no-op restart.

The [minigzip campaign](../../scripts/verify-validator-minigzip.py) uses
the [pinned Debian zlib source](https://deb.debian.org/debian/pool/main/z/zlib/zlib_1.3.dfsg+really1.3.1.orig.tar.gz).
Download it separately. The script checks its SHA-256 before extraction.
Use Python 3.12+, GCC, Clang and GNU make with an executable local file
system that supports incremental links. The destination must be new.

```sh
python3 scripts/verify-validator-minigzip.py \
  --linker "$BALD_INTERNAL_TEST_GC_LINKER" --snapshot "$BALD_INTERNAL_TEST_SNAPSHOT" \
  --validator target/ci-test/bald-validate --zlib /path/to/zlib_1.3.dfsg+really1.3.1.orig.tar.gz \
  --destination /path/to/minigzip-run
```

With GCC 14 and Clang 18 on x86-64 glibc, each history checks seven
final links. After a no-op restart, edit the compression level in the CLI
and the compression strategy inside the archive. Add a `--version` command
and request immediate binding together to exercise full fallback. Restore
the archive strategy, then restart again. The script verifies each captured
link before exercising compression and decompression. It requires a concrete
contradiction for a damaged initial object and for each previous image
paired with the edited inputs. It keeps the captures and their pins.

Repeat the command in another new directory with `--keep-binding` to
require a replacement for the same structural edit while leaving the
binding options unchanged. This profile also damages a prior replacement
with a new manifest pin. The validator must reject that stage even when
the final snapshot itself is intact. With Clang the script also omits
the intervening captures. The cold image alone leaves unexplained
read-only copies, so that replay lacks evidence and must stop.

With a test-hooks linker, add `--commit-crash` to either minigzip command.
Each compiler then checks twelve publications. Capture the interrupted
archive edit before retry, require a full recovery with the same inputs,
restart, change the archive again by replacement and restart once more.
The harness compares compression results, checks decompression and
requires rejection of the recovered image paired with stale inputs.

For [hosted IFUNCs](tests/hosted_ifunc.rs), the checker follows local
resolver identities through the resolver slot and the corresponding
call stub. A preemptible definition in a library still needs the loader
lookup. For an imported IFUNC the checker verifies the provider and
version for calls, GOT entries and writable pointers. Each pointer needs
a matching loader relocation at the expected address with the correct
symbol and addend. Execution of a resolver remains the runtime's responsibility.
The [split debug checks](../bald-validate-debug) make a separate claim
about a matching companion, map and source ranges.

### Replaying Ninja with two compilers

Use the [Ninja 1.12.1 source archive](https://deb.debian.org/debian/pool/main/n/ninja-build/ninja-build_1.12.1.orig.tar.gz),
Python 3.12+, Ninja, G++ and Clang++. The script checks the archive digest,
runs the built program and checks the cold captures. With `--edits` it
also invokes the real driver five times per compiler. Use a fresh destination
on a filesystem that supports executable files and incremental linking.

```sh
python3 scripts/verify-validator-ninja.py \
  --source /path/to/ninja-build_1.12.1.orig.tar.gz --ninja "$(command -v ninja)" \
  --snapshot "$BALD_INTERNAL_TEST_SNAPSHOT" --linker "$BALD_INTERNAL_TEST_GC_LINKER" \
  --validator target/ci-test/bald-validate --destination /path/to/ninja-run --edits
```

The expected routes reflect GCC 14.2 and Clang 18.1 on x86-64 glibc.
The GNU-mode GCC build exercises interior pointers to copied vtables.
For aliases of one imported object, require identical provider storage
and version, exact bindings, one executable address and exactly one
loader write to the requested row. Competing definitions or independent
uses of the aliases are outside this profile.

Add `--lld` to check a second cold Clang++ link through Bald's LLD
personality. Use `--gtest /path/to/googletest_1.16.0.orig.tar.gz` with
the [pinned archive](https://deb.debian.org/debian/pool/main/g/googletest/googletest_1.16.0.orig.tar.gz)
to build and validate the Clang++ test executable, change a typeinfo
reference as a negative control and execute 381 tests. With `--edits`, the two executables
must consume the same archive digest before and after the version change.
The checker rejects a stale image and an incorrect switch target in either
consumer. This run excludes `SubprocessTest`. Both this edit harness and minigzip disable the driver's
timing-based replacement backoff to keep route checks reproducible.
Neither measures normal driver performance.

## Other targets

The freestanding [i386 and ARM](../bald-validate-elf32) checks have their
own input profiles, mutation tests and QEMU runs.
Use the per-target instructions and entry points.
The Lean linker [audits AArch64 and RV64](../../clanker-docs/link-arch.md#programs-from-other-linkers),
and [a Lean checker](../../clanker-docs/wasm-link-meaning.md) covers WebAssembly.
The [Windows x64 checker](../bald-validate-pe) follows a compiled DLL,
its import library, client EXE and PDB through fresh and incremental edits.
It also checks static archive selection and a C++ gzip program that calls
MSVCRT and Kernel32. A second history drives the link through clang-cl
and checks default libraries, alias targets and ordered C++ constructors
with MinGW-w64 startup tables. Fresh optimized links cover COMDAT
reachability, exact folding of leaf functions and unwind data, and
LLD's narrow string pool.
The x86-64 ELF command does not select these profiles automatically.

## Separate checks for hosted C++ and LTO

[`hosted::check_handler`](../bald-validate-frames/src/hosted.rs)
checks one PIC handler in a hosted PIE. It covers the mapped function
outside call fields, the search index and unwind records, cleanup and
catch tables and the dynamic pointer imports. It excludes PLT targets,
library selection, version lookup and the remainder of the application.
The real throw and catch test exercises both typed and catch-all handlers.

[LLVM full and ThinLTO](../bald-validate-lto/README.md) use a separate
native-object boundary. Check the original bitcode symbol declarations
and prevailing definitions, then validate the link from saved native
objects. The compiler's translation of function bodies remains trusted.

## Relocatable and retained records

```sh
target/debug/bald-validate --relocatable combined.o a.o b.o
target/debug/bald-validate --invocation ld.bfd -r -o combined.o a.o libmembers.a
target/debug/bald-validate app entry.o combined.o
target/debug/bald-validate --emit-relocs retained entry.o combined.o
```

Check a partial link and its consumer separately. A later link can
correctly implement an already wrong addend. Partial-link checking matches
contributions, symbols and RELA sites across renumbering. Direct partial
checks use GNU positional archives without an implicit entry demand. Use
the original invocation for thin members, LLD lazy extraction and exact
driver rules for stack markers and discarded single-member code COMDATs.
The retained profile checks final relocation rows independently of the applied fields,
including initial PCs in supported unwind records. It requires a full
unstripped static image without GC.

## Regular archives

Supply archive paths in their original positions. Use GNU mode
(`ld.bfd` as the Bald driver name), explicit `-e _start` and ordinary GNU
indexed archives. The validator checks index names and member offsets
against the objects and derives extraction from unresolved strong names
before GC. A demand in later-discarded code can still pull a member.
Repeated archive occurrences are distinct. The path-only mode does not
infer a driver. Use `--invocation` for the GNU backward-demand extension
or Bald's default lazy extraction order, scoped options, groups,
whole archives and thin member snapshots. In LLD mode a GNU thin archive
may omit its index. The checker reads the external objects in physical
order and checks each stored member size. If an index exists, it must
still agree with the definitions and offsets, even for unselected members.
With `--wrap`, LLD places lazy members in depth-first extraction order.
Other hosted LLD links can place a batch of lazy members in archive order.
The checker uses the selected order for both COMDAT selection and placement.
Overlapping weak definitions in a reordered batch need a preceding weak
winner or matching COMDAT signatures and export sets. Ambiguous
interleaved or reordered providers remain unsupported. The input-script reader handles a narrow set of input lists,
groups, as-needed lists and x86-64 format declarations. It rejects
unaccounted assignments.

## Captured static replacements

For GNU and LLD driver modes, replay an unstripped static executable with
`_start` and an unwind search table. Supply the latest capture first and
list its predecessors from oldest to newest. Each pin is the SHA-256 of
that capture's manifest, saved independently at publication time.

```sh
bald-validate --json --replay-capture "$latest" "$latest_pin" \
  --after "$cold" "$cold_pin" --after "$edit" "$edit_pin"
```

Keep the recorded output path, driver, section GC, identical code folding,
unique symbols, stack policy and build ID settings fixed. Replay resolves
each command's inputs, archive members and symbol requests again. The
[capture test](tests/static_capture.rs) removes a call to an archive
member, relinks unchanged in another process and restores the call.
It deletes the build tree before replay.

A single `--invocation` or capture can establish a self-contained image.
When retired bytes or jumps need a predecessor, Rust callers can use
`CaptureHistory::start(&cold)` and `history.validate(&edit)` in publication
order. The static checker keeps the last verified image and forwarding
jumps. A failed stage leaves that state intact. Pins authenticate each
capture separately. The caller supplies the order and must start a new
history after a full fallback. These checks establish neither the linker's
route nor its cache contents.

### Packed GNU CRT histories

Replay accepts static GNU links with the GCC startup marker pair, packed
text and a reserved GOT. Section GC is supported for moves of live code
with stable input ownership. GCC's native-only plugin prefix is allowed.
The plugin and wrapper must match across the history. Stripped rebuilds
are checked independently. A move requires a named image. The musl driver can pass a loader path with `-static`. The path must stay fixed
and the executable must still have no interpreter segment.

For `--icf=safe` and `--icf=all`, the checker uses whole-function
symbols to identify shared bodies. A unique local symbol can identify
a CRT function whose weak alias lost resolution. The checker verifies
every shared body's bytes, relocation targets and address significance,
then places one representative alongside the remaining CRT code.
Direct replay of a stripped packed link with folding is unsupported.

Start with a verified image before the first move. The checker retains
the selected baseline objects to reconstruct packed slots. A moved
function must match its current object and every surviving call. An old
entry can contain a checked near jump to the same function. Released
code must otherwise contain traps. When a strong global function keeps
a verified jump at its original entry, the ordinary symbol and unwind
rows describe its moved body. Function pointers, including the startup
argument for `main`, must agree on the original entry. A decoded direct
call may reach the body directly. Appended unwind records leave
`__FRAME_END__` at its original address. A self-contained rebuild replaces
the baseline only after its checks pass.

The [musl edit tests](../../scripts/validator-corpus.md#exercise-the-projects-three-linux-floor-programs)
exercise repeated moves, restart and return to the original slot. Changes
to the set of definitions or the shape of the edited object's sections
can require a fresh baseline.

To check a package stripped after a move, supply the named captures in
the usual order and the final stripped file separately. For example,

```sh
bald-validate --json --replay-capture --stripped-copy app.stripped \
  moved "$(cat moved.pin)" --after cold "$(cat cold.pin)"
```

The capture pins authenticate the named history. The checker compares
the package with the final verified image, including all allocated
sections, old slots, and the contents of moved loads. The final JSON
profile records the file's SHA-256 as `stripped_copy_sha256`. A successful
comparison establishes `stripped_copy` on the final stage only. The
package itself is outside the pinned capture.

## Incremental images

For Bald's standard x86-64 `--incremental` layout use `--reserved`. Supply
the **current** objects after each edit. The checker independently enumerates
the permitted text slot sizes and checks the contribution at the resulting
address. It ignores unused slot tails and reads no cache. A different layout
that preserves old addresses outside those slots is outside this profile.
The result certifies neither the route taken nor cache publication.

For a stripped static executable, use `--replaced --stripped-from NAMED`
with the final named image and unstripped predecessors. Add `--driver=gnu`
or `--driver=lld` to select the ABI conventions for the whole chain.
The checker validates NAMED from the objects and predecessors, then
checks the stripped image's mappings, allocated sections and loaded
bytes, including retired slots. It accepts file offset changes for
extension loads as produced by `llvm-objcopy --strip-all`. A fresh link
that laid out the same functions differently cannot serve as NAMED.

Use `--replaced` for unstripped incremental links with an unwind search
table. Add `--gc-sections` when requested. A unique local or global name
inside each live contribution proposes a placement. Require the proposals
to agree, fit the right output family, meet alignment and avoid overlap.
Check copied bytes, calls, saved pointers, entry, trap fill, alignment
padding, spare loads, unwind records and the search table in PC order.
Zero-range records may remain outside that table. The gap after the unwind search
table must be clear or match the same range in the previous verified
image. Unused space after `.eh_frame` in its load must be zero.

When deleted code leaves initialized data or retired unwind rows, use
`--history earlier.tsv`. Each line contains a previous image path followed
by that step's ordered inputs, separated by tabs, relative to the TSV
directory. For paths containing tabs or newlines, `--history earlier.json`
accepts an array of path arrays in the same order. List prior stages oldest
first, excluding the current stage.
Use the same options for the chain. The validator checks every stage
before allowing a nonzero gap to match the identical range in its
immediate predecessor. This never justifies a current pointer or executable
body. Without the required evidence the checker declines the link.

The [history checks](../bald-validate-history/src/lib.rs) separate
current contributions from gaps in initialized data, inactive unwind rows,
the space outside a moved TLS template and unused RELR capacity. The
[proof bounds](../../clanker-docs/kani-compositions.md#what-can-survive-an-edit)
explain when a verified value may be kept or reset. Each new active
value is checked independently. An empty reserved RELR table requires
a verified slot in the preceding image.

## Checks

```sh
cargo test --locked -p 'bald-validate*'
python3 scripts/check-validator-mutations.py
python3 scripts/kani.py bald-validate-got
python3 scripts/kani.py bald-validate-pool bald-validate-merge bald-validate-replacement
python3 scripts/kani.py bald-validate-bindings
python3 scripts/kani.py bald-validate-pie bald-validate-history bald-validate-placement
python3 scripts/kani.py bald-validate-dispatch bald-validate-provider bald-validate-client
```

The integration tests use GNU as and ld.bfd on x86-64 Linux. The GC unit
test compares reachability with simple paths for all 4,096 combinations
of three nodes, their directed edges and their entry references. The Kani
checks cover selection across three definitions, the PC32/PLT32 decoding
predicate and the byte partition for two fields. They assume decoded records.
See the [roadmap](../../clanker-docs/translation-validation-plan.md) for
open work and the [pilot report](../../clanker-docs/translation-validation-pilot.md)
for the first end-to-end results.

To exercise the real linker, run the existing multi-object survey with the
Rust validator enabled. Use an executable temporary filesystem where Bald
can patch in place. On Linux with an OverlayFS workspace, an executable tmpfs
such as `/dev/shm` can serve as `TMPDIR`.

```sh
cargo build --locked --no-default-features -p bald-elf -p bald-validate
export BALD_INTERNAL_TEST_GC_LINKER="$PWD/target/debug/bald-elf"
export BALD_INTERNAL_TEST_VALIDATOR="$PWD/target/debug/bald-validate"
cargo test --locked -p bald-validate --tests
python3 scripts/verify-static-link-core.py --linker target/debug/bald-elf --validator target/debug/bald-validate
python3 scripts/verify-static-relink-closure.py --binary target/debug/bald-elf --validator target/debug/bald-validate
cargo build --locked -p bald-validate-capture --example link_snapshot
python3 scripts/verify-validator-edits.py --linker target/debug/bald-elf --validator target/debug/bald-validate \
  --snapshot target/debug/examples/link_snapshot
cargo test --locked -p bald-test-support-fuzz --example fuzz-incremental validate_generated_edits -- --ignored
```

The GC command reruns the same fixtures with Bald, including a stripped
image with the right section sizes but the wrong surviving bytes.
The Python driver checks every successful image against the input objects. It
separately requires patch and reuse routes from the linker's statistics.
It also gives the checker the previous executable with the new inputs
after body edits and a transfer of strong ownership. Only a contradiction
counts as a successful negative control.

The edit driver requires the expected full, patch, re-placement or null
route. For each GC stage it validates both the incremental image and a
fresh non-incremental Bald link against the current inputs, compares
coverage and checks execution against GNU ld and the expected status.
With `--snapshot`, the same incremental link also produces a sealed
capture. Replay must match the coverage from the raw objects at every
stage, including weak caller edits, detached cycles, archive member changes
and transfers of symbol ownership. A full rebuild starts a new capture chain.
The unaligned field case uses the same reserved layout on both sides
and compares every byte. It also checks that only the eight-byte field
can change across edits.

To reproduce the historical bad call, add `--broken-linker PATH` pointing to
a separate `bald-elf` built from `8a8ff1c81f` with default features disabled.
The driver checks the final broken image without executing it.

In `dynamic_history`, `packed_edits_match_fresh_images` checks twelve
stages with a retained provider, unwind records and mixed RELA and RELR
writes. A fresh link in an empty directory has its own layout. The test
compares coverage, relative pointer values and packed words after removing
address differences. Both executables check their pointers after loading.
For a terminal RELR table in a read-only load,
`validate_client_history` can verify growth, shrinkage and removal of
all active entries in a fixed slot. The table location and load geometry
must match the verified predecessor. Any bytes past the new active range
must match that image through the end of the load. A fresh layout is
checked independently using its own capacity and zero fill.

The mixed caller driver validates 37 images and rejects 14 stale saved
pointers after a move or a change of winner. The driver also validates the two GOT images spanning a full fallback. The generated driver runs nine histories with one and four workers.
The `mixed` test validates eight stages of
growth, shrinkage, removal, restoration and reuse.

## GNU publication checks

The [recovery driver](../../scripts/verify-validator-publication.py) freezes
each step before invoking the linker. It requires the requested patch,
replacement, null or full route and checks the published bytes. It rejects
six stale same-address images. The default run covers 47 successful links.
To also check the output left after two interrupted commits and the links
after restart, use a test-hooks build in a separate directory.

```sh
python3 scripts/verify-validator-publication.py --linker "$BALD_INTERNAL_TEST_GC_LINKER" --validator "$BALD_INTERNAL_TEST_VALIDATOR"
cargo build --locked --target-dir target/hooks --no-default-features -p bald-elf -p bald-env --features bald-env/test-hooks
python3 scripts/verify-validator-publication.py --linker target/hooks/debug/bald-elf --validator "$BALD_INTERNAL_TEST_VALIDATOR" --commit-crash
```

## Active library checks

Install zlib and Brotli development archives. Use a new capture directory
outside the repository. The replay can run after moving it, without the
linker, SDK or original source tree.

```sh
python3 scripts/test_validator_library_survey.py
probes="$(mktemp -d)/probes"
python3 scripts/verify-static-gc-libraries.py target/debug/bald-elf \
  --survey-validator "$BALD_INTERNAL_TEST_VALIDATOR" --require-all --capture "$probes"
python3 scripts/verify-static-gc-libraries.py \
  --survey-validator "$BALD_INTERNAL_TEST_VALIDATOR" --require-all --replay "$probes"
```

With GCC 14.2 on Debian 13, using the installed archives and the original
compiler options, the GNU driver produced the following results.

| Probe | Cold | Byte edits including baseline | Selection including retirement and restoration |
| --- | --- | --- | --- |
| zlib | 1/1 | 3/3 | 4/4 |
| Brotli | 1/1 | 3/3 | 4/4 |

The harness separately checks execution against GNU ld. It damages a
member byte and a call in each cold image and one retired Brotli table
byte. All five must contradict the inputs. The capture records SHA-256
digests, driver arguments, tool versions, member inventories and routes.
Keep the manifest trusted. Replay verifies artifact identities against it
and never runs its commands. Omit `--require-all` to survey unfamiliar
toolchains. Unsupported cases are reported separately and replay still
requires all previously verified cases.
