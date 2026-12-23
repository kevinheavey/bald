# Checking unwind ranges after static relinking

For ordinary C++ and Rust programs, see [system links](system-link.md#language-runtimes).

A moved function can leave its old frame description in the file with
a range of zero. A live record that still describes the old address is
a different matter. Checking that the search table and frame records
agree would miss an edit that left both pointing to the old location.

[LinkUnwind](../verification/LinkUnwind.lean) checks the ranges against
the ET_REL files used in the [static histories](link-history.md). For
each provider, the input reader follows the PC32 relocation from the
frame description entry (FDE) to a local section symbol. The FDE must
span that entire executable section. Its identity includes the object
index, so two COMDAT copies with the same name remain distinct. A live
section contributes a range at its recovered body placement. A retained
forwarding jump gets no range of its own.

## Output checks

The checker maps both sections through read-only PT_LOADs and checks
the PT_GNU_EH_FRAME address, offset, sizes and permissions against
`.eh_frame_hdr`. It scans `.eh_frame` to the terminating zero word,
checking every common information entry (CIE), every FDE and the
backward link from each FDE to a CIE. Multiple records can share a
CIE. Retired FDEs are checked structurally and contribute no range.

Separately, the checker decodes the header's PC-relative frame pointer,
entry count and data-relative search table. Each pointer must reach an
FDE boundary, and its search key must equal the decoded start of the
FDE. The table must contain all and only the nonempty FDEs, including
their record addresses and multiplicities. Its ranges must be ordered,
disjoint and a permutation of the live input ranges.

For any program counter, `search` chooses the last key at or below it
and tests the selected record's exclusive upper bound. The theorem
`Consistent.index_exact` relates the result to the full physical scan.
`Certified.lookup` proves that the returned range is exactly a live
input range containing that counter. This covers gaps, both endpoints,
and movement between different placements.

## Scope and reproduction

The history reader accepts the fixture's GNU assembler x86-64 CFI subset.
Each object supplies either no unwind section or one fixed version-1
`zR` CIE followed by one 24-byte FDE with no additional rules. The
reader checks the CFI bytes, including the initial stack and return
address rules. The proof does not interpret DWARF instructions, verify
the assembler's annotations against the machine code or model a runtime
unwinder. Personality routines, exception tables and other encodings
are outside this subset. Fresh links have separate proofs for
[caller recovery](#recovering-the-caller) and
[exception tables](#c-exceptions-in-a-pie).

Run the [history replay](link-history.md#reproduction) with `--lean`
and replay its manifest. The default run checked 394 live FDEs across
214 images, counting both incremental and fresh files. The optional
triples walk checked 2,190 across 1,112 images. The
[negative controls](../verification/link_unwind.py) include restoring a
retired FDE without indexing it, reversing two otherwise correct table
rows, and moving a header key and its FDE together to the forwarding
entry while keeping the search table sorted.

## Frame replacement on AArch64 and RISC-V

A warm AArch64 link can move the frame stream, append a second CIE
and retire the old FDE for an edited function. The fresh writer
can use one CIE and pack the two live records next to each other.
[The history reader](../verification/LinkHistoryFrameTables.lean)
follows each actual CIE pointer and checks both GNU and LLVM
`zR` formats. It requires an exact terminator, maps the header and
stream through read-only loads and checks every search pointer, key
and range. Zero-length records may occur only on the native side.
No indexed record may be retired. The sorted table must be a permutation
of all live records with their actual FDE addresses.

[The comparison](../verification/LinkHistoryFrameImage.lean) links
the current objects from scratch. This case covers static text with a
common entry-relative layout and one function per frame range. It
allows different load addresses and independently placed frame streams.
It checks every loaded byte of each non-frame contribution, including
data left untouched by the patch. The live records must match the
fresh stream in entry-relative start, length, CIE format and every byte
of the call frame instructions, including padding. The
[lookup theorem](../verification/LinkHistoryFrameAgreement.lean)
relates native predecessor search at any PC to membership and coverage
in the fresh stream. It compares the instruction bytes without
interpreting them.

[At each edit](../verification/LinkHistoryFrameEdits.lean) the plan
starts from the preceding successful output. An in-place patch or
replacement must have exactly that preimage, resized for a replacement.
Only a full link can supply the candidate file directly. The checker
compares the candidate with the published file. It also checks that a
separate sparse repair has the same loaded part as the fresh link. The rest
can differ, since the command adds [symbols and other unloaded
data](link-output.md). A rejection requires a failed reference link and
preservation of the old output. These conclusions depend on
successful replay of the captured inputs and plans.

[The instrumented test](../verification/link_arch_frame_history.py)
runs ten commands on each architecture. An unchanged entry calls C++
and a Rust provider (a C provider when the Rust cross target is absent).
The edit changes the C++ result from 42 to 46. AArch64 takes a mapped
replacement and RV64 patches in place. The history also reorders the
objects, toggles GC, removes the provider, verifies rollback and
requires a null retry. It compares the ordinary and instrumented
publications byte for byte and checks the cold output separately.
With QEMU, each success runs both warm images, the cold executable
and the repaired Lean executable.

The negative controls include adding individual stores to real queues
without changing the published snapshots. They alter instructions,
search keys, FDE addresses, CIE backlinks, ranges and unwind programs.
One revives a retired AArch64 record. Other controls skip the predecessor
of a null hit or corrupt a preimage, a publication, a sparse repair or
the preserved file after a refusal. Run these cases with
`scripts/check-relr-proof.sh --images`.

## Fresh links

With `--eh-frame-hdr`, the [runtime builder](../verification/LinkReferenceRuntimeImage.lean)
performs archive selection and code GC first. The [frame writer](../verification/LinkReferenceUnwind.lean)
keeps an FDE exactly when its code section has a placement. It copies
the CFA instructions, recomputes the link to a single shared CIE and
writes a PC-relative start. Two functions in the same live code section
keep both records. With no live records, both sections and the extra
program headers are omitted. Named frame contributions and overlapping
live ranges are rejected.

The read-only load contains the terminated frame stream and a version-1
`.eh_frame_hdr`. The frame pointer is relative to the field itself.
Both columns of the sorted search table are relative to the header.
All distances must fit signed 32-bit fields. PT_GNU_EH_FRAME names
just the header and its table.

The compact reader checks variable-length records against a shared
GNU or LLVM x86-64 zR CIE. The history reader keeps its original
fixed-width checks. The [fresh proofs](../verification/LinkReferenceUnwindProofs.lean)
cover record filtering, sorting, signed displacements and the search
result for any PC after a successful link. The independent output
scan and the decoded index must agree with the planned live spans.

After building [the static reference](link-reference.md), run with
G++, Rust and libgcc available.

```sh
python3 verification/link_reference_unwind.py "$LEAN_PATH/LinkReferenceMain" --bald target/debug/bald-elf
```

[The replay](../verification/link_reference_unwind.py) checks mixed
live and dead records, archive extraction, shared CIEs and mutations
of the table, FDEs and program headers. A [native host](../verification/link_unwind_host.cc)
maps the load bytes of position-independent test functions, reads the
frame pointer from PT_GNU_EH_FRAME and registers the stream with libgcc.
A C++ exception and a [Rust panic](../verification/link_unwind_host.rs)
each cross a Lean-linked Rust C-unwind function and a C++ caller before
the host catches them. The same test runs with GNU ld and optionally
Bald. The host supplies both language runtimes and uses explicit frame
registration. The test exercises real unwinding through the frame
instructions. It does not test system-loader discovery of the index.

## Auditing static runtime images

For compact x86-64 frames, `--audit` and `--audit-stripped` accept an
independently placed executable. Give the same arguments as for the
fresh link, including `--eh-frame-hdr` and the desired GC setting.
For example, build and test an executable from the same ET_REL inputs.

```sh
target/debug/bald-elf -static --eh-frame-hdr --gc-sections -o app start.o code.o
"$LEAN_PATH/LinkReferenceMain" --audit app --eh-frame-hdr --gc-sections start.o code.o
"$LEAN_PATH/LinkReferenceMain" --audit-stripped app --eh-frame-hdr --gc-sections start.o code.o
python3 verification/link_reference_frame_audit.py "$LEAN_PATH/LinkReferenceMain" --bald target/debug/bald-elf
```

The [audit](../verification/LinkReferenceFrameAudit.lean) resolves inputs,
selects code and retains the FDEs for those sections. Ordinary bytes and
relocation fields pass the static load checks at the candidate's actual
placements. Each retained FDE must fit a file-backed executable range.
For stripped files the entry point, relocated references and script
addresses must locate every live contribution. Inputs can also include
[local-exec TLS](link-tls.md#auditing-a-different-tls-layout).

With `-T`, the [script replay](../verification/LinkReferenceFrameScriptAudit.lean)
uses the candidate's header count and the measured lengths of its stream
and index. This also applies to assignments and generated words. Each
requested address must match the corresponding code, data, TLS, frame
or index address. The two unwind outputs keep their original names
without extra padding or other contributions. An output attribute
such as `.eh_frame_hdr : ALIGN(64)` also sets `p_align` on
`PT_GNU_EH_FRAME`. The audit checks this field even without section
headers. The [script tests](../verification/link_reference_script_frames.py)
cover different frame extents in GNU ld and Bald, including generated
end pointers. A reserved program header absent from the ELF count can
make the entry disagree with `SIZEOF_HEADERS`. Such an image fails
audit even when the executable works.

The [stream reader](../verification/LinkReferenceFrameStream.lean)
starts at the unique PT_GNU_EH_FRAME and needs no section directory.
It follows the header's signed pointer to a read-only LOAD, walks the zR
records, and checks the separate data-relative search table. The stream
can end with a zero word or exactly at the end of the file-backed LOAD.
With no live FDEs, the loader may see an empty index or no index. A
retained record must have the input CFA bytes in loaded memory. A change
of four alignment NOPs is permitted only if the complete instruction
sequences decode identically. An opaque program must match byte for byte.

The [proofs](../verification/LinkReferenceFrameAuditProofs.lean) give
the file mapping of the whole code range and characterize lookup at
every PC, including gaps. At any offset in a live record, two accepted
images select the original CFA instructions at their respective FDEs.
[Tests](../verification/link_reference_frame_audit.py) remove the section
directory, reverse input order, use an archive and exercise empty and
partly live groups. Shifting an FDE and its search key together, changing
a stack rule or duplicating a table row all fail. The static C++ and
Rust replay also audits both forms of each image before unwinding.

### Recovering the caller

The [CFA decoder](../verification/LinkReferenceCfa.lean) interprets the
standard x86-64 CIE with code alignment 1, data alignment −8 and RIP
in column 16. The [row interpreter](../verification/LinkReferenceCfaRows.lean)
tracks changes of location, CFA register and offset, saved, restored and
copied registers, signed factored offsets, and the remember/restore
stack. It consumes GNU argument sizes without using them to compute
the caller PC. A register-only CFA change after an expression needs
a fresh definition of the frame base. Relocatable `set_loc` is outside
this subset.

The [expression decoder](../verification/LinkReferenceDwarf.lean) reads
the exact length of each `DW_CFA_def_cfa_expression`, `DW_CFA_expression`
and `DW_CFA_val_expression` block. It checks both branch successors,
stack heights at joins, and instruction boundaries. The
[evaluator](../verification/LinkReferenceDwarfEval.lean) supports
register-relative operands, constants, stack operations, full and
narrow dereferences, arithmetic, comparisons, shifts, and conditional
and unconditional branches. The register rules start with the CFA
on the stack. The address rule reads the resulting location and the
value rule uses the result directly. A CFA definition starts empty.
Unavailable inputs, division by zero, invalid shifts, stacks deeper
than 64 words and runs longer than 64 steps per instruction in the
block fail closed. The [proofs](../verification/LinkReferenceDwarfProofs.lean)
relate the result to a finite sequence of instruction fetches and
transitions and prove agreement on stack effects and successors.

The [row proofs](../verification/LinkReferenceCfaProofs.lean) decode the
initial instructions of both supported CIEs, select the latest row at
or before a given offset and recover a stack return address at CFA−8.
For a successfully interpreted zR input, `Frames.Audit.rule_at` finds
that same row from the candidate's search index and loaded FDE bytes.
`Frames.Audit.caller` compares the caller SP and PC in two placements
given the same register and stack snapshot. These statements assume
the input describes the code correctly.

The [native probe](../verification/link_reference_cfa.py) records six
snapshots as a function saves the frame pointer, moves RIP into r13,
restores earlier rules and returns. It repeats with signed offsets and
a longer location advance. The [replay](../verification/LinkCfaReplay.lean)
uses sectionless images from Lean, GNU ld, Bald and LLD when available.
It withholds the stack copy of RIP while the register rule is active.
Two more variants use all three expression rules and a branch selected
by reading the saved frame pointer. Changing a saved register, a rule,
a branch or an advance invalidates the replay. A
[C++ replay](../verification/link_libc_cfa.py) throws through an assembly
frame with all three rules and checks TLS destructor effects in both
ordinary and collected PIEs.

```sh
python3 verification/link_reference_cfa.py "$LEAN_PATH/LinkReferenceMain" --bald target/debug/bald-elf
```

## Dynamic images

The [dynamic linker](link-dynamic.md) accepts the same GNU and LLVM
x86-64 zR records for shared objects and PIEs, including
[glibc startup](link-tls.md#glibc-startup). It retains every code
contribution in this profile. The [index builder](../verification/LinkReferenceDynamicFrames.lean)
reserves space for the records and header, places the code and then
fills both sections. The final layout must preserve the reserved
sizes, all code addresses and the start of each unwind section.

The dynamic and glibc executable checkers reopen the finished ET_DYN
image through its section headers and SHT_DYNSYM. Both require the
same physical scan, load permissions and search-table agreement as
the static writer. `FrameIndex.lookup` shows that searching with a
PC minus its load bias recovers precisely the ranges covering that
PC after rebasing. No unwind program header is emitted without records.

Build the dynamic front end as in [dynamic ELF output](link-dynamic.md).
For the C++ and Rust handler replays below, include both personality
drivers in the same build. On x86-64 Linux with glibc 2.34 or later,
the following commands build the tools and run the shared-library
and libc replays. The full dynamic suite in
[`scripts/check-relr-proof.sh --dynamic`](../scripts/check-relr-proof.sh)
also runs the individual tests below.

```sh
export LEAN_PATH="$(mktemp -d)"
cargo build --locked -p bald-elf --no-default-features
(cd verification && python3 ../scripts/compile-lean.py --deps \
    --exe LinkReferenceDynamicMain --exe LinkReferenceDynamicCatchReplay \
    --exe LinkReferenceDynamicRustPersonalityReplay --exe DynTlsLocalReplay DynCheck DynAuditAll)
python3 verification/link_reference_unwind.py "$LEAN_PATH/LinkReferenceDynamicMain" --shared --bald target/debug/bald-elf
python3 verification/link_libc.py "$LEAN_PATH/LinkReferenceDynamicMain" --bald target/debug/bald-elf
```

The shared replay uses dlopen and dlsym. The C++ library calls a Rust
library across a PLT slot. Both exceptions traverse both shared objects,
with lazy and immediate binding. In this test the system unwinder
discovers the indexes without explicit frame registration. The host
provides the throw, panic and handlers. The linked libraries need no
personality routines or language-specific exception tables. The glibc
replay separately omits frame pointers and uses backtrace to recover
the exact return addresses of two nested calls in a PIE.

### Collecting a glibc PIE or runtime library

Use `--gc-sections` with `--glibc` or an unversioned, self-contained
code or TLS library. `LinkReferenceDynamicGcRuntime` resolves COMDAT
and regular definitions before marking sections. Process entry, shared
exports, requested executable exports, retained sections, callback
arrays and definitions used by reachable DSOs are roots. Section
references and link-order dependencies extend the graph. As-needed
selection precedes collection for GNU order. LLD order uses live
requests when retaining libraries.

Each FDE follows its code section. A live exception record reaches its
own personality and catch types. When several records share a section,
`LinkReferenceDynamicGcTables` packs just the live LSDAs and places
their PC-relative type fields again. An LLVM array of private RTTI
pointers may drop individual relocations when every cell belongs to
a verified handler and ordinary code and data cannot reference the array.
Other data is collected at section granularity. The reader validates
all input records before collection.

`LinkReferenceDynamicGcRuntimeProofs` relates ordinary FDEs, exceptional
FDEs and retained sections to graph reachability. It proves that the
rebuilt records preserve payloads and order, fit the table, and have
disjoint ranges and aligned typed fields. The usual frame audit checks
the final search table and exception edges. `link_libc_gc.py` exercises
live and dead catches in both orders within one section, TLS templates,
callbacks through direct and indirect dependencies, exports, and
corrupted outputs. `link_libc_interop.py` also runs both personalities
through collection in both object orders.

### Comparing dynamic unwind tables

Use `--compare-unwind FILE` with the inputs for an ordinary PIE or DSO.
It also accepts an independent set of libraries after `--against`.
For example, to compare a caller of a Rust library in two directories,
run the following from their parent.

```sh
"$LEAN_PATH/LinkReferenceDynamicMain" --compare-unwind other/libcpp.so \
  -shared -soname libcpp.so cpp.o lean/librust.so --against other/librust.so
```

The [comparison](../verification/LinkReferenceDynamicCompareUnwind.lean)
locates the input text from the entry or exported labels. It requires
the same instruction bytes outside resolved fields, consistent local
references and the same sized functions at imported PLT and GOT targets.
The text must preserve internal offsets. The frame and index positions,
FDE order, load biases, stub addresses and provider layouts can differ.
Every input frame must have an interpretable zR program. The checker
matches each extra PLT frame to the stub instructions and their CFA
rules. The [PLT proof](../verification/LinkReferenceDynamicPltCfa.lean)
decodes the loaded frame and executes the expression. In a classic lazy
stub it recovers the caller at RSP+8 before the push completes and
RSP+16 from byte 11 onward, with RIP read from the word below that
address. [Protected entries](#split-plt-frames) change the transition
point and can have a separate frame for bound calls.

The [proofs](../verification/LinkReferenceDynamicCompareUnwindProofs.lean)
account for all hits and give the common rule at each offset of every
source frame. They establish that the unwind bytes survive any history
of eager and lazy binding. The [replay](../verification/link_dynamic_unwind.py)
runs shared C++ and Rust code and freestanding PIEs with two direct or
indirect calls. It removes section headers before loading and comparing
the alternatives. These sectionless objects carry DT_HASH for an
independent dynamic symbol count. Changes to stubs, code, provider
bytes and frame programs fail, as do coordinated key and PC changes.

### Comparing a glibc PIE

For an executable linked with `--glibc`, supply the original inputs
and options alongside an independently linked result. For example,

```sh
echo 'int main(void) {return 42;}' | gcc -O2 -fPIE -fasynchronous-unwind-tables -x c -c -o main.o -
gcc -pie -fuse-ld=bfd -o other main.o
"$LEAN_PATH/LinkReferenceDynamicMain" --compare-unwind other -pie \
  --dynamic-linker /lib64/ld-linux-x86-64.so.2 --glibc main.o
python3 verification/link_libc_unwind_compare.py "$LEAN_PATH/LinkReferenceDynamicMain" --bald target/debug/bald-elf
```

[This comparison](../verification/LinkReferenceDynamicRuntimeUnwind.lean)
includes [startup callbacks](link-tls.md#comparing-startup-callbacks)
and [entry and TLS checks](link-tls.md#comparing-tls-in-independently-linked-pies)
on the same images. With TLS imports, `--against` can supply the
candidate's direct libraries. It locates each retained input function
separately, so functions can move relative to one another. When several
local definitions have the same name, extent and fixed bytes, incoming
PC-relative calls from uniquely identified functions can distinguish
them. Every input frame still requires a separate destination. The
checker verifies calls by their local code offset or symbolic relocation
and version.
The external binder supplies the implementation at a system ABI slot.
For large static libraries the checker shares one placement and input
code array across all callers and decodes each symbol table once per
scan. The [array lookup proof](../verification/LinkReferenceDynamicRuntimePositions.lean)
relates each checked byte to the original input list.

For GOT loads of sized local data objects, the checker accepts a direct
LEA to the same definition. It checks the storage permissions, original
bytes or zero-fill and the destination of each relative pointer to a
function. A pointer can also lead to a private function table in a
single input RELRO section. [The proof](../verification/LinkReferenceDynamicRuntimeDataProofs.lean)
establishes these values after relocation, before application writes.
[The replay](../verification/link_libc_data_compare.py) changes initial
bytes, redirects individual table entries and points both a symbol
and its instruction at the wrong storage.

The [physical walk](../verification/LinkReferenceDynamicRuntimeFrames.lean)
checks each CIE, backlink, code extent and FDE boundary against the
loaded GNU index. Every input frame needs a matching function range
and a decodable CFA program. A [function without a declared size](link-tls.md#assembly-functions-without-size)
can use its bounded input extent if the FDE covers that exact interval. Extra frames require [matching code](../verification/LinkReferenceDynamicRuntimeExtra.lean)
at the startup entry, the lazy PLT or GOT stubs. A collected Rust
staticlib can also have [private compiler helpers](#rust-panic-support-from-a-staticlib)
retained by another linker. The
[coverage proof](../verification/LinkReferenceDynamicRuntimeRangeProofs.lean)
selects the same caller rule from loaded bytes at every offset, even
if the two FDEs have different amounts of NOP padding. The
[replay](../verification/link_libc_unwind_compare.py) runs backtraces
after GC with and without section headers. It changes the register
rules, retargets calls and moves an FDE and its index key together.

At the glibc entry point, either the CIE or the FDE can mark the
return address undefined. With a regular CIE, the FDE must advance
four bytes past ENDBR64 and mark RIP undefined. The replay changes
the advance and the register separately and rejects both changes.

For a zPLR frame the [handler comparison](../verification/LinkReferenceDynamicRuntimeHandlers.lean)
follows the CIE's indirect personality request and the FDE's LSDA address.
Each LSDA belongs to one input range. Its control bytes must match, including
the landing pads, action links, zero catch-all fields and Rust exception
specification. Only nonzero type indirections can move. The checker follows
each one to a versioned import, a COPY destination or a
[checked class descriptor](../verification/LinkReferenceDynamicRuntimeClasses.lean).
It preserves weak interposition names and can handle both a direct LEA and
a GOT load of a copied type. A sized assembly callee without a frame must
retain its code and checked operands.

[The proofs](../verification/LinkReferenceDynamicRuntimeHandlerProofs.lean)
pair every input LSDA and select the same call site and CFA rule at
each original PC offset. They cover arbitrary schedules of the decoded
loader writes. The [resolver contract](../verification/LinkReferenceDynamicRuntimeClassProofs.lean)
states how system ABI requests bind, including interposition and COPY.
It leaves personality execution to the runtime. The
[stripped-image replay](../verification/link_libc_exception_compare.py)
runs real throws and catches after removing section headers. It rejects
changed action records, landing pads, type requests and LSDA aliases in
Lean, GNU ld and Bald output. The mixed Rust and C++ replay also tests
crossed personalities.

### Split PLT frames

When the [merged x86 properties](link-tls.md#gnu-properties-and-protected-tls-calls)
enable IBT, GNU ld and Bald can emit two PLT frames. The
[code check](../verification/LinkReferenceDynamicRuntimeExtra.lean)
matches the lazy entries to JUMP_SLOT order and the separate bound
entries to their indirect jumps. The [expression proof](../verification/LinkReferenceDynamicPltCfa.lean)
executes the GNU DWARF program for both forms of lazy stub. A
four-byte ENDBR64 precedes the five-byte push in the protected stub.
Its CFA therefore changes from RSP+8 to RSP+16 at byte nine.
A bound entry keeps RSP+8 throughout. PLT0 starts with the index on
the stack and pushes the link map, changing its CFA from RSP+16 to
RSP+24 at byte six.

For an ordinary helper DSO the [zR reader](../verification/LinkReferenceDynamicCompareUnwind.lean)
allows a separate index entry for each of `.plt`, `.plt.sec` and
`.plt.got`. It checks all remaining rows against the original object.
`Scan.splitRule` proves which rule the loaded index selects at each
offset of every extra frame.

The [caller proofs](../verification/LinkReferenceDynamicRuntimeIbtProofs.lean)
look up each PC through the physical index and decode the FDE after
loader writes. They recover the saved RIP from the word below the
CFA. The [replay](../verification/link_dynamic_tls_properties.py)
removes section headers and changes the stack transition, bound jump,
relocation index or cold address independently. A classic PLT rule
in a protected stub fails even when every instruction byte is intact.

## C++ exceptions in a PIE

The x86-64 [glibc frontend](link-tls.md#glibc-startup) links GCC
and Clang objects with a zPLR CIE alongside ordinary C and C++ code.
Cleanups, typed handlers and a final catch-all can all execute inside
the PIE, including across translation units.

```sh
python3 verification/link_libc_cxx.py "$LEAN_PATH/LinkReferenceDynamicMain" --bald target/debug/bald-elf
python3 verification/link_libc_types.py "$LEAN_PATH/LinkReferenceDynamicMain" --bald target/debug/bald-elf
python3 verification/link_libc_mixed.py "$LEAN_PATH/LinkReferenceDynamicMain" --bald target/debug/bald-elf
python3 verification/link_libc_cxx_objects.py "$LEAN_PATH/LinkReferenceDynamicMain" --bald target/debug/bald-elf
python3 verification/link_libc_throw.py "$LEAN_PATH/LinkReferenceDynamicMain" --bald target/debug/bald-elf --clang clang
python3 verification/link_libc_builtin.py "$LEAN_PATH/LinkReferenceDynamicMain" --bald target/debug/bald-elf --clang clang
python3 verification/link_libc_exception_ptr.py "$LEAN_PATH/LinkReferenceDynamicMain" --bald target/debug/bald-elf --clang clang
python3 verification/link_libc_inline.py "$LEAN_PATH/LinkReferenceDynamicMain" --bald target/debug/bald-elf --clang clang
python3 verification/link_libc_rtti.py "$LEAN_PATH/LinkReferenceDynamicMain" --bald target/debug/bald-elf --clang clang
```

The [reader](../verification/LinkReferenceDynamicExceptionInput.lean) checks
the indirect CIE personality reference, its weak hidden COMDAT pointer
and the PC32 relocations for each function and its language-specific
data area (LSDA). [Each LSDA](../verification/LinkReferenceDynamicLsda.lean)
in `.gcc_except_table` uses the function start as its base and a ULEB128
call-site table. Calls must be ordered and disjoint, with landing pads
inside the same function. An action of zero can designate a cleanup.
Nonzero actions can select different entry points into a common
[action table](../verification/LinkReferenceDynamicActions.lean).
Each record contains two single-byte signed LEBs. A filter of zero
runs a cleanup. A positive filter selects the type entry. A zero
displacement ends the chain. A negative one must lead from the
displacement byte to the start of an earlier action. This permits
nested handlers and a cleanup on the path of a rethrow.

The [ABI reader](../verification/LinkReferenceDynamicExceptionAbi.lean)
counts type fields backwards from the end of the LSDA. A null catch-all type must end
every chain which uses it. Each typed field uses PC32 to reach a pointer
with one absolute relocation to the RTTI object. GCC supplies a weak
hidden reference in a COMDAT group. Clang can use a section symbol and
a byte offset into local data. The reader checks alignment, bounds and
the relocation on that specific word. Multiple type pointers can share
one section.

The external ABI includes fundamental types, pointers to those types and
pointer-to-const forms. The [type table](../verification/LinkReferenceDynamicClassNames.lean)
uses CXXABI_1.3 for ordinary scalars, CXXABI_1.3.3 for `char16_t` and
`char32_t`, CXXABI_1.3.4 for decimal floating point, CXXABI_1.3.5 for
`nullptr_t` and 128-bit integers, CXXABI_1.3.12 for `char8_t`, and
CXXABI_FLOAT128 for `__float128`. Each pointer form uses its pointee's
version. Standard exceptions such as `std::out_of_range`, `std::length_error`,
`std::bad_alloc` and `std::exception` use GLIBCXX_3.4. For a direct
`throw`, the compiler calls `__cxa_allocate_exception` and passes a
type pointer to `__cxa_throw`. The [mixed compiler replay](../verification/link_libc_throw.py)
compiles separate throwers and handlers with GCC and Clang, links all
four combinations and checks the types, catch-all and cleanup. It uses
`-fPIC` and initial-exec TLS. [`TlsStartup.typeAgreement`](../verification/LinkReferenceDynamicImportProofs.lean) proves that when
the thrower's GOT operand selects the handler's type, the two physical
slots receive identical addresses under every valid relocation order.

GCC's PIE code may use a seven-byte RIP-relative LEA with a PC32
relocation for an imported type address. The [conversion](../verification/LinkReferenceDynamicLea.lean)
changes its opcode to MOV and targets the same GOT slot as an ordinary
GOTPCREL load. This avoids copying RTTI or writing code at load time.
The replacement keeps the instruction length, register and frame PCs.
`TlsStartup.importedAddress` connects the original LEA to the physical MOV,
its register bytes and its relocated pointer. The replay checks both
low and high registers and rejects malformed instructions.

[The pointer replay](../verification/link_libc_builtin.py) checks
throwing an ordinary pointer into a pointer-to-const handler, a null
pointer conversion and versioned scalar catches across GCC, Clang and
shared-library boundaries. For a native COPY relocation the
[ABI check](../verification/LinkReferenceDynamicRuntimeAbiProofs.lean)
requires 32 bytes for a pointer descriptor, including its qualifier
and pointee fields, and 16 for a fundamental type. The replay changes
these extents, ABI versions and symbol indices independently.
The personality handles C++ qualification and null conversions.

GCC can split a function into hot and cold parts. Each FDE keeps its
own LSDA and code range. Either partition can have an empty call-site
table, even with a typed catch. GCC can move all throwing calls into
the cold partition while retaining an action graph and type relocations
in both. The reader checks the stored filters and indirections even
with no roots. [`Libc.dormant`](../verification/LinkReferenceDynamicActionProofs.lean)
gives a terminating chain for every retained type in such a table.
The replay covers both PIC and PIE inputs and rejects damage to the
unused copy.

Ordinary zR and personality zPLR records may occur in either order.
An FDE can refer past a different CIE to the earlier one. The reader
checks each backlink and consumes the matching relocation rows.
Output groups all ordinary records first, keeping the original order
within each group. [The position proof](../verification/LinkReferenceDynamicExceptionProofs.lean)
relates the new offset to the exact sizes of preceding records and
preserves the input function, CFA program and LSDA target. The
[mixed replay](../verification/link_libc_mixed.py) checks both orders,
interleaved FDEs, optimized code partitions and wrong-group mutations.
It also rethrows `std::bad_alloc` through a guard and distinguishes this
path from a different exception and a normal return. Negative cases
include cyclic, misaligned and out-of-range action displacements.

The [writer](../verification/LinkReferenceDynamicExceptions.lean) packs the
read-only tables and rewrites the signed displacements to the functions,
LSDAs and indirection slots. It emits absolute relocations in writable
data to `__gxx_personality_v0@CXXABI_1.3` and each distinct RTTI object.
The ABI also includes begin/end catch, rethrow, libstdc++'s
out-of-range and bad-allocation throw helpers and libgcc_s's
`_Unwind_Resume@GCC_3.0`. All dependencies carry version requirements.
[`TlsStartup.reached`, `dispatch` and `exceptionTable`](../verification/LinkReferenceDynamicTlsLanguageProofs.lean)
connect a rebased lookup to the physical frame, the original CFA program,
the relocated LSDA and the indirect personality relocation.
[`Libc.filters`](../verification/LinkReferenceDynamicActionProofs.lean)
proves that every accepted call-site entry point terminates within the
record count, with bounded filters and no edges into the type table. `TlsStartup.handler` connects a positive
filter to the versioned RTTI reference and the address installed in the
slot under any valid relocation schedule, given a resolving scope.
The system loader, CFA interpreter and exception handling algorithm are
external.

The [replay](../verification/link_libc_cxx.py) compares Lean, GNU ld
and Bald on normal returns and exceptions, including function sections
and both lazy and eager binding. A destructor increments thread-local
state during unwinding. The handler sees exactly one increment after
a failed vector access or an allocation exception. Input and output
mutations exercise the frame edges, type entry, call sites, personality
slot and dynamic symbol version. The [typed replay](../verification/link_libc_types.py)
distinguishes two different exceptions by exit status, including a
base-class catch and a fallback handler. It also follows the physical
type fields to the dynamic relocations and damages the action chain,
RTTI pointers, symbol versions and input relocations.

### Exceptions across translation units

Supply the regular objects in argument order with `--glibc`. The
[exception input pass](../verification/LinkReferenceDynamicExceptionObjects.lean)
checks each pointer group before dropping any duplicates. File ordinals
keep section numbers distinct. The first copy of each weak hidden
personality or RTTI reference supplies the pointer for all its users.
[The proofs](../verification/LinkReferenceDynamicExceptionObjectProofs.lean)
establish that selection rule and preserve the handler index and type
when redirecting each LSDA reference. All code, TLS, arrays and exception
data then go through the regular multi-object placement and resolution
passes. Each personality contributes one exception CIE and one
absolute relocation. Both `-fno-plt` and direct calls are supported.

[The multi-object replay](../verification/link_libc_cxx_objects.py)
runs a C++ throw through a C frame compiled with `-fexceptions`.
Separate translation units run a destructor, a typed catch that
rethrows, a second destructor and the final handler. They share
a thread-local counter. The replay checks three input orders, follows
the relocated type fields to the common pointer and compares executions
with GNU ld and Bald. It also damages a losing COMDAT member to test
that input validation precedes group selection.

### Inline functions and their frames

A C++ inline function can have a weak definition in each object.
[The reader](../verification/LinkReferenceDynamicCodeGroups.lean)
accepts a COMDAT with one code section, its weak function symbols
(including destructor aliases), an optional exception table and the
corresponding relocation sections. It checks that every FDE referring
to a grouped LSDA describes code in that same group, and conversely.
The static linker's signature selection drops later copies before
packing the code or generating the unwind index. This also removes
ordinary frames such as those for duplicate Clang termination helpers.

[The proofs](../verification/LinkReferenceDynamicCodeGroupProofs.lean)
characterize retained records by absence of a preceding group with
the same signature. They show that the function and LSDA survive or
disappear together, then follow each retained exception record to its
placed code span, table address and frame instructions.

[The replay](../verification/link_libc_inline.py) compiles two uses
of a common inline function and a TLS destructor with GCC and Clang.
It derives the expected frame lengths and augmentation kinds from
input group signatures and frame relocations, then checks the output
index. A normal return, an exception, and an exception escaping a
`noexcept` destructor exercise the different paths. The last reaches a
handler registered with `std::set_terminate`. It compares all four
compiler pairings with GNU ld and Bald and corrupts the losing groups
and a retained FDE to check rejection. The `--compare-unwind` check
allows two differently sized destructor bodies with one weak name if
their group signatures differ. When the final symbol names only one
of them, the checker finds the other in the loaded index and verifies
its code, frame and handler at a separate address.

GCC can put a virtual destructor's aliased complete and base bodies
(`D1` and `D2`) and a separate deleting body (`D0`) in one `D5`
COMDAT group. [The reader](../verification/LinkReferenceDynamicCodeGroups.lean)
checks the class spelling, weak definitions, section sizes and the
relocations of both code sections. The deleting body can call sized
delete at CXXABI_1.3.9 or ordinary delete at GLIBCXX_3.4. Clang can
place the bodies in separate groups.
[Frame selection](../verification/LinkReferenceDynamicDestructorProofs.lean)
keeps each original frame in an exclusively owned section exactly when
its group signature is first. [The replay](../verification/link_libc_displaced.py)
switches the two GCC definitions, changes names in a losing group and
checks catches through bases displaced by the vptr. It also links a
shared thrower and a garbage-collected PIE with packed relocations.

### Retaining exceptions across threads

The [ABI table](../verification/LinkReferenceDynamicExceptionAbi.lean)
includes the nine standard logic and runtime error classes, their
constructors from C strings, their complete destructors and the
libstdc++ operations for `std::exception_ptr`. Their versions differ.
For instance the constructors require GLIBCXX_3.4.21, while the
destructor pointers require GLIBCXX_3.4. The [import
proofs](../verification/LinkReferenceDynamicImportProofs.lean)
connect the import index to the physical undefined function, version
request and provider requirement. They follow an indirect operand to
its GOT word after any sequence of lazy bindings. The loader supplies
the runtime definitions.

[The replay](../verification/link_libc_exception_ptr.py) mixes GCC and
Clang across three files. A worker unwinds through two guards and saves
the exception. After joining the worker, the main thread rethrows it,
checks the selected handler and message and verifies a separate TLS
cleanup count. The test also takes the normal return path. It compares
GNU ld, Bald and Lean and corrupts a destructor's symbol index and
version to check rejection. The C++ library owns the object's lifetime
and the unwinder executes the cleanup code.

### User-defined exception types

The [Itanium ABI reader](../verification/LinkReferenceDynamicRtti.lean)
checks weak class descriptors and their mangled name groups for simple,
qualified and [template class names](#template-exception-types).
A class can have no base, one
public nonvirtual base at offset zero, or a VMI descriptor. Single
private, protected and virtual bases also use VMI. A derived class
introducing its own vptr can put a single public nonvirtual base at
a positive offset. That case uses VMI as well. When no fixed base
occupies offset zero, each fixed base must leave the eight bytes at
the start available for the vptr. For each parent the
reader retains the access bit as well as the virtual bit.
All copies must agree on the ordered bases and their offsets. The first
complete copy wins, including when the throwing file has no handlers.
The reader checks every branch of the hierarchy and rejects cycles
and overlapping copies of the same base subobject type.

The [physical check](../verification/LinkReferenceDynamicRttiImage.lean)
requires one definition for each descriptor and name. A class vptr
points 16 bytes into the runtime vtable at CXXABI_1.3. The local name,
base and handler pointers use RELATIVE relocations. With `-z relro`,
the descriptors sit in the protected `.data.rel.ro` pages. The
[proofs](../verification/LinkReferenceDynamicRttiProofs.lean) cover
group selection, termination, and agreement between the base pointer
of a derived type and the address in the handler after relocation.
The runtime calls libstdc++ to perform the actual conversion.

The [replay](../verification/link_libc_rtti.py) mixes GCC and Clang
across three levels of inheritance and tests an unrelated scalar catch.
It follows the output relocations and corrupts input and output fields,
including a base cycle and a conflicting definition in a discarded
group.

### Template exception types

[The name reader](../verification/LinkReferenceDynamicClassNames.lean)
keeps the complete Itanium spelling as the key for a class descriptor
and its name object. It accepts nested class templates, scalar and
qualified type arguments, pointers and references, and integer arguments
within the x86-64 type's range. Substitutions must refer to earlier
components. A template name can introduce a new argument list. A
finished specialization cannot. The reader handles this subset of the
ABI, leaving expression arguments and parameter packs outside the profile.

In a construction vtable the compiler can reuse components of the
enclosing class to spell the base. The linker parses the standalone
base name with fresh substitution slots. It then parses the suffix of
the construction vtable with the enclosing class's slots. Both must
select the same type in a shared table of components. Repeated uses
refer to table indices to avoid expanding the same tree many times.

[The proofs](../verification/LinkReferenceDynamicClassNameProofs.lean)
cover table insertion, substitution bounds, construction base identity
and the distinction between local descriptors and runtime imports.
For two independently relocated images, the local NUL-terminated
names match exactly when the descriptor keys match, including after
arbitrary PLT calls. Resolution of an interposable name pointer still
depends on the runtime lookup.

[The replay](../verification/link_libc_templates.py) throws a virtual
diamond across GCC and Clang code in both directions. It distinguishes
a shared base from two specializations with different integer arguments,
checks repeated type and template names, and runs TLS cleanup in a
PIE and a shared thrower. It corrupts argument encodings, the name
terminator and substitution indices, including a reference to a
different valid type.

### Multiple inheritance

A `__vmi_class_type_info` descriptor has a hierarchy flags word, a direct
base count and one pair per base. The second word of each pair combines
a signed displacement with the public and virtual bits. An ordinary
base uses a nonnegative offset within its enclosing subobject. A
virtual base uses a negative, pointer-aligned offset from the vtable
address point to a signed displacement. The linker checks the descriptor and
name sizes in the physical symbol table, the selected vtable, each base
pointer and the words that must remain unchanged during relocation.

[The path proof](../verification/LinkReferenceDynamicRttiPath.lean)
reads the installed pointers and offset fields at any load bias and
after any valid relocation order. For a path ending at the type named
by a handler, the pointers lead to that handler's type descriptor and
the adjustment equals the sum of the fixed offsets along an ordinary
path. The personality routine chooses the path. Private and protected
edges contribute to layout. [The path check](../verification/LinkReferenceDynamicVirtualPath.lean)
decodes the access bit from the loaded descriptor and rejects a
conversion through any nonpublic edge. Another path to the same
virtual base can still be public. External user-defined RTTI imports
remain outside this profile.

[Repeated bases](../verification/LinkReferenceDynamicRtti.lean) retain
their enclosing subobject identities until a virtual edge starts a
shared identity. The low hierarchy bit records distinct copies of one
type, including a fixed and a virtual copy. The diamond bit also covers
a virtual edge inherited through multiple copies of its owner.
[Fixed paths](../verification/LinkReferenceDynamicRttiProofs.lean) to
different subobjects of the same type must have different sums of
offsets, even when the class has no vtable. For classes with vtables the
same separation check includes the signed virtual adjustments.

The [vtable reader](../verification/LinkReferenceDynamicVtables.lean)
checks GCC's grouped complete, construction and VTT objects and Clang's
separate groups. Every VTT pointer must select an address point just
past an RTTI field. Secondary vptrs use the offset to top to locate the
enclosing subobject. Construction displacements are checked against
its position in the complete object, including negative adjustments.
The [layout proof](../verification/LinkReferenceDynamicVtableProofs.lean)
shows that every pair of paths to the same subobject gives the same
byte position. In a VMI descriptor repeated virtual targets require
the diamond bit. Clang can also mark a repeated ordinary ancestor
within that shared base.

For independently placed programs the [table comparison](../verification/LinkReferenceDynamicRuntimeVtables.lean)
follows GOT loads and direct LEAs to the selected table or descriptor.
It checks every constant word, local pointer and symbolic request. If a
hidden construction table lost its name, the VTT's relocated address
points must establish a unique location. The
[loaded-word proof](../verification/LinkReferenceDynamicRuntimeVtableProofs.lean)
preserves the signed offset or the original target plus addend for
each word. The replay changes a virtual method, construction offset,
VTT entry and diamond arm independently of the exception tables.

The [virtual path proof](../verification/LinkReferenceDynamicVirtualPath.lean)
uses the relocated descriptor and handler words, the thrown object's
vptr and the signed contents of each selected slot. It checks the
result at every step for an ordinary or TLS-backed executable given
those runtime memory observations. The [native replay](../verification/link_libc_virtual.py)
mixes GCC and Clang, exercises two virtual levels, secondary bases,
`dynamic_cast`, virtual dispatch and TLS cleanup, and compares GNU ld
and Bald. It corrupts input and output pointers, flags, vtable slots,
construction offsets and VTT targets.

The same path proof covers [executables importing TLS](link-tls.md#exceptions-with-imported-tls).
[`TlsStartup.handlerPath`](../verification/LinkReferenceDynamicTlsRtti.lean)
reads the signed type displacement in the loaded exception table and
then follows the catch and base pointers. The proof derives their
values from the runtime's RELATIVE rule. The header, base offsets and
flags remain unchanged even with two-word descriptor writes and lazy
PLT calls elsewhere in that memory.

[The multiple-inheritance test](../verification/link_libc_vmi.py)
mixes GCC and Clang across translation units and compares Lean with
GNU ld and Bald. A catch through two bases adjusts by 8 + 8 bytes.
A catch through the third direct base of another type adjusts by 12.
The observed return values also count the destructor's TLS write.
The same cases run with packed relative relocations.

```sh
python3 verification/link_libc_vmi.py "$LEAN_PATH/LinkReferenceDynamicMain" --bald target/debug/bald-elf --clang clang
python3 verification/link_libc_displaced.py "$LEAN_PATH/LinkReferenceDynamicMain" --bald target/debug/bald-elf --clang clang
python3 verification/link_libc_repeated.py "$LEAN_PATH/LinkReferenceDynamicMain" --bald target/debug/bald-elf --clang clang
```

### Class handler selection

[The conversion search](../verification/LinkReferenceDynamicCatch.lean)
starts at the thrown class. It keeps every path to the handler type,
including private paths. A match requires at least one public path
and exactly one subobject identity across all paths. In particular,
a private second copy makes a public copy ambiguous. A private path
to the same virtual base leaves a public conversion available. An
unknown thrown type or incomplete traversal produces a separate error.

A compact `__si_class_type_info` stores one public base pointer at
offset 16. It has no hierarchy flags, even if the base contains
several copies of an ancestor or a virtual diamond. The validator
checks each VMI header on the descriptor that owns it.
[The single-base proof](../verification/LinkReferenceDynamicSingleBase.lean)
shows that descending a public edge preserves the ancestor selection
and prepends that edge to a successful path.

[The proofs](../verification/LinkReferenceDynamicCatchProofs.lean)
show that a successful traversal enumerates exactly the reachable paths.
[Placement](../verification/LinkReferenceDynamicCatchPlacement.lean)
of the complete validated graph bounds the search depth by the number
of retained classes. For a match, the selected base rows lead from
the thrown descriptor to the handler pointer in an ordinary or
TLS-importing PIE. Object addresses and virtual offsets come from
observations of the live object. [Independent images](../verification/LinkReferenceDynamicCatchCompare.lean)
accepted by `--compare-unwind` agree on the conversion, including
the row indices of the selected path, after erasing ELF addresses.
The selected path describes the conversion for one typed catch.

[The replay](../verification/link_libc_catch.py) reads an audited PIE
and compares conversion results with GCC and Clang handlers. It
exercises exact types, unrelated types, mixed-access diamonds in both
orders, a fixed base within a shared base and distinct copies reached
through private and public edges. It also checks single-base classes
above each kind of hierarchy and rejects corrupt flags in the
underlying VMI descriptors. Native controls check the observed value
and TLS cleanup in the executable and across a DSO boundary.

### Searching a C++ action chain

[The search](../verification/LinkReferenceDynamicSearch.lean) takes a
thrown type and a PC offset inside the throwing call. It reads the
call-site interval and follows each signed displacement from the
second byte of its action record. The first matching positive filter
selects the handler, its selector and the landing-pad offset. A zero
filter records a cleanup to run if no catch matches. A call site with
a pad and no action also runs a cleanup. A site without a pad permits
propagation. An uncovered PC is a separate result.

For a user-defined class the test uses the conversion above. For
imported types the model knows the listed standard exception bases,
exact scalar matches, adding const to a pointer, conversion to a
suitably qualified void pointer and conversion of a thrown nullptr.
An unknown thrown type fails the search. These rules assume the
libstdc++ type hierarchy and the linker's closed user-class graph.

[The proofs](../verification/LinkReferenceDynamicSearchProofs.lean)
connect the executable traversal to the finite action chain for
each validated root. They show that every earlier filter was skipped,
a chosen pad is inside the frame and a null catch-all is terminal.
Two accepted images give the same decision from their loaded control
bytes under independent relocation and lazy-binding histories.
The search models one C++ frame. Stack traversal, tests for foreign
exceptions and installation of the landing-pad context stay with
the runtime.

[The replay](../verification/link_libc_search.py) compares an audited
PIE's selections for thirteen thrown types with native execution.
Reversing the handlers for `const int*` and `void*` changes the first
match for both an `int*` and a thrown `nullptr`. The test checks the
nine distinct selectors, shared pad and cleanup effect with GCC and
Clang at two optimization levels.

The same replay asks the [Lean driver](../verification/LinkReferenceDynamicCatchReplay.lean)
for the imported type table with `--imports`. It resolves each name
and version in libstdc++ with `dlvsym` and reads the definition's size
with `dladdr1`. It then asks libstdc++'s `type_info::__do_catch` about
all 9,025 ordered pairs of the 95 descriptors and compares each answer
with the Lean matcher. This checks the ABI even for descriptors such
as `void` that cannot appear as thrown values in C++ source.

```sh
ref="$LEAN_PATH/LinkReferenceDynamicMain"
replay="$LEAN_PATH/LinkReferenceDynamicCatchReplay"
python3 verification/link_libc_catch.py "$ref" "$replay" --bald target/debug/bald-elf --clang clang
python3 verification/link_libc_search.py "$ref" "$replay" --bald target/debug/bald-elf --clang clang
```

## Exceptions in shared libraries

The [shared linker](../verification/LinkReferenceDynamicSharedLanguage.lean)
accepts PIC objects with C++ exception groups. It derives the needed
libstdc++ and libgcc_s versions from the imports. For Rust code built
with `-Cprefer-dynamic`, put `--rust-std PATH` after the SONAME. Both
languages can unwind through the same shared object.

```sh
echo 'extern "C" int answer() { try { throw 42; } catch (int n) { return n; } }' |
    g++ -O2 -fPIC -c -x c++ - -o answer.o
"$ref" -o answer.so -shared -soname answer.so answer.o
g++ -shared -Wl,-soname,answer.so -o other.so answer.o
"$ref" --compare-unwind other.so -shared -soname answer.so answer.o
echo 'extern int answer(void); int main(void) {return answer();}' |
    gcc -O2 -fPIE -c -x c - -o main.o
"$ref" -o client -rpath '$ORIGIN' -pie --dynamic-linker /lib64/ld-linux-x86-64.so.2 --glibc main.o answer.so
./client || test "$?" = 42
```

The binary has no interpreter or entry stub. Its `DW.ref` objects stay
private. Default-visible weak class descriptors use symbolic references
so that a definition in the caller can win. With `-Bsymbolic`, local
references use relative relocations. The [proofs](../verification/LinkReferenceDynamicSharedLanguageProofs.lean)
recover the selected pointer after loader writes and PLT calls. The
descriptor graph proof assumes local winners. The [mixed loader](../verification/LinkReferenceDynamicTlsScope.lean)
checks a dependency's system ABI imports against their names, types,
versions and providers before delegating them to the interpreter.

Use `--compare-unwind` with the original inputs and SONAME. Both
libraries must have a zero entry and no interpreter. The
[comparison](../verification/LinkReferenceDynamicRuntimeHandlers.lean)
checks the same per-function CFA, handler and interposition facts as
the PIE path. It also runs the [shared TLS comparison](link-tls.md#comparing-shared-libraries-with-code-and-tls)
on the same two files, including when the only private access serves
a C++ constructor guard.

[The replay](../verification/link_dynamic_exceptions.py) propagates C++
exceptions in both directions across the library boundary, checks
destructor counts and catches a second base subobject. A worker retries
a failed TLS constructor and destroys the object at thread exit in a
library with both public and private TLS. A Lean-linked PIE also runs
Rust and C++ personalities in a PIC library on two threads. Supply the
same `--rust-std PATH` when linking that client so its checks cover
the DSO's imports. Only the library needs a direct libstd dependency.
GNU ld and Bald supply independent clients and control libraries in
a separate search directory with the same SONAME. Each native library
is compared on its own. The native client is also compared against
the Lean link with `--against native/library.so` to check its actual
dependency graph. Lean links a fresh client directly against the
native library and runs it in all three binding modes. These tests
cover the reopened dependency, version, startup callback, CIE, LSDA,
personality and RTTI checks. [Virtual base catches](../verification/link_libc_virtual.py)
also exercise both sides of the shared library boundary with GCC and
Clang on opposite sides. Catches skip a private virtual base and a
protected fixed base, but succeed through a second public arm of a
diamond. The replay rejects a conflicting access bit in another
translation unit and a changed access bit in a linked image.

[Repeated-base tests](../verification/link_libc_repeated.py) cover
multiple nonvirtual copies, virtual and fixed copies of one type,
shared diamonds, and a class whose primary dynamic base is declared
after an earlier base. They also reject overlapping object offsets and
construction tables assigned to the wrong repeated subobject.

## Rust panics in a PIE

On x86-64 Linux with glibc 2.34 or later, the
[Rust fixture](../verification/link_libc_rust.rs) uses an ordinary
`fn main() -> ExitCode`. The compiler-generated C ABI wrapper calls
`lang_start_internal` in Rust std. The application reads the argument
count through `std::env::args_os`. A guard increments
a `thread_local!` counter on normal return and during panic cleanup.
`catch_unwind` handles either `panic!` or `resume_unwind` and drops the
payload. Both the cleanup and handler execute in the Lean-linked PIE.

Use the same rustc and shared standard library for compilation and linking.
With the dynamic front end built as [above](#dynamic-images), run

```sh
ref="$LEAN_PATH/LinkReferenceDynamicMain"
libdir=$(rustc --print target-libdir)
rustc --edition=2024 --emit=obj -Cprefer-dynamic -Cpanic=unwind -Copt-level=2 \
    -Crelocation-model=pie verification/link_libc_rust.rs -o rust.o
"$ref" -o rust-pie -rpath "$libdir" -pie --dynamic-linker /lib64/ld-linux-x86-64.so.2 \
    --glibc --rust-std "$libdir"/libstd-*.so rust.o
./rust-pie || test "$?" = 57
./rust-pie panic || test "$?" = 42
python3 verification/link_libc_rust.py "$ref" --bald target/debug/bald-elf
```

[The Rust reader](../verification/LinkReferenceDynamicRustStd.lean)
reads the SONAME, hash tables, dynamic symbols and versions of the
supplied libstd. It selects public unversioned Rust functions and
[sized data objects](link-tls.md#rust-threads-and-tls-destruction)
by their actual mangled names, plus `rust_eh_personality`. The system loader
locates this library and its dependencies at execution time. rustc's
LLVM zPLR encoding uses the same indirect personality and LSDA fields
as GCC. The reader also checks LLVM's catch and negative filter actions.

[PIE relocations](../verification/LinkReferenceDynamicFixups.lean)
allocate a GLOB_DAT slot for each distinct function used by GOTPCREL
indirect calls, tail jumps or RIP-relative pointer loads. Pointer loads
preserve the output register, including the REX.R bit. Vtables and panic source
locations use RELATIVE pointers to local code and data.
[`TlsStartup.pointer`](../verification/LinkReferenceDynamicImportProofs.lean) connects the instruction and
its dynamic request to the word that the loader installs.
The [replay](../verification/link_libc_rust.py) also runs the objects
with GNU ld and Bald, including immediate binding and repeated resolution.

One object can contain a group of zR startup frames followed by a group
of zPLR frames with exception tables. Each FDE links to the CIE for
its group. One sorted header covers both, even when the order of code
differs from the order of the frames. The replay also links the same
body with an explicit C ABI entry point and just the zPLR group.
It checks register loads and calls against their original input slots,
and rejects an FDE targeting the other group's valid CIE.

### Rust personality decisions

[The model](../verification/LinkReferenceDynamicRustPersonality.lean)
uses the pinned Rust 1.100 [DWARF reader](https://github.com/rust-lang/rust/blob/0ef1bc386059596dada8fb65b50425aab2ea637a/library/std/src/sys/personality/dwarf/eh.rs)
and [phase rules](https://github.com/rust-lang/rust/blob/0ef1bc386059596dada8fb65b50425aab2ea637a/library/std/src/sys/personality/gcc.rs)
for x86-64 Linux. A gap is fatal. A call site without a pad
continues unwinding. A pad without an action or with a single
zero filter runs a cleanup. A single positive filter catches the
panic. A single negative filter acts like a catch except during
forced unwinding, which skips it. In Rust 1.100 a record with
a successor is a catch even if its first filter is zero.

[The proofs](../verification/LinkReferenceDynamicRustPersonalityProofs.lean)
derive the action from the accepted chain, bound the installed pad
by the function extent and give the same reply at corresponding PCs
after relocation in either image. An install reply carries the
offset from the current function start. The model covers one
personality invocation after the unwinder adjusts the return PC.

[The replay](../verification/link_rust_personality.py) reads the
actual PIE tables and calls libstd's `rust_eh_personality` through
[a test context](../verification/link_rust_personality.c). It tries
every byte offset with both IP conventions and two load addresses.
It compares the three phase replies, repeats cleanup with the handler
flag at a selected frame and checks the installed PC,
exception pointer and zero selector. Additional small tables exercise
linked actions, skipped negative filters and gaps. Malformed records
are rejected before invoking libstd.

```sh
python3 verification/link_rust_personality.py "$LEAN_PATH/LinkReferenceDynamicMain" \
    "$LEAN_PATH/LinkReferenceDynamicRustPersonalityReplay" --bald target/debug/bald-elf
```

### Rust panics across codegen units

Pass the regular objects in order after `--rust-std LIBSTD`. The
[object pass](../verification/LinkReferenceDynamicExceptionObjects.lean)
coalesces the weak hidden personality references and keeps each
LSDA with its own function. The [action reader](../verification/LinkReferenceDynamicActions.lean)
follows LLVM chains with cleanups, a catch-all and the signed filter
-1 for an empty exception specification. `Libc.rustFilters` proves
that every accepted root terminates, each byte represents one of
these filters and the exception list ends at the type base.

The [replay](../verification/link_libc_rust_objects.py) compiles
[the same source](../verification/link_libc_rust_objects.rs) twice.
A Rust main built with one or four codegen units calls a C relay
compiled by GCC or Clang. A second crate exports the callee through
`extern "C-unwind"`. The program checks a normal result, a boxed
`u32` from `resume_unwind` and a string from `panic!`. Two separate
thread-local counters record the two cleanups. The replay follows
relative GOT pointers and the common personality, damages filters
and the discarded pointer, and compares executions with GNU ld
and Bald, including lazy and immediate binding.

```sh
python3 verification/link_libc_rust_objects.py "$LEAN_PATH/LinkReferenceDynamicMain" --bald target/debug/bald-elf --clang clang
```

This executable uses a shared libstd. The following replays also
exercise archive extraction and a bundled runtime. Rust language
semantics and the panic implementation are outside the proof.

### Indexed Rust libraries

A glibc PIE or shared library can take indexed GNU archives, including
rustc `.rlib` and `--crate-type=staticlib` output, in the regular input
list. Both frontends use the same [file reader](../verification/LinkReferenceArchiveIO.lean)
for thin archives. It resolves relative names from the archive directory
and reads each referenced path once per archive. A nested reference
must identify a physical member header in a regular GNU archive.
BSD inputs accept short and inline names and little-endian 32-bit or
64-bit ranlib tables in physical or sorted order.
The [archive reader](../verification/LinkReferenceDynamicArchives.lean)
checks the index against physical members, including the symbol tables
in rustc's metadata objects. Only extracted ELF members contribute
sections and frames. GNU mode searches at each archive position and
rescans until demands close. LLD mode makes earlier members available
to later requests. A weak undefined name alone cannot extract a member.
The startup stub provides the initial demand for `main`.
Extraction precedes COMDAT selection and section collection.

A static library with an independent TLS accessor can link with just
`--glibc`. To use shared Rust allocation and panic support, put
`--rust-std LIBSTD` before the inputs. Its checked exports participate
in selection, so matching runtime members bundled in a staticlib stay
unselected. Use the same rustc for the archive, caller and standard
library. This route still requires that shared library at run time.

[The proofs](../verification/LinkReferenceDynamicArchivesProofs.lean)
connect archive positions to ELF declarations and the exact extraction
order. `memberInput` identifies the physical bytes and ELF declarations
at each slot. `selectedInput` recovers the original member when multiple
archives share a lazy extraction pool. A set of satisfied definitions
speeds up large staticlib searches.
The indexed search agrees with the ordinary resolver on every step.
After extraction the linker shares name buckets and GOT slot orders
between accesses. It copies packed sections using the array implementation
of the write queue. Lean checks these replacements against the original
list operations, including the order of weak definitions.
`link_libc_rust_archives.py` exercises the bundled and shared cases,
pthread isolation, C-unwind cleanup, lazy extraction, malformed indices
and truncated members against GNU ld and Bald. It runs `--compare-unwind`
on each independent executable. For an unresolved weak function, the
[guard check](../verification/LinkReferenceDynamicRuntimeWeak.lean)
follows the displacement from the end of the instruction, including
any trailing immediate. The guard and call must request the same weak
symbol with the original version. The replay supplies the function
with `LD_PRELOAD`, also runs without it and rejects a redirected guard.

The [archive replay](../verification/link_runtime_archives.py) combines
a nested Rust rlib with a C++ handler and a TLS accessor. It exercises
both extraction orders, a shared library, a packed PIE and repair after
a change to an external TLS initializer. It compares execution and the
TLS and unwind checks with Bald and GNU ld. For sorted and 64-bit BSD
indexes, GNU ld receives the same objects in a regular GNU archive.
Corrupt indexes, invalid nested offsets, missing files and stale
exports in unselected members must fail before publication.

### Rust panic support from a staticlib

For rustc's bundled runtime, compile the library with `-Cpanic=unwind`
and link the C caller followed by its archive with
`--gc-sections -pie --dynamic-linker /lib64/ld-linux-x86-64.so.2 --glibc`.
Omit `--rust-std`. The linker extracts std, alloc, core, compiler builtins
and the panic runtime on demand. It checks the headers of non-allocated
debug relocation sections and excludes their contents from the image.
The executable supplies a private handle even when std references
`__dso_handle` weakly.

The personality lives in executable memory. `TlsStartup.staticDispatch` follows
a frame search and the CIE indirection to its relative relocation and
proves the rebased target for all valid loader schedules. This path
still uses glibc and the system unwinder in `libgcc_s.so.1`. Their
imports use explicit symbol versions. The profile covers the checked
compiler and runtime inputs, with the reachable libc and unwinder APIs
listed in `LinkReferenceDynamicLibcInput`.

`link_libc_rust_static.py` exercises both normal return and a boxed
panic through a destructor on two pthreads, and checks the caught payload.
It checks the function, the dynamic dependencies, the frame index
and the relative addend in explicit and packed relocation formats.
It also runs `--compare-unwind` on GNU ld and Bald executables using
the same static library. Both the code and unwind metadata can move.

GNU ld sometimes keeps extra hidden weak functions such as `__udivti3`
when linking against libgcc_s. During GC [the reader](../verification/LinkReferenceDynamicGcHelpers.lean)
keeps comparison evidence for a whole function with one plain FDE
and no code relocations. [The liveness proof](../verification/LinkReferenceDynamicGcRuntimeProofs.lean)
restricts these records to discarded code in selected objects.
The candidate must keep the symbol hidden, weak and absent from the
dynamic symbol table. The [loaded range proof](../verification/LinkReferenceDynamicRuntimeRangeProofs.lean)
requires the complete original function bytes and decoded CFA program.
The replay changes an instruction in a retained helper and checks rejection.

### Unwinding between Rust and C++

With `--glibc --rust-std LIBSTD`, supply C++ and Rust regular objects
in either order. The [reader](../verification/LinkReferenceDynamicExceptionObjects.lean)
checks each object's personality reference and its relocation before
applying the corresponding LSDA rules. Each object can name one
personality. After discarding duplicate code, the writer emits a shared
zR group if needed and a separate zPLR group for each live personality.
One PC-sorted search index covers the entire stream.

[`groupedLanguages`](../verification/LinkReferenceDynamicExceptionObjectProofs.lean)
establishes one group per language and preserves its record order.
[`TlsStartup.reached` and `dispatch`](../verification/LinkReferenceDynamicTlsLanguageProofs.lean)
follow a rebased PC through the index, FDE backlink and CIE pointer to
the selected runtime symbol and its version. Once the loader has
resolved that symbol, its address is in the slot.
The C++ personality is versioned against libstdc++. The Rust personality
comes from the supplied shared libstd.

The [interop replay](../verification/link_libc_interop.py) links
[a Rust crate](../verification/link_libc_interop.rs) and
[a C++ caller](../verification/link_libc_interop.cc) compiled with GCC
or Clang. A C++ exception crosses a Rust `Drop` before a typed C++ catch.
A boxed Rust panic crosses a C++ destructor before `catch_unwind`.
The calls use `extern "C-unwind"` at the Rust boundary. Each thread
checks both TLS counters after every normal and exceptional return.
The replay compares GNU ld and Bald with Lean, switches the input order,
and rejects crossed backlinks, personality pointers and symbol indices.
It leaves catching a foreign exception outside the supported behavior.

[The imported TLS replay](link-tls.md#exceptions-with-imported-tls)
also runs this unwinding sequence with a Lean-linked provider. The
cleanup code updates thread-local state in both the executable and
the library. `TlsStartup.dispatch` and `TlsStartup.exceptionTable`
cover the frame references in the presence of the extra loader writes.

```sh
python3 verification/link_libc_interop.py "$LEAN_PATH/LinkReferenceDynamicMain" --bald target/debug/bald-elf --clang clang
```
