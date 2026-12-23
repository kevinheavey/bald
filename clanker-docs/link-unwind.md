# Checking unwind ranges after static relinking

This document has two parts: static files, and [dynamic programs and libraries](#dynamic-images) with C++ exceptions and
Rust panics. [System links](system-link.md#language-runtimes) describe how the linker reads unwind records, and
[what is proved](system-link.md#in-memory) about frames, handlers and classes in the files of every linker.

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

A loader finds `.eh_frame_hdr` through `PT_GNU_EH_FRAME`, so nothing has to register the records. An executable or
library only has this header if it is linked with `--eh-frame-hdr`, which compiler drivers pass.

```sh
export LEAN_PATH="$(mktemp -d)"
cargo build --locked -p bald-elf --no-default-features
(cd verification && python3 ../scripts/compile-lean.py --deps --exe LinkReferenceLinker --exe LinkReferenceCompare \
    --exe SystemLinkUnwindMain SystemLinkUnwindBoth)
ref="$LEAN_PATH/LinkReferenceLinker"
python3 verification/link_reference_unwind.py "$ref" --shared --bald target/debug/bald-elf
```

[This test](../verification/link_reference_unwind.py) sends a C++ exception and a Rust panic through a C++ and a Rust
library that have no handlers of their own, with and without section headers. All tests below take the same arguments,
and the C++ ones also `--clang PROGRAM`. `scripts/check-relr-proof.sh --dynamic` runs them all. Most link with the
Lean linker, GNU ld and Bald, run the program with late, immediate and repeated binding, and damage the file.

### Collecting a glibc PIE or runtime library

With `--gc-sections`, a record in `.eh_frame` stays exactly if its function does. It then keeps its exception table
and its personality routine alive. The linker keeps a needed exception table as the object has it. If a compiler put
the tables of several functions in one section, the types that dead functions catch stay too.
[The test](../verification/link_libc_gc.py) covers this, thread-local variables, constructors, callbacks from
libraries and `--as-needed`.

### Comparing dynamic unwind tables

`LinkReferenceCompare` checks the records, tables and references of another linker's file. `SystemLinkUnwindMain`
compares what an unwinder finds with them:

```sh
echo 'int main(void) {return 42;}' | gcc -O2 -fPIE -fasynchronous-unwind-tables -x c -c -o main.o -
gcc -pie -o other main.o
args=$(gcc -pie -o other main.o -### 2>&1 | grep collect2 | tail -1 | cut -d' ' -f3- | tr -d '"')
"$LEAN_PATH/LinkReferenceCompare" other $args
"$LEAN_PATH/SystemLinkUnwindMain" other $args
```

| Option of `SystemLinkUnwindMain` | What it prints |
| --- | --- |
| None | The number of functions, exception tables and classes, and the tables that it could not read |
| `--search=TYPE` | For each call site, [what happens](#searching-a-c-action-chain) to a thrown C++ type such as `_ZTIi` |
| `--convert=TYPE:BASE` | [Whether a handler](#class-handler-selection) for the second class catches the first |
| `--panics` | [What Rust's routine does](#rust-personality-decisions) at each offset |
| `--imports` | The C++ library's types that the model knows, with versions and sizes. Takes no file |
| `--lsda FILE SIZE` | The same as `--panics` for a single table |

A linker copies tables without reading them. So a damaged object can link and compare equal, and this command is what
refuses it.

| Test | What it covers |
| --- | --- |
| [system_link_unwind.py](../verification/system_link_unwind.py) | C++ and Rust programs and libraries of all four linkers |
| [link_libc_unwind_compare.py](../verification/link_libc_unwind_compare.py) | Records of plain C code. Changed rules, a record moved with its key, calls to an equal function |
| [link_libc_exception_compare.py](../verification/link_libc_exception_compare.py) | Exception tables without section headers. Exchanged types, changed actions and landing pads |
| [link_libc_data_compare.py](../verification/link_libc_data_compare.py) | Global data and tables of functions next to such code |
| [link_libc_cfa.py](../verification/link_libc_cfa.py) | An exception through a frame with [DWARF expressions](#recovering-the-caller) |

### Split PLT frames

GNU ld and Bald describe their PLT to unwinders. LLD and our linker do not. In a lazy entry, the rule changes once the
number of the function is on the stack:

| Code | Distance of the caller's stack pointer |
| --- | --- |
| Ordinary entry, a six-byte jump and a five-byte push | 8, and 16 from byte 11 on |
| Entry with [`endbr64`](link-tls.md#gnu-properties-and-protected-tls-calls), which is four bytes, and the push | 8, and 16 from byte 9 on |
| Entry in `.plt.sec` or `.plt.got`, which pushes nothing | 8 |
| First entry, which pushes the loader's word | 16, and 24 from byte 6 on |

[`LinkReferenceDynamicPltCfa`](../verification/LinkReferenceDynamicPltCfa.lean) runs the DWARF programs of both lazy
entries, and [`SystemLinkPltFrames`](system-link.md#in-memory) applies this to whole files.
[The test](../verification/link_dynamic_tls_properties.py) puts the rule of an ordinary entry on one with `endbr64`,
among others.

## C++ exceptions in a PIE

A function with a handler or cleanup has a record with the augmentation `zPLR`. It leads to the personality routine,
through a pointer that the loader fills in, and to the function's exception table (LSDA). Facts about these that tests
and theorems use:

- The pointers to the personality routine and to types (`DW.ref.*`) are weak, hidden and in COMDAT groups. All objects
  of a link share the first copy.
- A call site without an action but with a landing pad is a cleanup. An action has a filter: 0 for a cleanup, a
  positive number for a type, counted from the end of the table, and a negative one for an exception specification. It
  also has a distance to the next action. A type that is null catches everything.
- GCC can split a function into a hot and a cold part, each with a record and a table. The hot part's table can have
  types and no call sites.
- An object can mix `zR` and `zPLR` records in any order, and a record can refer past another CIE to an earlier one.
- In code for a PIE, GCC takes the address of an imported type with `lea`. The program then gets a copy of the type:
  32 bytes for a pointer type and 16 for a plain one.

The C++ library's types have these versions. A pointer type has that of the type it points to.

| Version | Types |
| --- | --- |
| `CXXABI_1.3` | Ordinary scalars |
| `CXXABI_1.3.3` | `char16_t`, `char32_t` |
| `CXXABI_1.3.4` | Decimal floating point |
| `CXXABI_1.3.5` | `nullptr_t`, 128-bit integers |
| `CXXABI_1.3.12` | `char8_t` |
| `CXXABI_FLOAT128` | `__float128` |
| `GLIBCXX_3.4` | Standard exceptions such as `std::bad_alloc`, and their destructors. Constructors from a C string are `GLIBCXX_3.4.21` |

| Test | What it covers |
| --- | --- |
| [link_libc_cxx.py](../verification/link_libc_cxx.py) | A cleanup that counts in a thread-local variable, and a catch-all |
| [link_libc_types.py](../verification/link_libc_types.py) | Handlers for several types, a base class and a fallback |
| [link_libc_mixed.py](../verification/link_libc_mixed.py) | Hot and cold parts, rethrown exceptions and mixed records |
| [link_libc_throw.py](../verification/link_libc_throw.py) | Direct throws, with GCC and Clang on either side |
| [link_libc_builtin.py](../verification/link_libc_builtin.py) | Versioned scalars, `const` pointers and `nullptr` |
| [link_libc_exception_ptr.py](../verification/link_libc_exception_ptr.py) | `std::exception_ptr` from a thread that has ended, for nine standard exceptions |

### Exceptions across translation units

[The test](../verification/link_libc_cxx_objects.py) throws through a C frame built with `-fexceptions`. Further
objects clean up, rethrow and catch. It uses three input orders and checks that all share one pointer for each type.

[`LinkReferenceDynamicActionProofs`](../verification/LinkReferenceDynamicActionProofs.lean) shows that the actions of
an accepted table end from each call site, with filters in range (`filters`, `rustFilters`), also if no call site uses
them (`dormant`).

### Inline functions and their frames

Each object has its own weak copy of an inline function in a COMDAT group, together with its exception table. The
losing copies go away with their records, whatever they hold. GCC puts the complete and base destructor of a class
(`D1`, `D2`) and the deleting one (`D0`) in one `D5` group, and Clang can use separate groups.

| Test | What it covers |
| --- | --- |
| [link_libc_inline.py](../verification/link_libc_inline.py) | Which copies and records stay, and a `noexcept` destructor that throws, which must end in `std::terminate` |
| [link_libc_displaced.py](../verification/link_libc_displaced.py) | Virtual destructors, and a base that the class's own vtable pointer moves away from the start |

### User-defined exception types

A class descriptor has a pointer to a vtable of the C++ library, 16 bytes in, a pointer to its name, and its bases:

| Kind | Bases |
| --- | --- |
| `__class_type_info` | None |
| `__si_class_type_info` | One pointer: a public, non-virtual base at offset 0. No flags |
| `__vmi_class_type_info` | Flags, a count, and a pointer and a word for each base |

The word has the offset of the base and two bits, for public and virtual. The offset of a virtual base is negative and
says where in the vtable the distance is. Bit 0 of the flags is for a class that occurs twice as separate objects, bit
1 for a virtual base that is reached in two ways. The descriptor of a derived class with one base has no flags, so
those of the base can matter.

[`LinkReferenceDynamicRtti`](../verification/LinkReferenceDynamicRtti.lean) reads these graphs and rejects cycles,
wrong flags and overlapping copies of a class. [Its theorems](../verification/LinkReferenceDynamicRttiProofs.lean) say
that the reading ends and that two ways to one object add up to the same place (`distinct`, `diamond`).
[`LinkReferenceDynamicRttiPath`](../verification/LinkReferenceDynamicRttiPath.lean) follows the pointers in memory,
and [`LinkReferenceDynamicVirtualPath`](../verification/LinkReferenceDynamicVirtualPath.lean) the vtable of a thrown
object. The access bits count on the way.
[`LinkReferenceDynamicVtableProofs`](../verification/LinkReferenceDynamicVtableProofs.lean) has the same for tables
that are used during construction.

### Template exception types

The name of a class is its identity, so `T<1>` and `T<2>` must stay apart. Compilers shorten repeated parts of a name
with numbers that count from its start. In the name of a construction vtable, the numbers count from the enclosing
class, so the same base is spelled differently there.
[`LinkReferenceDynamicClassNames`](../verification/LinkReferenceDynamicClassNames.lean) reads both. It knows nested
templates with types and integers as arguments, but no expressions or parameter packs. Equal names mean equal
descriptors, [in two files too](../verification/LinkReferenceDynamicClassNameProofs.lean) (`runtimeName`).

### Multiple inheritance

These tests throw from GCC's code into Clang's and the other way round. The values they return show that the pointer
to the base was adjusted and that a cleanup ran:

| Test | What it covers |
| --- | --- |
| [link_libc_rtti.py](../verification/link_libc_rtti.py) | Three levels with one base each |
| [link_libc_vmi.py](../verification/link_libc_vmi.py) | Two and three bases, nested |
| [link_libc_virtual.py](../verification/link_libc_virtual.py) | Virtual and private bases, diamonds, `dynamic_cast`, and a thrower in a library |
| [link_libc_repeated.py](../verification/link_libc_repeated.py) | The same base twice, as a plain one, a virtual one or both |
| [link_libc_templates.py](../verification/link_libc_templates.py) | Template classes that only differ in an argument, and a renamed one |

### Class handler selection

A handler for a base catches a class if some way to that base is public throughout and all ways, also the private
ones, lead to one object. So a second private copy hides a public one, but a private way to the same virtual base does
no harm.

[`LinkReferenceDynamicCatch`](../verification/LinkReferenceDynamicCatch.lean) computes this.
[It finds exactly the possible ways](../verification/LinkReferenceDynamicCatchProofs.lean) (`paths_exact`),
[does not depend on addresses](../verification/LinkReferenceDynamicCatchCompare.lean) (`conversionSame`), and
[always ends](../verification/LinkReferenceDynamicCatchPlacement.lean) for a graph that has been read
(`completeSearch`). [The test](../verification/link_libc_catch.py) compares it with real handlers for many
hierarchies, in the program and across a library.

### Searching a C++ action chain

[`LinkReferenceDynamicSearch`](../verification/LinkReferenceDynamicSearch.lean) takes a thrown type and an address
inside a call. It goes through the actions of the call site and returns the first handler that matches, a cleanup, or
that the exception goes on. An address outside of all call sites is a case of its own, in which the C++ library ends
the program. Besides classes it knows the standard exceptions, equal scalars, added `const`, `void*` and `nullptr`.
[Its theorems](../verification/LinkReferenceDynamicSearchProofs.lean) say that no earlier action matches (`firstOf`,
`missed`). It covers one frame of C++. The stack walk, foreign exceptions and the jump to the landing pad belong to
the runtime.

[The test](../verification/link_libc_search.py) compares it with programs that throw thirteen types, with the handlers
in two orders. It also asks libstdc++ about all pairs of the 95 types that `--imports` lists, and looks up their
versions and sizes.

## Exceptions in shared libraries

```sh
echo 'extern "C" int answer() { try { throw 42; } catch (int n) { return n; } }' | g++ -O2 -fPIC -c -x c++ - -o answer.o
mkdir -p bin && ln -sf "$ref" bin/ld
g++ -Bbin/ -shared -Wl,-soname,answer.so -o answer.so answer.o
echo 'extern int answer(void); int main(void) {return answer();}' | gcc -O2 -fPIE -c -x c - -o main.o
gcc -Bbin/ -pie -Wl,-rpath,'$ORIGIN' -o client main.o answer.so
./client || test "$?" = 42
```

A library's class descriptors have symbol relocations, so that the program's definition can win and both sides mean
the same class. With `-Bsymbolic`, a library uses its own. The pointers `DW.ref.*` stay private.

[The test](../verification/link_dynamic_exceptions.py) throws in both directions between a program and a library,
retries a thread-local constructor, and runs C++ and Rust code in one library. It mixes programs and libraries of all
linkers. [Virtual bases](../verification/link_libc_virtual.py) and
[repeated ones](../verification/link_libc_repeated.py) are also tested across a library.

## Rust panics in a PIE

`rustc` can call the Lean linker like any other. With `-Cprefer-dynamic` the program uses the shared `libstd` of the
toolchain, so it needs that directory at run time:

```sh
libdir=$(rustc --print target-libdir)
rustc --edition=2024 -Cprefer-dynamic -Cpanic=unwind -Copt-level=2 -Clinker=gcc \
    -Clink-arg=-B"$PWD/bin/" -Clink-arg=-Wl,-rpath,"$libdir" verification/link_libc_rust.rs -o rust-pie
./rust-pie || test "$?" = 57
./rust-pie panic || test "$?" = 42
```

[The program](../verification/link_libc_rust.rs) counts in a thread-local variable from a `Drop`, on return and while
unwinding, and catches the panic. [The test](../verification/link_libc_rust.py) links the object itself, also with
`resume_unwind`, and with a `main` of C type. LLVM's records use the same pointers and tables as GCC's.

### Rust personality decisions

`rust_eh_personality` of Rust 1.100 (its
[reader](https://github.com/rust-lang/rust/blob/0ef1bc386059596dada8fb65b50425aab2ea637a/library/std/src/sys/personality/dwarf/eh.rs)
and
[rules](https://github.com/rust-lang/rust/blob/0ef1bc386059596dada8fb65b50425aab2ea637a/library/std/src/sys/personality/gcc.rs))
decides like this:

| Call site | What it does |
| --- | --- |
| None for this address | Ends the program |
| No landing pad | Goes on |
| Landing pad without an action, or a single filter 0 | Cleanup |
| A single positive filter | Catches |
| A single negative filter | Catches, except in a forced unwind, which skips it |
| An action with a successor | Catches, even if the first filter is 0 |

[`LinkReferenceDynamicRustPersonality`](../verification/LinkReferenceDynamicRustPersonality.lean) is a model of one
call of it, and [its theorems](../verification/LinkReferenceDynamicRustPersonalityProofs.lean) connect it with the
table (`classified`) and bound the landing pad by the function (`landing`).
[The test](../verification/link_rust_personality.py) calls the real routine for each offset of all tables of a
program, in three phases and at two addresses, and for seven small tables.

### Rust panics across codegen units

[The test](../verification/link_libc_rust_objects.py) builds [a program](../verification/link_libc_rust_objects.rs)
with one or several codegen units. It calls a C function that calls another Rust library, and catches a boxed value
and a string. Both libraries count their cleanups. LLVM's tables have the filter -1 for an empty exception
specification.

### Indexed Rust libraries

An `.rlib` and a `staticlib` are archives, also with thin, nested or BSD ones.
[System links](system-link.md#which-inputs-it-has) say which members enter a link. A weak reference alone does not
extract one. The linker reads the symbols of the members and does not trust the archive's index.

| Test | What it covers |
| --- | --- |
| [link_libc_rust_archives.py](../verification/link_libc_rust_archives.py) | `rlib` and `staticlib` with a shared or a bundled `libstd`, and long chains of members |
| [link_runtime_archives.py](../verification/link_runtime_archives.py) | Thin, nested and BSD archives with 32- and 64-bit indexes, wrong indexes, and members that changed |

### Rust panic support from a staticlib

A C program can link a `staticlib` built with `-Cpanic=unwind`. `libstd` and the panic code then come from the
archive, and only libc and `libgcc_s` stay shared. The personality routine is in the program itself, so its pointer
has a RELATIVE relocation. The library reads `__dso_handle` through a weak reference, and the startup files define it.
GNU ld can keep hidden helpers such as `__udivti3` that no reference needs.
[The test](../verification/link_libc_rust_static.py) checks both forms of the relocation and panics on two threads.

### Unwinding between Rust and C++

A program with both languages has a CIE for each personality routine, and one table for all records.
[The test](../verification/link_libc_interop.py) sends a C++ exception through a
[Rust](../verification/link_libc_interop.rs) `Drop` and a Rust panic through a
[C++](../verification/link_libc_interop.cc) destructor, on two threads, with calls that are `extern "C-unwind"`. It
connects records with the other language's CIE and routine, which the comparison must refuse. Catching the other
language's exceptions is not supported behavior and is not tested.
[Another test](link-tls.md#exceptions-with-imported-tls) does this with the variables of a library.
