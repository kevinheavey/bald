# Linking against the installed system

[The linker command](link-reference.md#the-command) takes the arguments
that `gcc`, `g++`, `clang` or `rustc` passes to `ld`. This document covers
the stages it uses for a dynamic Linux x86-64 executable (PIE or not),
a shared object, a static PIE or a static executable that uses
a C library. They read the installed
`libc.so.6` and other libraries, the C startup files (`Scrt1.o`, `crti.o`,
`crtbeginS.o` and so on), archives and library scripts such as `libc.so`.
For `-static-pie` they take `rcrt1.o` and `libc.a` instead, and for `-static`
`crt1.o`, `crtbeginT.o` and `libc.a`.
There are no profiles for particular programs or section names.

## Run it

`gcc -B` looks for a program called `ld` in the given directory.

```sh
export LEAN_PATH=$(mktemp -d)
(cd verification && python3 ../scripts/compile-lean.py --deps --exe LinkReferenceLinker LinkReferenceCommandProofs)
mkdir "$LEAN_PATH/bin" && ln -s "$LEAN_PATH/LinkReferenceLinker" "$LEAN_PATH/bin/ld"
gcc -B"$LEAN_PATH/bin/" main.c work.c -lm -pthread -o program

cargo build --locked -p bald-elf --no-default-features
python3 verification/system_link.py "$LEAN_PATH/LinkReferenceLinker" --bald target/debug/bald-elf
```

A small C program links in about half a second, and a static one in
about three. [The test](../verification/system_link.py)
gets the exact linker arguments from `gcc -###` or `clang -###`. It links
each program with this linker, GNU ld, LLD and Bald, then compares output
and exit status. `--only NAME` selects cases.

[A second test](../verification/system_link_languages.py) takes the same
arguments. It makes this linker the one that `g++`, `clang++` and `rustc`
call themselves, under both the GNU ld and the LLD name. The programs use iostreams,
containers, exceptions across libraries, `HashMap`, threads, panics and
thread-local storage. They are built with a static and a shared `libstd` or
`libstdc++`, and as executables, static PIEs, shared libraries, `cdylib`,
`staticlib`, `dylib`, `rlib` and procedural macros.

[A third test](../verification/system_link_scripts.py) links with
[placement scripts](#placement-scripts), and
[a fourth](../verification/system_link_efi.py) builds a UEFI program.

## Stages

| Module | Work |
| --- | --- |
| `LinkReferenceSystem`, `LinkReferenceScriptSource` | Read the settings ([option list](link-options.md)) and inputs of a job, including library scripts |
| `LinkReferenceSystemScript`, `SystemLinkScriptRead` | Read placement scripts |
| `SystemLinkInput` | Read objects, shared libraries and archives |
| `SystemLinkResolve`, `SystemLinkAdjust` | Choose the definition of each name, in input order, then apply options such as `--defsym` |
| `SystemLinkLive`, `SystemLinkFrames` | Drop losing groups, dead sections and their unwind records |
| `SystemLinkLower` | Make GOT and TLS code of a static PIE direct |
| `SystemLinkReloc` | The ABI formula, width and range of each relocation type |
| `SystemLinkScan` | Decide on GOT and PLT entries, copies and dynamic relocations |
| `SystemLinkLayout`, `SystemLinkTables`, `SystemLinkImage` | Place sections, build symbol tables and settle addresses |
| `SystemLinkScriptSelect`, `SystemLinkScript`, `SystemLinkSegments` | Place sections by a script instead |
| `SystemLinkWrite` | Write the bytes |
| `SystemLinkUnwind` | The unwinder's search |
| `SystemLinkAudit`, `SystemLinkProofs`, `SystemLinkScriptProofs` | State and check what the bytes mean |
| `SystemLinkFinish` | Hand the placement to the [output stage](link-output.md), for symbols, debug information and related options |

## What a successful link means

The linker reads its finished bytes back before publishing them, starting
from the program headers as the loader does. It returns an error unless
every clause of [`Facts`](../verification/SystemLinkAudit.lean) holds.
`link_sound` proves that each successful link satisfies them, without
assuming that the writer is right, and
[`system_sound`](../verification/LinkReferenceCommandProofs.lean) states
it for a whole run of the command. The output stage runs after the audit. It
changes nothing in the loaded part, except for the build ID and the place of
the section headers (`Stage.run_extends`). In particular:

- Input bytes outside relocated fields are copied unchanged (`byte_exact`),
  zero-filled storage is zero, and no two parts overlap (`spans_apart`).
  Contents have the access and alignment that they ask for.
- Each relocated field holds the value of its ABI formula, and it fits.
- Wherever the image is loaded, each pointer in the inputs holds the run-time address of its
  symbol plus the addend (`pointer_exact`). The same is true of GOT address
  entries (`slot_exact`), and of PLT jump slots once bound (`call_exact`).
- The two words passed to `__tls_get_addr` are the module and block offset of the
  symbol (`general_exact`). An initial-exec entry holds its distance from
  the thread pointer (`thread_exact`). A TLS descriptor asks the loader for
  the right symbol or offset.
- An unwinder that stops anywhere in a function finds an input frame
  description for that function in `.eh_frame_hdr` (`unwind_exact`), up to the
  start of the next one. Its CIE pointer, personality and LSDA are covered
  by the results on copied bytes and relocated fields.
- Dynamic relocations are exactly the planned ones, at distinct writable
  places. Each import names the version and library of the definition
  that was chosen, each definition has the version that its own name or the
  version script gives it, and DT_NEEDED lists those libraries in order.
- Each hash table finds exactly the defined rows of a name (`lookup_exact`).
- The RELRO range can be protected and holds no data that stays writable.
- A static PIE has no interpreter and no DT_NEEDED. All its dynamic
  relocations are RELATIVE or IRELATIVE and name no symbol (`alone_closed`).
- A [placement script](#placement-scripts) ran on the finished layout without
  a failure (`scripted_sound`).

The pointer and TLS theorems assume that the loader follows the ELF rules for
bias and symbol search, with the executable first (`Bound`, `Threaded`).

These choices are inputs to the theorem, not conclusions. Tests cover
them by comparing programs with the other linkers:

- which archive members and as-needed libraries enter the link, and which
  of several definitions wins
- which sections `--gc-sections` removes
- which names a version script or dynamic list matches
- what the program does with the machine code of PLT entries

## Language runtimes

No code here knows a compiler's records by their shape. A CIE is read by the
letters of its augmentation string, which give the pointer encodings, and an
FDE by those encodings, with 2-, 4- or 8-byte addresses. The linker does not
have to understand LSDAs, type information and vtables: they are data with
relocations, and `byte_exact` and `pointer_exact` say what they mean afterwards.
When a frame description goes away with its function, its references no
longer keep an LSDA or personality routine alive.

A search takes the last of several rows for one address, so descriptions of
empty functions sort first. LLD lets one hide the next function, and an exception
thrown through that function then ends the program.

## Static PIE

No loader runs. `_dl_relocate_static_pie` in `libc.a` finds `_DYNAMIC` and
applies the relocations, with IRELATIVE last, in `.rela.plt`. This leaves
three jobs to the [linker](../verification/SystemLinkLower.lean):

- `_start` reads `main` and `__libc_start_main` through the GOT before that
  code has run. The program crashes unless GOTPCRELX loads, calls and jumps
  become direct, so this relaxation is not optional. It applies to symbols
  that move with the image. Others, such as an absent weak function, keep
  a slot that needs no relocation.
- That code cannot process TLS relocations. Each access in code becomes
  local-exec with the [shared forms](link-pic.md#relaxed-tls-access). A descriptor or
  local-dynamic access in an unknown form is an error. A general-dynamic
  or initial-exec one keeps GOT words that the linker fills in.
- `__rela_iplt_start` and `__rela_iplt_end` are equal, because the
  resolvers have already been called when `libc.a` looks there.

The audit compares the output with the rewritten sections, so
`byte_exact` is about those. `run_shape` proves that rewriting keeps the
size and attributes of each section, and `direct_forms` lists the GOT
replacements. `LinkTlsLowerProofs` runs the TLS forms on a small machine model.

## Static executables

`System.suits` in [LinkReferenceSystem](../verification/LinkReferenceSystem.lean)
sends a static link here if one of its inputs, or a member of an archive, defines
an indirect function or has general unwind records or weak TLS references.
So does a [placement script](#placement-scripts) that the
[other static stages](link-reference.md#from-inputs-to-output) cannot read.
An option that only they know keeps the link there.

A static executable is linked like a static PIE, at a fixed address and with
three differences:

- It has no dynamic section, symbols or hash tables.
- `__rela_iplt_start` and `__rela_iplt_end` enclose `.rela.plt`, whose
  IRELATIVE entries `crt1.o` applies. The audit reads the relocations through
  these two addresses.
- `crtbeginT.o` registers the unwind records by the address of its own, empty
  `.eh_frame`. libgcc then reads them in sequence up to a zero word, so
  they have no gaps. The audit makes the same walk. GCC does not ask for
  `.eh_frame_hdr` here, and Clang does.

## Placement scripts

`-T` works for every kind of output. GNU ld's default scripts, as printed by
`ld.bfd --verbose`, link programs and shared objects in CI, and so does
the UEFI script of gnu-efi. A script can use `PHDRS`, `MEMORY`, `AT`, `INSERT`,
`PROVIDE`, `ONLY_IF_RO`, the `DATA_SEGMENT_*` functions and data statements.
Expressions, selectors and memory banks have the same readers as in the
[static stages](link-reference.md#script-placement).

A freestanding static executable stays with those static stages if they can
read its script. Everything else comes here. `freestanding` in
[LinkReferenceSystemScript](../verification/LinkReferenceSystemScript.lean) decides.

### How a script runs

[SystemLinkScriptSelect](../verification/SystemLinkScriptSelect.lean) gives
each input section to the first description that matches it. Sections
that the linker makes have the names that GNU ld uses, such as `.got`
or `.rela.iplt`. An unnamed one goes next to a similar one.

[SystemLinkScript](../verification/SystemLinkScript.lean) then carries out the
statements from the start. An expression can read a symbol, size or address that
comes later, so it repeats the run with the results of the last one until
they stay the same. `Final.Holds` says that a run on the finished layout
gives this layout again and that no statement fails. It follows that

- each `ASSERT` between sections held where it stands (`asserted`),
- each symbol got the value of its expression (`assigned`), and relocations
  use the final value (`script_symbol`),
- each section is at its load address in the physical addresses of the
  segments (`load_exact`), and
- data statements and fill patterns are in the file (`literal_exact`).

[SystemLinkSegments](../verification/SystemLinkSegments.lean) makes the
program headers, from `PHDRS` or by GNU ld's rules. Which description
takes a section is an input to the theorems. Tests compare it.

### Differences from GNU ld

- The RELRO part of a default script ends at a page boundary, so the loader can
  protect all of it. GNU ld also puts the first words of `.got.plt` inside.
- In a PIE, `end + 4` is still an address and moves with the program. GNU ld
  makes it absolute outside of a section. `ABSOLUTE(...)` does not
  move. GNU ld adds the load address to a GOT entry for an absolute symbol.
- Without `ENTRY`, the program starts at `_start`, not at the first
  byte of `.text`.
- Zero-filled memory joins the segment before it even if its load address
  differs. GNU ld starts a segment on the same page, and then Linux clears
  the data there.
- `NOLOAD` takes a section with contents only if they are zero.
- `.dynsym` and `.dynstr` need output sections of their own, because other
  linkers find the symbols by section header.
- `OVERLAY` is an error. Members share addresses, and a loader would map
  them over each other.

### Linux

A kernel for x86-64 links with its own `vmlinux.lds` and boots. The image has
the same load segments and symbol names as GNU ld's. This was checked with Linux 6.12.123
and is not in CI, because it needs a kernel build tree and QEMU:

```sh
for c in 64BIT PRINTK TTY SERIAL_8250 SERIAL_8250_CONSOLE BLK_DEV_INITRD RD_GZIP BINFMT_ELF SMP \
         MULTIUSER FUTEX PROC_FS HYPERVISOR_GUEST PARAVIRT PVH KALLSYMS MODULES JUMP_LABEL BUG; do
    echo CONFIG_$c=y
done > ../config
make O=../build KCONFIG_ALLCONFIG=../config tinyconfig
make O=../build -j"$(nproc)" vmlinux
python3 verification/system_link_kernel.py "$LEAN_PATH/LinkReferenceLinker" --build ../build --qemu qemu-system-x86_64
```

The kernel needed three rules that programs do not. Sums in relocations wrap at 64 bits,
since its addresses are at the top of the address space. `FLAGS` in `PHDRS` can
take away access that a section asks for. And `.got.plt` is
left out of a fixed-address program that does not use it.

## Behavior worth knowing

- An indirect function that a program exports is published as its PLT entry, so
  every module sees one address. GNU ld gives it two in a PIE.
- For a name with a version, only the version script node of that version
  can make it local, as in GNU ld. LLD lets the version in the name win.
- The [output stage](link-output.md) joins sections that are not loaded, for
  example `.comment`, probe notes and the `.rustc` metadata of a Rust `dylib`.
- `--as-needed` keeps a library when it defines a name that is strongly
  referenced at that point, as in GNU ld.
- `--flavor ld.lld` searches [in LLD's order](../verification/SystemLinkLazy.lean).
  An archive offers its members when it is read, and a strong reference before
  or after it takes one at once. A library stays if any object needs it. A test
  compares all orders of an object, two archives and a library with both linkers.
- A thin archive can list members of a regular archive. GNU ld and Bald
  read these too, but LLD does not.
- `--repair PREVIOUS` updates an earlier file and prints the number of
  stores. [LinkDeltaSystem](../verification/LinkDeltaSystem.lean) proves that
  the result or error equals that of a new link, whatever the earlier file holds.
- Data that a non-PIC program reads from a library is copied. All names of
  the same library address share the copy, as in LLD and Bald. GNU ld only
  joins weak aliases, so a strong alias still names the library's own data there.
- A read-only pointer to a library function needs the address of a PLT
  entry, which a PIE cannot store without a text relocation. This is an
  error. GNU ld warns and emits DT_TEXTREL.
- An executable link checks a library's own undefined references when all
  its dependencies are part of the link, as in LLD.
- `.ctors` and `.dtors` become `.init_array` and `.fini_array`, as in GNU ld.
- Only a static PIE relaxes TLS and GOT accesses. Elsewhere that only costs speed.
- An input section with the name of a linker-made one, such as `.got` or
  `.interp`, is an error.

## Limits

These fail with an error, except where noted.

- Targets other than x86-64, LTO objects that still need compiling, and
  compressed allocated sections.
- The [options out of scope](link-options.md#out-of-scope).
