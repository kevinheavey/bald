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

## Stages

| Module | Work |
| --- | --- |
| `LinkReferenceSystem`, `LinkReferenceScriptSource` | Read the settings ([option list](link-options.md)) and inputs of a job, including library scripts |
| `SystemLinkInput` | Read objects, shared libraries and archives |
| `SystemLinkResolve`, `SystemLinkAdjust` | Choose the definition of each name, in input order, then apply options such as `--defsym` |
| `SystemLinkLive`, `SystemLinkFrames` | Drop losing groups, dead sections and their unwind records |
| `SystemLinkLower` | Make GOT and TLS code of a static PIE direct |
| `SystemLinkReloc` | The ABI formula, width and range of each relocation type |
| `SystemLinkScan` | Decide on GOT and PLT entries, copies and dynamic relocations |
| `SystemLinkLayout`, `SystemLinkTables`, `SystemLinkImage` | Place sections, build symbol tables and settle addresses |
| `SystemLinkWrite` | Write the bytes |
| `SystemLinkUnwind` | The unwinder's search |
| `SystemLinkAudit`, `SystemLinkProofs` | State and check what the bytes mean |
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
A placement script or an option that only the
[other static stages](link-reference.md#from-inputs-to-output) know keeps the
link there.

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
- Linker scripts (`-T`), and the rest of the [options out of scope](link-options.md#out-of-scope).
