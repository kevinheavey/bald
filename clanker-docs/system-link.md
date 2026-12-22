# Linking against the installed system

[SystemLinkMain](../verification/SystemLinkMain.lean) takes the arguments
that `gcc`, `g++` or `clang` passes to `ld` and writes a dynamic Linux
x86-64 executable (PIE or not), a shared object or a static PIE. It reads the installed
`libc.so.6` and other libraries, the C startup files (`Scrt1.o`, `crti.o`,
`crtbeginS.o` and so on), archives and library scripts such as `libc.so`.
For `-static-pie` it takes `rcrt1.o` and `libc.a` instead.
There are no profiles for particular programs or section names.

## Run it

`gcc -B` looks for a program called `ld` in the given directory.

```sh
export LEAN_PATH=$(mktemp -d)
(cd verification && python3 ../scripts/compile-lean.py --deps --exe SystemLinkMain SystemLinkProofs)
mkdir "$LEAN_PATH/bin" && ln -s "$LEAN_PATH/SystemLinkMain" "$LEAN_PATH/bin/ld"
gcc -B"$LEAN_PATH/bin/" main.c work.c -lm -pthread -o program

cargo build --locked -p bald-elf --no-default-features
python3 verification/system_link.py "$LEAN_PATH/SystemLinkMain" --bald target/debug/bald-elf
```

A small C program links in about half a second, and a static one in
about three. [The test](../verification/system_link.py)
gets the exact linker arguments from `gcc -###` or `clang -###`. It links
each program with this linker, GNU ld, LLD and Bald, then compares output
and exit status. `--only NAME` selects cases.

## Stages

| Module | Work |
| --- | --- |
| `SystemLinkOptions`, `SystemLinkScript` | Read the command and library scripts |
| `SystemLinkInput` | Read objects, shared libraries and archives |
| `SystemLinkResolve` | Choose the definition of each name, in input order |
| `SystemLinkLive`, `SystemLinkFrames` | Drop losing groups, dead sections and their unwind records |
| `SystemLinkLower` | Make GOT and TLS code of a static PIE direct |
| `SystemLinkReloc` | The ABI formula, width and range of each relocation type |
| `SystemLinkScan` | Decide on GOT and PLT entries, copies and dynamic relocations |
| `SystemLinkLayout`, `SystemLinkTables`, `SystemLinkImage` | Place sections, build symbol tables and settle addresses |
| `SystemLinkWrite` | Write the bytes |
| `SystemLinkAudit`, `SystemLinkProofs` | State and check what the bytes mean |

## What a successful link means

The linker reads its finished bytes back before publishing them, starting
from the program headers as the loader does. It returns an error unless
every clause of [`Facts`](../verification/SystemLinkAudit.lean) holds.
`link_sound` proves that each successful link satisfies them, without
assuming that the writer is right. In particular:

- Input bytes outside relocated fields are copied unchanged (`byte_exact`),
  zero-filled storage is zero, and no two parts overlap (`spans_apart`).
  Contents have the access and alignment that they ask for.
- Each relocated field holds the value of its ABI formula, and it fits.
- Wherever the image is loaded, each pointer in the inputs holds the run-time address of its
  symbol plus the addend (`pointer_exact`). The same is true of GOT address
  entries (`slot_exact`), and of PLT jump slots once bound (`call_exact`).
- Dynamic relocations are exactly the planned ones, at distinct writable
  places. Each import names the version and library of the definition
  that was chosen, and DT_NEEDED lists those libraries in order.
- Each hash table finds exactly the defined rows of a name (`lookup_exact`).
- The RELRO range can be protected and holds no data that stays writable.
- A static PIE has no interpreter and no DT_NEEDED. All its dynamic
  relocations are RELATIVE or IRELATIVE and name no symbol (`alone_closed`).

The three pointer theorems assume that the loader follows the ELF rules for
bias and symbol search, with the executable first (`Bound`).

These choices are inputs to the theorem, not conclusions. Tests cover
them by comparing programs with the other linkers:

- which archive members and as-needed libraries enter the link, and which
  of several definitions wins
- which sections `--gc-sections` removes
- what the program does with the machine code of PLT entries
- the words and relocations of TLS entries, which are only checked against the plan
- the search table for unwinding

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

## Behavior worth knowing

- `--as-needed` keeps a library when it defines a name that is strongly
  referenced at that point, as in GNU ld.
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

- `-static` without `-pie`, targets other than x86-64, LTO objects that
  still need compiling, and compressed allocated sections.
- Version scripts and versioned definitions in objects. The
  [older dynamic command](link-dynamic.md#version-definitions-and-imports) has them.
- `-T`, `--defsym`, `--wrap`, `-Map`, `-r` and similar options.
- BSD archives.
- The output has no `.symtab` or debug sections, without an error.
  See stream 6 of the [roadmap](lean-linker-roadmap.md#stream-6-output-options).
