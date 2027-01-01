# Format and option compatibility

Supported behavior and limitations per format and target. See
[usage](../README.md) for invocation.

Formats: ELF (x86-64 and the targets below), Mach-O (arm64, x86-64), PE/COFF
(x86-64, ARM64) and WebAssembly. Mach-O and PE/COFF cross-link natively on
Linux given target objects and SDK libraries.

## Shared CLI controls

- The universal model is format detection from inputs, with an explicit
  driver selectable by executable name or `--flavor`. Output switches such
  as `--dll`, `-dylib`, and `-bundle` apply to their own formats.
- In the native CLI, `--print-output-format` with ELF or PE/COFF inputs reports
  their output target. Without inputs it reports the configured default.
  GNU driver names use the configured target for this probe.
- `--threads=N`, `--threads N`, and `--no-threads` work across drivers.
  The last worker limit overrides `BALD_THREADS`. In GNU mode, bare
  `--threads` clears an earlier command-line limit.
- Use `--stats` for stderr, `--time-trace[=FILE]` for timing JSON, and
  `--dependency-file=FILE` for Make dependencies. An omitted or empty
  time-trace path uses `<output>.time-trace.json`. With a streamed image,
  choose named destinations for the reports. A closed stderr (a pipe whose
  reader has gone) loses the `--stats`, `--verbose` and `-y` reports, not the
  link.
- `--cache=0|PATH` controls the relink cache. ThinLTO object caching uses
  the [selected driver's option](../crates/bald-wasm/LTO.md#advanced-overrides).

## ELF

The sections below apply to every ELF target; each architecture's own section
adds what differs on it.

### GNU ld and LLD behaviour

ELF links follow LLD 23 unless GNU ld's behaviour is requested with
`--flavor ld.bfd` or by running Bald as `ld.bfd` (see the
[README](../README.md)). This document lists differences from the
reference linkers and known limitations.

In GNU mode, the first number and the last word of the version banner
both give the Binutils compatibility version. Bald's own release appears
between them. Gentoo's glibc 2.43 ebuild takes the first number from `-v`
to decide whether the linker supports IFUNC. Showing Bald 1.1.0 there
disabled runtime CPU dispatch for both x86 builds. Linux's
`scripts/ld-version.sh` reads the last word of the first `--version` line.

### Core linking

- ELF `--dependency-file` can still produce a Make rule after a failed
  link. Both modes report ordinary unresolved references, late relocation
  errors and fatal warnings after layout. Missing inputs leave a previous
  rule alone. GNU mode also reports duplicate definitions, architecture
  mismatches and a complete layout that it refuses (`ASSERT`, a full region,
  overlaps), and lists incompatible libraries opened during a successful
  `-l` search. LLD mode reports unresolved hidden references and missing
  `--defsym` targets. The failure paths protect inputs and the image from
  being overwritten by the rule. See [publication and recovery](link-transaction.md)
  for how this interacts with rollback.
- GNU `-t` and `--trace` list implicit linker scripts when they open.
  For instance, a `-lc` that finds a `libc.so` script lists the script
  before the shared library and archive in its `GROUP`. With a layout
  script, the script can appear earlier than the inputs it names.
  Explicit `-T` files and `INCLUDE` fragments have no separate trace line.
  LLD mode omits the script names. If input expansion itself fails,
  Bald can omit the partial trace GNU prints before the error.
- `--why-live` shows LLD's chains of references in Bald's own words.
  Without `--gc-sections` LLD prints nothing. Bald warns that nothing was
  collected, and shows the chain anyway.
- LLD checks the machine, ELF class and byte order of archive members
  and `--start-lib` inputs even when nothing extracts them. This includes
  LLVM bitcode with a readable target triple. A multilib build passing a
  32-bit `libm.a` by path to a 64-bit link fails this check, even if a
  later `-lm` finds the right library. With `--noinhibit-exec`, LLD
  warns and drops incompatible inputs before symbol resolution. A script
  output format takes precedence over `-m`, followed by the first target
  in input order, including unextracted members. GNU mode checks selected
  members.
- In GNU mode, where GNU ld's single archive pass would leave a symbol
  undefined, bald extracts lld's choice instead (`--warn-backrefs` reports
  these), so circular dependencies link without `--start-group`.
- `-b binary` symbols are `NOTYPE` in both ELF drivers (LLD 23 uses
  `OBJECT`).
- `.gnu.linkonce.*` deduplicates by name and against a single-member COMDAT
  group signed with its key in GNU mode. LLD mode does this only for the
  `get_pc_thunk.bx` names LLD knows and for uClibc-ng's `__get_pc_thunk_bx`,
  which both its i386 `crti.o` and `crtn.o` define (LLD 23 cannot link that
  libc's shared libraries).
- In LLD mode, Bald 1.1.0 gives some constants in `.gnu.linkonce.*` sections
  wrong addresses, without an error. It needs at least 256 mergeable sections
  of at most 1 MiB together, equal ones among them with different
  `.gnu.linkonce.*` names, and no script with `SECTIONS`. GNU mode is right.
- Split-stack prologues are never rewritten: both ELF drivers link such
  objects as they are, as GNU ld does (supply the runtime). A split function
  calling non-split code with a large frame can overflow its stack segment,
  which gold avoids by rewriting the caller's prologue.
- IFUNC/IRELATIVE: an x86-64 PIC image's word naming its own IFUNC with a
  non-zero addend is the `.iplt` stub plus addend, as in lld (GNU ld refuses
  it).
- In an x86-64, AArch64, ARM, ppc32 or ppc64le PIE, static PIE or shared
  library, a PC- or TOC-relative address of the image's own IFUNC
  (`lea f(%rip)`) is its `.iplt` stub, and GOT slots, data words and the `.dynsym` export (a `FUNC` at the stub) share it in both
  modes, as lld does. GNU ld 2.44 gives the GOT slot and data words the
  resolver's answer (`IRELATIVE`) and exports the IFUNC, so `&f` taken in two
  translation units compares unequal. Without such a reference GNU mode keeps
  GNU ld's `IRELATIVE` words and IFUNC export.
- In an x86-64 program at a fixed address, GNU mode makes the `.iplt` stub the address of an IFUNC that code calls directly or whose
  address it computes. LLD mode does it only if code computes the address, as LLD does.
- All names of an IFUNC share its stub in x86-64 programs, also in a PIE and in LLD mode: an alias, a name from `--defsym`, a name that
  only a library asks for, and a `static` name that only one file knows. So `&f == &alias` always holds, as C requires. With GNU ld and LLD 23 it doesn't if code computes the addresses or data
  holds them, except in some simple cases. LLD gives each name a stub of its own. For a name from `--defsym` it uses the resolver itself as the
  function, and the program crashes. If a library asks for a called name, GNU ld gives it another address than the program. GNU ld and LLD export
  names that no file of the program mentions with the resolver, and glibc doesn't start a program if a library asks for such a name.
- In an x86-64 shared library, all exported names of an IFUNC have one address, and so do all hidden ones, also with `-Bsymbolic`. In GNU ld and
  LLD 23, two hidden names differ, and in LLD two exported names with `-Bsymbolic` too. An exported and a hidden name of one IFUNC still differ in all three linkers: if `f` is
  exported and `hidden_f` is a hidden alias, then `&f != &hidden_f` in the library. The loader calls the resolver for `f`, and `hidden_f` has the address of a
  stub. To make them equal, Bald would have to export the stub, and each call from another module would take one more jump.
- Dynamic relocations that bind an IFUNC the output defines come after the
  other symbolic ones in both modes, as in GNU ld, so a resolver never reads
  a pointer that is not relocated yet. LLD sorts them among the others.
- A PIE or shared library refuses an absolute `.eh_frame` pointer to anything
  that moves, and a shared library a PC-relative one to a preemptible symbol
  ("recompile with -fPIC"). LLD mode refuses them even under `-z notext`; GNU
  mode, like GNU ld, writes text relocations (DT_TEXTREL) under `-z notext`.
- An executable's function pointer in writable data to an import stays a
  symbolic dynamic relocation on every target (except GNU mode's RISC-V
  position-dependent executable pointing at a library IFUNC, which takes a
  canonical PLT entry as GNU ld does); canonical PLT entries are only for
  address-taking code. That holds in GNU mode on RISC-V and LoongArch too,
  where GNU ld (LoongArch: 2.42) gives every non-weak imported function one even when the executable only
  calls it: that changes no program's behaviour, but it breaks pointer
  equality for a library's protected function (glibc warns "direct reference
  to protected function ... may break pointer equality", and the library and
  other objects then see different addresses).
- Both ELF drivers refuse an implicit canonical PLT address for a protected
  function and a copy relocation against a protected variable, on every
  target, even where GNU ld only warns. LLD mode keeps
  `--ignore-function-address-equality` and `--ignore-data-address-equality`.
- An executable's non-call PC-relative reference to a shared library's
  function (`lea f(%rip)`) gives it a canonical PLT entry, as lld does (GNU ld
  refuses it in a PIE). A direct reference to an `STT_NOTYPE` library symbol is
  refused as by lld (m68k and SH-4 keep GNU ld's behaviour).
- An input `.eh_frame` relocation outside every CIE and FDE (in or after a
  zero terminator) is refused in LLD mode, as LLD 23 does ("relocation is
  not in any piece"). This check applies with and without `--eh-frame-hdr`.
  Without a header, an unknown CIE augmentation such as g++ 2.95's `eh`
  leaves the FDE encoding unknown. Bald still checks record boundaries and
  relocation ownership throughout the section. GNU mode stops
  at the terminator and preserves a valid zero word. Garbage collection
  follows real relocations in that word from a retained table. GNU mode
  drops records after the terminator, which no unwinder reads, and warns once
  per link. GNU ld (2.42 to 2.47) warns and copies the whole section. This can
  put an address in the record length field, and it hides the records of
  later files, too. `ld.lld -r` writes such a file if `crtend.o` is not the
  last input.
  GCC's `gcc_cv_ld_eh_gc_sections` probe checks for a surviving exception
  table referenced by `.long .L0` in an otherwise empty `.eh_frame`. Losing
  this table made GCC 16 disable separate LSDAs and fail six assembly checks
  in `g++.dg/eh/pr119507.C`. Both the ordinary and `.text.startup` probes
  now give the GNU answer in GNU mode.
- `--emit-relocs` is refused with `-s`/`--strip-all` (outside `-r`), as by lld.
- `-r` writes each output relocation section in offset order even when a
  script places input sections out of file order (GNU ld PR 29259); each
  input section's records keep their own order.
- With a GNU partial-link script that collects `SHF_LINK_ORDER` records
  describing several text sections, the table follows the load addresses
  of the described inputs. Ties keep input order. Linux's module script
  does this for `__patchable_function_entries`, where the orphan text
  sections all start at zero. The first linked input determines `sh_link`.
  The Gentoo 6.18.67 and Vanilla 7.3.9 replays checked the targets and
  allocated contents of 10,000 modules. Compare relocation records by
  target and offset when the input tables arrive in different orders.
- When comparing BTF on those builds, account for the base kernel's
  type graph and for section order in the input to pahole. In 43 modules
  pahole 1.31 missed 84 per-CPU variables with GNU ld's section order.
  A non-allocated debug section starting at zero can cover the same address
  as `.data..percpu` in an ET_REL file. Permuting only the section headers
  reproduced the effect. Restricting pahole's address lookup to allocated
  sections produced matching BTF with either order.
- `-r` keeps a global defined only in a discarded COMDAT group copy as an
  undefined symbol of the same binding, as lld does, even when nothing
  references it; GNU ld drops it (ld-elf/undefweak-1). Final links drop it in
  both.
- With `-N`/`-n`, LLD mode starts the TLS block at its strictest alignment
  even when a later TLS section sets it (`.tdata` then an over-aligned
  `.tbss`). ld.lld 23 leaves the block where the first section falls, so the
  thread-pointer offsets it writes miss the variables and the program
  crashes.
- LLD mode handles only `.eh_frame` as unwind records. Dotted names such as
  `.eh_frame.extra` keep ordinary relocation and GC rules. GNU mode still
  collects them into the unwind table. With `-r -e _start --gc-sections`,
  ld.lld 22.1.8 even drops the exact `.eh_frame` of a live `_start` made
  with `.cfi_startproc`. A final link with ld.lld then has no FDE for it.
  Bald keeps that record so the next link can index it. See
  [the partial link test](../crates/bald/tests/elf/eh_frame.rs).
- `-r` in LLD mode extends the last record of an input `.eh_frame` over the
  alignment padding before the next input, as GNU mode (and GNU ld) do.
  ld.lld (18 to 23) leaves the zero fill, which reads as a terminator when
  the input's size is not a multiple of its alignment (GNU `ld -r` output
  trims the last FDE's padding: 0x2c bytes, align 8): every later record is
  lost, and a final link fails ("relocation is not in any piece") or, with
  GNU ld, aborts C++ throws. LLD mode only touches records at such gaps; GNU
  mode also folds bytes after an input's last record into it.
  Both modes also round the output section itself up to its alignment that
  way when it ends in a record: the next link would otherwise zero-fill the
  same gap. This happens when GNU mode drops a discarded COMDAT copy's FDE at
  the end (GNU ld leaves RISC-V tables unedited, so there the damage reached
  its own final links).
- `-r` in GNU mode keeps a zero terminator only in the last input
  `.eh_frame`, as GNU ld does (crtend.o's ends the table of a program that
  registers its frames). With a `-T` script or a section sort, which may
  place that input before others, it drops them all.
- `-r` in GNU mode without a script groups the output sections by kind, as GNU
  ld's default script does: notes, code, read-only data, TLS, data, zeroes,
  then what is not loaded. Within a kind they keep input order. Loaders of
  relocatable files rely on it. LLD mode keeps input order throughout, as LLD.
- `--gc-sections` keeps a `__patchable_function_entries` section that has
  no SHF_LINK_ORDER (GCC 9), with a warning, rather than collecting it
  silently; GNU ld refuses the link (PR 25490).
- Both ELF drivers default to GNU ld's `-z nostart-stop-gc`, including the
  ld.lld personality (ld.lld 13+ defaults to `-z start-stop-gc` and refuses
  references to collected markers): a `__start_`/`__stop_` reference keeps
  the sections it brackets.
- Under `-z start-stop-gc` marker references retain nothing (bald omits GNU
  ld's repeated-reference retention), but an explicit `-u` of a marker does.
- Both ELF drivers define GNU ld's hidden `.startof.SEC` and `.sizeof.SEC`
  for any output section a reference names (LLD leaves them undefined).

### Relocations and TLS (x86-64)

- GOTPCREL relaxation also rewrites a plain `R_X86_64_GOTPCREL` `mov` to `lea`,
  as GNU ld does, and an indirect `call` through it to a direct one, as Wild
  does (GNU ld 2.44 leaves that call indirect; LLD relaxes only GOTPCRELX), in
  executable sections of both ELF drivers. No GOT
  slot or dynamic relocation is left for such a reference. rustc emits the plain
  form for calls into other crates: Zed's debug build keeps 1.44M fewer GOT
  slots and relative relocations than LLD's. The plain form never becomes
  `mov $imm32`, as in GNU ld: without the GOTPCRELX promise the byte before the
  opcode may end the previous instruction rather than be a REX prefix, and the
  immediate rewrite would change it.
- Large code model: GNU ld's GOTPCREL64 and GOTPLT64 are accepted in both
  ELF drivers (LLD 23 and mold refuse them).
- GOT32 and SIZE32/SIZE64: SIZE32 is range-checked as signed, as in lld (GNU
  ld: unsigned), and a size the loader binds becomes a dynamic SIZE32/SIZE64
  record, as in lld (GNU ld copies the value).
- GNU mode links a few references GNU ld 2.44 refuses, writing LLD's value:
  references to a global absolute symbol from a PIE, and a
  position-dependent executable's 32-bit absolute word naming a shared
  library's symbol.
- An x86-64 PC-relative or GOT-relative reference (not a call) to an
  undefined weak symbol bound locally (hidden, or no loader binds it) is
  refused in PIC output, in both modes: the symbol is 0, which such a
  reference cannot reach (it would read the load address). GNU ld refuses it
  in a shared library; lld links it.
- Deliberate difference: Bald refuses an `R_X86_64_PC64` field of a shared library that names an interposable symbol, in both
  modes. LLD 18 (in writable data) and GNU ld 2.42 write a dynamic `R_X86_64_PC64`, but the loader of glibc 2.39 does not start
  such a program ("unexpected reloc type 0x18"). In GNU mode a 32-bit distance in writable data stays with the loader, as in GNU ld,
  because it maps libraries near each other.
- Deliberate difference: an executable's 32-bit or 64-bit distance to a library's symbol always uses a copy or a canonical PLT entry.
  For a variable named in writable data GNU ld leaves the field to the loader, and LLD does so for 64 bits, but these programs do not
  start: the library is too far away for 32 bits, and the loader does not know the type for 64. Where no copy is possible
  (`-z nocopyreloc`, a protected variable) and for an undefined weak symbol in a PIE, Bald reports an error.
- Deliberate difference: GNU mode warns if a program uses a library's variable directly and the library gives it no size, as an
  assembler label can. The program gets an empty place for it, as with GNU ld, so the program and the library both miss the
  library's value. GNU ld says nothing. LLD refuses the link.
- Local-exec TLS against a shared library's thread-local is refused on every
  target, as by lld; run as ld.lld, `--noinhibit-exec` only warns. A shared
  library's own local-exec access is refused with a message naming both
  causes: code built without -fPIC, or an explicit local-exec TLS model.
- IE in a library uses TPOFF64 with DF_STATIC_TLS in both ELF drivers, as
  lld does (GNU ld 2.44 sets no DF_STATIC_TLS on AArch64).
- APX REX2 `mov` forms relax like legacy ones. For a local TLS symbol in
  an executable, `R_X86_64_CODE_6_GOTTPOFF` on either operand order of
  an EVEX three-operand `addq` becomes an immediate add. This enables
  GCC's `gcc_cv_as_x86_64_code_6_gottpoff` check. Both drivers preserve
  all five source register bits as GNU ld 2.47 does. On this input LLD
  23.1.6 rewrites `%r24` through `%r31` to `%r16` through `%r23`.
  Other EVEX GOT references keep their slots. An EVEX TLS descriptor
  in an executable is refused, as in mold.
- For an empty i386 TLS block, the relaxed local-dynamic sequence ends
  with GNU ld's padding. GCC's `gcc_cv_as_ix86_tlsldm` checks for the
  `nop` after the thread pointer load.
- A TLS reference resolved to a non-TLS definition, or the reverse, fails the
  link on every target, as in GNU ld ("TLS reference in a.o mismatches
  non-TLS definition"); lld accepts it. Merging TLS and non-TLS input sections
  into one output section is also refused.
  Exception, as LLD: in LLD mode an untyped (STT_NOTYPE) symbol, defined
  or undefined, is never compared with the definition. LLD reports "TLS
  attribute mismatch" only for an STT_OBJECT/STT_FUNC symbol bound to a
  TLS one. So GCC's untyped `extern int errno;` links against a TLS errno
  (ncurses' configure probes this with `-static`). Its absolute and x86-64
  PC-relative fields take the variable's offset in the TLS segment, as
  LLD's do; a GOT load of it still differs (Bald relaxes it to the
  template's address, LLD keeps a GOT slot holding the offset). GNU ld
  refuses any differing type, untyped included, and GNU mode follows it.
  With no definition, a TLS and a non-TLS reference still fail in both
  modes (Mold #1788).
- Text relocations: under `-z notext` a read-only pointer word naming an
  import, including a library's protected symbol, stays a symbolic text
  relocation as in lld (LLD mode everywhere; GNU mode in PIC output off
  x86-64). GNU ld copies the object or gives the function a canonical PLT
  entry.

### Dynamic linking and symbols

- For a symbolic `R_X86_64_64`, GNU mode leaves the field zero and
  carries the addend in RELA. LLD mode with applied dynamic relocations
  writes the addend in the field too. Both leave `GLOB_DAT` slots zero
  and apply base-relative addends by default. Syslinux's x86-64 EFI
  module loader adds the symbol address to the field, so seeding it
  with the link-time address breaks calls to constructors.
- For a scripted x86-64 GOT with `-z nocombreloc` in GNU mode, the
  unclaimed table puts base-relative GOT records before input data
  records, as GNU ld does for the Syslinux EFI core. Its PE wrapper
  copies `p_filesz` bytes from file offset zero even when the first
  LOAD starts at a positive offset. On Gentoo's Syslinux 6.04 build it
  drops the final 128 bytes, including late GOT records if placed there.
- Deliberate (decided 12-19, Wild suite): GNU ld 2.44 rejects an
  `R_X86_64_32` word in writable data against a shared library's function or
  object in a non-PIE executable ("can not be used when making a PDE
  object"), having no 32-bit dynamic relocation to emit. Bald, like LLD 23,
  links it with a canonical PLT entry or a copy relocation, and the program
  runs.
- Deliberate (decided 12-19, Wild suite): under `--gc-sections` a kept debug
  section that refers to a COMDAT group's debug member does not keep the
  group. GNU ld 2.44 marks the whole group, code included, so it keeps dead
  code and fails on the group's undefined names; Bald, like LLD 23,
  collects it. Debug information should not keep code alive or decide
  whether a link succeeds.
- Deliberate (decided 12-19, Wild suite): in `-shared`, a call to a name
  defined only in a discarded COMDAT group imports the name (undefined
  dynamic symbol, JUMP_SLOT), like LLD 23. GNU ld 2.44 resolves the call to
  0, a jump to the image base. Executables are rejected by all three. See
  also the `--unresolved-symbols` entry (GNU ld PR 22126).
- A definition that leaves with a losing COMDAT group is no definition, and
  neither is one in a section that follows such a one (SHF_LINK_ORDER) from
  outside the group. A use of it from a loaded section fails in both modes,
  also a weak one, as with GNU ld and LLD. A definition in a follower still
  counts as a second one of its name, and the linker does not define a name
  such as `etext` itself if a follower has it.
- Uses that only debug or unwind sections have follow the linker of the mode.
  Example: `g` is in a COMDAT group in both files, the second file's copy also
  defines `h`, and only `.quad h` in the first file's `.debug_info` (or a
  function's address in its `.eh_frame`) names `h`. GNU ld 2.42 refuses the
  link ("undefined reference to `h'"), LLD links it with zero there. Accepted
  difference: if the reference in `.debug_info` is weak, GNU ld refuses that,
  too, and Bald links it in both modes. A file whose own `.eh_frame` describes
  a function that it lost links everywhere.
- Accepted difference: a word in writable data that points at a
  copy-relocated symbol (or a canonical PLT entry) gets `R_X86_64_RELATIVE`;
  GNU ld 2.44 and LLD 18 keep it symbolic (`R_X86_64_64` against the
  symbol, e.g. `DW.ref._ZTIi` in Wild's `exception` test). The symbolic
  form always binds to the executable's own copy: the main program is first
  in every lookup scope, `LD_PRELOAD` comes after it, only COPY lookups skip
  it, and glibc will not `dlopen` a PIE. Checked 12-19 with
  `LD_DEBUG=bindings`, an interposing `LD_PRELOAD` and a `dlopen`ed
  library: same values and behaviour. Bald's form saves a lookup and packs
  into DT_RELR.
- Deliberate difference: `ld -pie` with no `-dynamic-linker` and no shared
  libraries gets no PT_INTERP, giving a static-PIE-shaped image the kernel
  loads directly. GNU ld 2.44 names `/lib/ld64.so.1`, which does not exist on
  Linux. With shared-library inputs bald names the target's glibc loader.
- `-shared --dynamic-linker PATH` gives the library no interpreter, in both
  modes, as GNU ld (2.44 and master) and LLD do (GNU ld PR 16710 asks
  otherwise). Bald honoured it from 12-09 to 12-19; that broke 50 of Wild's
  integration tests, whose harness passes `--dynamic-linker` to every link,
  and its `linker-script.c` test, where a script starting SECTIONS at 0
  leaves no room for PT_PHDR. A library that also runs as a program (glibc's
  libc.so.6) brings its own `.interp` input, which still makes PT_INTERP.
- A shared library's definitions are looked up through its `.gnu.hash`, as
  the runtime loader does, when the table covers every visible definition. A
  library whose names were edited after it was linked keeps stale hashes (Go's
  cmd/go `TestBadSymbol` patches a cgo symbol name in `cbad.so`); GNU ld and
  LLD scan `.dynsym` and bind the edited name. When a link is about to fail
  on an undefined name that a library's `.dynsym` defines but its table
  misses, bald stops trusting the tables for the process and runs the link
  once more (`bald_dso_gnu_hash::retrying_without_tables`). Links that
  succeed do no extra work; warnings from the failed attempt print twice.
- Deliberate difference: a position-dependent executable with no
  shared-library inputs gets no `.interp` or PT_INTERP from
  `--dynamic-linker PATH` (also with `-static`, `-Bstatic` or
  `--export-dynamic`), in both modes, as with GNU ld. LLD 23 writes them but
  no PT_DYNAMIC, and ld.so crashes starting the program (checked 2026-12-15:
  a `_start: exit(7)` program linked by LLD 23 with
  `-dynamic-linker /lib64/ld-linux-x86-64.so.2` dies with SIGSEGV; LLD #107749,
  #109896).
- Symbol versions (both modes, where GNU ld 2.44 differs): a plain `foo` that
  is `foo@@V`'s own definition folds into `foo@@V` whatever node the script
  names it in (GNU ld refuses the link or exports a second default); a
  separate plain `foo` the script puts in another node W is exported as the
  non-default `foo@W`, so a name has one default version; in a node, an exact
  `local:` name hides `foo@V` despite a `global: *`; an exact `--dynamic-list`
  entry `foo` names `foo@@V`; and `.symver foo_base, foo@` is the hidden base
  version (versym 1h), placed where glibc finds it before `foo@@V` for
  unversioned references.
- An explicit reference to `foo@V` that names a library's default version
  `foo@@V`, while another input also defines `foo`, does not follow GNU
  ld 2.44. GNU ld's handling depends on the order and set of the other
  references. It may resolve the reference as plain `foo` and bind it to
  that other definition (checked with `.symver x, foo@V` in a PIE linked
  against four versioned libraries). It may instead report "undefined
  reference to `foo@V'", as it does when another object also references
  or defines plain `foo`. Or it may write a program that crashes at
  startup (an executable that also defines `foo`). Bald takes the
  executable's own `foo` when other modules can see it, as GNU ld does,
  but not a variable for the library's function or the reverse.
  Hidden, internal and protected definitions, and those that a version
  script or `--exclude-libs` makes local, do not answer it, and in a shared
  library no unversioned `foo` does (GNU ld refuses that link when `foo` is
  exported; LLD binds the library's). A wrapper library that keeps its own
  `foo` private and calls the real one through `.symver real, foo@V` would
  otherwise call itself. LLD mode always binds the library's. Otherwise
  Bald usually binds the library's `foo@V`, and only sometimes folds into
  an earlier library's `foo`. The
  rest of version binding agrees with GNU ld and LLD across 600 random
  programs that link against old libraries and run against new ones.
- In GNU mode a non-default `foo@V` folds its plain definition at the
  same section offset only when the bindings agree on weak versus strong.
  The i386 glibc 2.43 build needs both weak `open64@@GLIBC_2.1` and strong
  `open64@GLIBC_2.2` at one address. Its sotruss library calls plain
  `open64`. LLD mode follows the version script's node for the plain name.
- A GNU-mode executable keeps such a folded `foo@V` local unless `-E`, a
  dynamic list, a library's definition of the same `foo@V` or a library's
  reference exports it, so a library that defines plain `foo` keeps calling
  its own (binutils PR 18720). When a library references plain `foo`,
  GNU ld 2.44 refuses the link ("local symbol `foo' ... is referenced by
  DSO"); bald exports `foo@V` instead.
- Under `--gc-sections` a `.gnu.warning.SYM` warning is given only for
  references from kept sections (GNU ld 2.44 also warns for collected ones).
- `-Bsymbolic-functions` and `-Bsymbolic-non-weak-functions` bind only
  STT_FUNC, as in lld: an IFUNC stays interposable (GNU ld binds it).
- In LLD mode a `-Bsymbolic` library binds its GNU-unique data and
  thread-locals locally, as LLD 23 does, so it keeps its own C++ `inline`
  variable or `inline thread_local` instance. GNU ld names them, and the
  loader's unique table shares one instance. (ld.lld 18 named a unique
  thread-local's module word only; compare against LLD 23, not a distribution
  lld.)
- Under a dynamic list a library binds unlisted exports directly, including
  IFUNCs and thread-locals (GNU ld leaves those interposable), as lld does.
- `.symtab` writes hidden, internal and version-script-localized definitions
  as `STB_LOCAL` (keeping visibility, as lld does), and lists undefined
  globals without a version suffix, as lld and mold do. An undefined symbol
  in `.symtab` or `.dynsym` is `FUNC`, never `IFUNC` (GNU ld PR 10426; lld
  keeps the reference's IFUNC type). `__tls_get_addr` that TLS relaxation
  left unreferenced in a static link is not listed (GNU ld PR 4317; lld
  lists it), unless `--emit-relocs` or `-u` keeps it.
  Like GNU ld, GNU mode lists an undefined symbol only if an output
  `.dynsym` imports it, so not a hidden weak one, nor any once a script
  discards `.dynsym`: Linux's `sorttable` misreads runs of them and dropped a
  traceable function from an arm64 kernel (LLD-linked kernels lose it too).
- A shared library's protected symbols bind locally in both modes: pointers
  to them are `RELATIVE` relocations and their GOT slots need no dynamic
  relocation or relax away, on every target. GNU ld 2.44 keeps them
  symbolic (`R_X86_64_64`, `GLOB_DAT`; PR 33260). A protected IFUNC's words
  take the resolver's result (`IRELATIVE`) and it stays an IFUNC export
  (unless a PC-relative address makes its stub canonical, above); on
  s390x and LoongArch, whose words name the `.iplt` stub, the library exports
  that stub as a `FUNC` instead, so every module sees one address. A
  position-dependent executable's canonical PLT address for such a function
  differs from the library's (glibc warns), as with any protected function.
  `--retain-symbols-file` keeps only the imports it names.
- Deliberate difference from LLD: an executable's `foo@@V` is exported when a
  library asks for `foo@V`, in both modes, as GNU ld does. LLD 23 exports it
  only if a library of the command also defines `foo` or asks for it without
  a version, although it exports a definition spelled `foo@V`. So with LLD
  the library uses another definition of `foo@V`, or the program does not
  start if there is none.
  (`elf_dynamic_links/lld_exports_that_change_programs.rs`.)
- A library that **defines** only `foo@V` can also bring an executable's
  explicit `foo@@V` into `.dynsym`. In LLD mode this takes a named version
  node, even one with another name. A script assigning `V` to plain `foo`
  does not suffice. Garbage collection and identical-code folding use
  the same rule as the final export list.
- In both modes `-u _end` (or another image bound, such as `etext`) defines
  the name, and `-E` then exports it. An unrelated `--wrap` preserves
  these requests. A script can hide the name with `PROVIDE_HIDDEN`
  even when the link wraps that same bound. With `-E` alone GNU mode
  exports `_end`, `_edata` and `__bss_start`. LLD mode exports none.
  (`elf_dynamic_links/lld_exports_that_change_programs.rs`.)
- In GNU mode a GOT reference to a library's weak `environ` imports that name
  alone. GNU ld also lists the strong alias `__environ` as undefined. Nothing
  refers to that entry. With a copy relocation all the aliases are exported.
- An executable's writable pointer to a library object is a symbolic dynamic
  relocation, not a copy; code reaching an object directly still copies it.
- Deliberate difference: after `--defsym g=v+8`, or `g = v + 8` in a script, `g` moves with a PIE
  or shared object, as in LLD. GNU ld 2.42 exports it as SHN_ABS, to which glibc doesn't add the load
  address, and writes a data word that names `g` without a relocation, so programs that use `g` crash.
  `.symtab` says SHN_ABS, as GNU ld's does. A number (`--defsym g=0x1000`) and `ABSOLUTE(v)` stay absolute.
- Deliberate difference: copy relocations give each library address one slot
  in both drivers, and every name the library defines there binds to it (and
  is exported). GNU ld gives two strong names at one address separate copies
  and exports only some aliases, so the library's reads through one name miss
  the program's writes through another. Under `--gc-sections` GNU ld 2.44
  does not even export a weak alias of a copied strong symbol the program
  names (`s2` copied, the library's `w2` left alone): after `s2 = 12` the
  library's `w2` still reads 2 (LLD and Bald export `w2`; Wild's
  `copy-relocations` test).
- Deliberate difference from LLD: such a name is not exported if an earlier
  library defines it too (nor by GNU ld). Without a copy the loader would
  bind it to the earlier library's variable. LLD 23 exports the copy under
  that name, which also replaces the earlier library's own variable for that
  library's code. (`elf_dynamic_links/lld_exports_that_change_programs.rs`.)
- Under `--gc-sections` a `--defsym` alias of a `__start_`/`__stop_` symbol
  keeps its sections (GNU ld and lld refuse the link).
- Under `--gc-sections` a name only collected code referenced is no import,
  and an `--as-needed` library nothing live uses is not needed (lld; GNU ld
  keeps the library). A relocation in a kept non-allocated section is a use:
  a retained (SHF_GNU_RETAIN) one in both modes, as in LLD, and in GNU mode
  also a kept debug section, as GNU ld marks every name the debug sections
  it keeps refer to (an undefined name only `.debug_info` names stays in a
  shared library's `.dynsym`).
- `-u SYM` (EXTERN, `--require-defined`, and GNU mode's entry symbol with
  them) is a reference: an `--as-needed` library defining SYM is needed in
  both personalities, as in GNU ld after PR 32816 (GNU ld 2.44 and LLD 23
  drop it), unless an object defines SYM (in GNU mode, an earlier one). In
  GNU mode the link then selects the same libraries and archive members as
  GNU ld does with an object that refers to SYM in front of all inputs. So a
  later archive's definition of SYM is not extracted, where GNU ld through
  2.45 drops the library and extracts it. With LTO inputs Bald keeps the
  library and extracts it too, as those releases do. No
  `.dynsym` import is added for it in LLD mode. Under `--wrap=SYM` with a
  defined `__wrap_SYM` the wrapper answers it instead.
  Known gap: without `--gc-sections`, LLD 23 also keeps an `--as-needed`
  library that only `-e SYM` names, and imports SYM. Bald's LLD mode drops
  the library and warns that it cannot find the entry symbol. The start
  address is 0 with both, so an executable linked this way cannot run.
- A shared library's definition does not answer a name an object refers to
  with non-default visibility, even weakly: the name's other references
  extract an archive's definition. Known gap: where the only such reference
  is a weak one in an archive member, Bald fails with "hidden symbol ...
  isn't defined" (GNU ld links; LLD 23 does if the member comes before the
  library).
- GNU mode keeps no `--as-needed` library for a reference that only shared
  libraries make if one read before it, kept or itself loaded so, needs it: the
  loader brings it in. A later archive then defines the names it would have. A
  library that is dropped draws in no archive members either. Selection is
  compared with GNU ld 2.44 by links in which every name has a definition: of
  14,000 without groups 1 differs, with groups about 3 in 1,000 (before: 63 and
  9 in 1,000). Known cause of some: a library in a group whose own references
  draw in the member that needs it. Where the two versions differed in about
  80,000 other links, GNU ld agreed with this one in about 230 and with the one
  before in 5, all with several libraries in a group that need each other.
- GNU mode reconsiders an `--as-needed` library in a group on each of its
  passes, as GNU ld does (`elf_gnu_resolution/group_pass_shapes.rs`). If a
  later pass loads a library in front of one that is already loaded, the one
  that loaded first supplies the names that both have
  (`elf_gnu_resolution/group_library_loading_order.rs`). Known
  gaps, each needing one name defined several times: of two such libraries
  without references of their own, where only a member extracted on a later
  pass between them refers to the name, the first is kept (GNU ld: the
  second); and a COMMON that one library defines as a function and a later
  one as data does not take an archive's data definition (GNU ld extracts
  it).
- Deliberate difference: an undefined reference ignored with
  `--unresolved-symbols` or `--noinhibit-exec` stays a dynamic import
  wherever a loader runs, so the loader binds or reports it, as LLD does;
  GNU ld 2.44 resolves it to 0 outside RISC-V (PR 22126, closed WONTFIX), so
  a call jumps to address 0. The cost: unless some module defines the name,
  a `-z now` program fails to start ("symbol lookup error") even if it never
  calls it, where GNU ld's runs.
- Undefined weak references stay in `.dynsym` and writable words naming them
  are symbolic relocations, except in i386, x86-64, RISC-V and LoongArch
  position-dependent executables (and GNU-mode x86 PIEs for data-only
  references), where they are 0. `-z nodynamic-undefined-weak` resolves them
  to zero; `-z dynamic-undefined-weak` requests loader binding. In LLD mode, a
  PIE with no DSO inputs resolves them to zero, as LLD 23 does.
- `--pack-dyn-relocs=android` puts IRELATIVE records in `.rel[a].plt`, as LLD
  does. Without PLT entries, `.got.plt` then holds only the loader's words
  (LLD reserves too few on some targets), DT_PLTGOT names it, and
  DF_BIND_NOW is set, which LLD leaves out: glibc writes those words when it
  binds lazily (always on LoongArch and RISC-V), and its lazy LoongArch loader
  refuses the records. PowerPC and SPARC get neither, as their loaders want
  more than these words.
- LLD's `--unique` keeps `.preinit_array`, `.init_array`, `.fini_array` and
  `.ARM.exidx` whole. LLD 23 splits the arrays, and its programs crash. Bald
  does too where one that a script describes may have no room for the rest,
  or holds thread-local data.
- IBT outputs get landing pads in the PLT with mold's layout.
- `-z retpolineplt` (x86-64, i386) writes lld's retpoline PLT and retpoline
  IFUNC stubs; it outranks the IBT PLT, and `-z force-ibt`, `-z ibt` and
  `-z mark-plt` are refused with it.
- `-z pack-relative-relocs` sizes `.relr.dyn` as lld does (it never shrinks
  during layout; spare words are padding).
  Words go to `.rela.dyn` if only layout knows the `SUBALIGN` of their output
  section, for example `SUBALIGN(SIZEOF(.relr.dyn) ? 1 : 8)`: they may end up
  at odd addresses, which the table can't hold. Bald used to refuse such
  scripts with an internal error, and GNU ld 2.42 aborts. LLD does what Bald
  does now. So on x86-64 no later round of the layout takes a word out of the
  table. A table of only padding would still load: glibc and musl skip it.
- LLD mode writes `PT_DYNAMIC` before `PT_TLS`, as GNU ld does and LLD does
  not. uClibc-ng's loader reads `PT_TLS` with the load bias that it learns from
  `PT_DYNAMIC`, so a program with thread-locals crashes in LLD's order.
- LLD before 23 spelled memory tagging `--android-memtag-mode=`,
  `--android-memtag-heap` and `--android-memtag-stack`, which Clang up to 22
  and Android's NDK r30 pass. Both modes take them, and give a dynamic AArch64
  output the tags and any output the note, as LLD 21 does.
- LLD 23's `-z memtag-*` options work in LLD mode (LLD 23 itself crashes
  writing a dynamic executable's tags); GNU mode ignores them. As in LLD, a
  global is tagged only if every object that mentions it records it: code
  built without `-fsanitize=memtag-globals` reaches globals untagged. LLD
  also tags common symbols, which Bald leaves untagged.
  With tagged globals the loader reads every RELATIVE place as a tag offset,
  so no address is stored there and `--apply-dynamic-relocs` is refused. `-r`
  drops the tagging records in both modes: merged ones cannot say which input
  reaches a global untagged.
- LLD mode's `-z wxneeded` and `-z nobtcfi` write LLD's section-less
  PT_OPENBSD_WXNEEDED and PT_OPENBSD_NOBTCFI headers (PF_X, all else 0,
  after PT_GNU_STACK) on every target; GNU mode warns that they are ignored,
  as GNU ld does. For an ELFOSABI_OPENBSD output LLD also covers
  `.openbsd.mutable`/`.randomdata`/`.syscalls` with PT_OPENBSD_MUTABLE/
  RANDOMIZE/SYSCALLS headers (and lays those sections out its own way);
  Bald does not.

### Debug information

- `.ctf` merging reads CTFv1/v2 and GNU CTFv3 in either byte order and emits
  uncompressed GNU CTFv3. Upgraded-v1 wire version 2, nested parents and
  incompatible data models are refused. Default limits: 256 MiB expanded
  metadata, 1,000,000 types, 8,000,000 references, 128 MiB strings, 65,536
  dictionaries (counts are before deduplication).
- `--strip-debug-non-line` is refused.
- `--debug-names` merges compiler-provided DWARF 5 `.debug_names` (it does not
  generate one from plain DWARF). DWARF64, type-unit indexes and `-r` are
  refused.
- Under `--wrap=foo`, references to `foo` from debug sections (`.debug*`,
  `.zdebug*`, `.stab*`, `.line`, `.gnu.linkonce.wi.*`) still resolve to
  `foo`, so a unit's `DW_AT_low_pc` names the function it describes, as GNU
  ld does (PR 16910); only references spelled `foo` are unwrapped, so
  `__wrap_foo` and `__real_foo` keep their targets. LLD mode does the same,
  although ld.lld wraps there too.
- With `--wrap=foo`, ld.lld also loads an archive member that defines
  `__real_foo`, although no reference keeps that name. Bald leaves out this
  member unless something else needs it, so its other definitions do not
  count either: if it also has a strong `__wrap_foo` and another file a weak
  one, references to `foo` go to the strong one for ld.lld only.
- With `-shared --wrap=foo`, ld.lld doesn't export a COMMON `foo` unless a
  file refers to `__real_foo`. Bald exports it, as both export every other
  definition of `foo`: without it, other files would miss a variable that the
  library defines.
- Known gap: a file that defines `__real_foo` and uses it itself reads its own
  one in LLD mode if only a shared library has `foo`. ld.lld leads it to `foo`.

### Identical code folding and ordering

- Repeat `--bp-compression-sort-section=GLOB[=LAYOUT[=MATCH]]` to group
  ELF input sections independently for compression. For example,
  `--bp-compression-sort-section=.rodata.strings.*` matches input names
  before the linker combines them into `.rodata`. The lowest explicit match
  priority wins, with ties going to the last flag. Groups follow startup
  code in increasing layout priority (default zero), then glob order.
  `--bp-compression-sort` applies to remaining code or data. Linker script
  boundaries and fixed sections such as `.init` still constrain placement.
  Combining a section pattern with `--call-graph-ordering-file` is an error.
- A startup profile permits in-place edits when the section sizes, symbol
  identities and other layout inputs remain stable. Editing a section used
  for compression requires new placement. For example, a code change can
  still patch a link with `--bp-compression-sort=data`. Changing the profile
  itself invalidates the layout, even when the path stays the same.

- ICF keeps 32-bit ARM functions apart when their `.ARM.exidx` entries differ
  or name an `.ARM.extab` record, as it does for `.eh_frame` and LSDAs
  elsewhere. LLD 23 compares only the code, so an exception through the
  folded function restores the survivor's registers or runs its handlers.
- `.symtab` omits symbols in sections ICF folded, as mold does
  (`--emit-relocs` keeps them).
- `--shuffle-sections` seed 0 is fixed, not random, and the permutation is
  bald's own.

### Linker scripts

- GNU mode tracks `HIDDEN` and `PROVIDE_HIDDEN` separately from ELF
  visibility. These directives make a script definition local. A plain
  assignment or `PROVIDE` can inherit hidden visibility from an object
  reference or an alias target and keep global binding. This matters for
  x86 Linux's `__pi__text` and entry-point aliases in `System.map`.
  Dynamic exports and version scripts still apply their own binding rules.
- A difference between two script locations is a length, including when
  one location is inside an output section and the other is between
  sections. Linux uses `text_size = _etext - _stext` in the expression
  that advances `.` for `.orc_lookup`. Adding the section base twice would
  inflate that table or wrap the location counter at high kernel addresses.
  In GNU mode this holds for a symbol set to `.` between sections and used
  inside one too (`_image_ram_size = . - _image_ram_start` in Zephyr).
- A `KEEP` in `/DISCARD/` keeps what the section refers to under
  `--gc-sections`, as in GNU ld and LLD. Zephyr's first link discards its
  interrupt list that way, and the handlers it names must stay.
- A `MEMORY` region declared twice is a warning (lld refuses). Region
  expressions depending on script symbols are unsupported in `TYPE`.
- In LLD mode padding up to an empty section at the end of a `PHDRS` LOAD with
  its own load address (`AT>`) is not loaded, and takes no `AT>` room. LLD
  loads it, and moves the next section's load address past it (LLD #64571).
- In GNU mode an assignment ahead of every input (`f = g;` or `--defsym=f=g`)
  keeps archive members from being extracted for `f`, unless `-u`, `EXTERN`,
  the entry or an earlier expression asked for it, as in GNU ld.
- Deliberate difference from GNU ld: `PROVIDE(foo = 1)` never replaces an
  object's `foo`. GNU ld 2.44 does that if `--defsym=x=foo` comes before the `-T`
  script. `--defsym=x=end` equals `end`; GNU ld reads `end` before the data
  segment gets its final address, so that `x` is up to a page away from it.
- Under `-r` in LLD mode a script may merge a COMDAT group's member with other
  sections, as in lld. Bald then writes no such group and makes its symbols
  weak; lld (22) leaves the merged section in the group, so the next link can
  discard all of it. GNU mode keeps the member apart, as GNU ld does.
- `MEMORY` without SECTIONS replaces the layout in GNU mode, with every
  section an orphan. In LLD mode the default layout stays, and each section
  enters the region its flags select, or continues the last one an INSERTed
  description names with `>`. Like LLD, a region chosen by flags is not
  passed on to the next section.
- As LLD, `INSERT` in LLD mode also takes an anchor no script describes, if a
  section of an input has its name or LLD makes one of every link (`.got`,
  `.comment`). The description goes beside it before the orphans are sorted by
  kind, so it stays there only among sections of its own kind. Where such a
  description has no input sections, only `.` or data, its flags (LLD takes the
  section's before it) and so its place may differ from LLD's. LLD also makes
  an empty `.gnu.sgstubs` of every ARM link, so orphans can land after that
  description there and before it here.
- In GNU mode an `INSERT` script that describes `.data`, `.bss` or `.text` again
  (such as `.data (NOLOAD) : { ... } INSERT AFTER .bss;`) leaves the other
  sections of that kind where the default script has them. GNU ld moves them
  along with the new description. That stores the zeros of `.bss` in the file if
  loaded data follows it, or puts writable data in the page of the code.
- Where an `ONLY_IF_RO` or `ONLY_IF_RW` fails, LLD puts an orphan with the
  description's name in its place and sorts every description after it as if it
  were an orphan. Bald keeps the script's order, with the orphan by its kind.
- A plain number assigned to `.` inside an output section is an offset from
  its start, as in GNU ld and gold (`. = 0x3000;` in `.data 0x2000` ends at
  0x5000), including under `ld`, `ld.gold` and `bald`. As `ld.lld`, a number
  at or past `.` is an address, as in LLD (0x3000). LLD refuses one behind
  `.`; Bald reads that as an offset. A length added to an address
  (`. += mark - ADDR(.text)`) is only a length under every name, although GNU
  ld may add a section's address to it once more.
- `.tbss` takes no room in a `MEMORY` region, as in GNU ld, so the next
  section can share its address. LLD (23.1.5) moves the region past it, though
  not the location counter without regions (LLD #80336). A bare-metal script
  whose startup code uses the memory at `ADDR(.tbss)` as the first thread's
  live TLS block must reserve it: LLD's layout did so implicitly, and here
  `.bss` would silently overlap it. picolibc's GNU script does this with a
  `.tbss_space` section after `.tbss`:
  `.tbss_space (NOLOAD) : { . = ADDR(.tbss); . = . + SIZEOF(.tbss); }`.
- In LLD mode with `-z separate-code` the file is padded after the last code
  LOAD, unless the next LOAD starts on the page where that one ends. LLD (23)
  pads there too; the page is then mapped from later in the file, and what
  came before on it reads as zeros.
- In LLD mode a COMMON variable gives way to a shared library's initialized
  one of the same name that is at least as large, as in GNU ld (LLD #73693).
  LLD allocates its own. `--as-needed` then keeps the library, even if no
  section refers to the variable. A variable that is hidden, or that the
  version script names or makes local, always stays the output's.
- `-r` with `/DISCARD/ : { *(COMMON) }` keeps the COMMON symbols in LLD mode.
  LLD (23) drops them, and leaves relocations against them without a symbol.
- A script splitting RELRO into several runs gets one PT_GNU_RELRO (lld 23
  writes one per run); only the first run is protected unless only read-only
  data separates them.
- In GNU mode a script with `DATA_SEGMENT_ALIGN` and `DATA_SEGMENT_RELRO_END`
  but no `DATA_SEGMENT_END` gets no PT_GNU_RELRO, as from GNU ld, which drops
  the segment when nothing closes it.
- In LLD mode a script's sections that would open a PT_LOAD with no file
  bytes (empty or NOBITS sections, after a flag change or the RELRO end) on
  the previous PT_LOAD's page stay in that PT_LOAD. ld.lld 18 opens a new
  one, and Linux maps zero pages from its page start over the earlier
  segment's code or RELRO data, so those images crash or read zeros. The
  PT_GNU_RELRO likewise starts at the first page holding no writable data,
  so the loader never makes such data read-only.
- In LLD mode a `PHDRS` LOAD whose sections are all empty stays in the table
  (ld.lld drops it, LLD #94668). Its offset matches its address modulo the
  page size, since glibc refuses a library otherwise. One that would share a
  page with another LOAD names the next page boundary: loaders map the whole
  page of an address inside one, over the neighbour's contents.
  One whose sections were all dropped gets the first page boundary after the
  LOADs before it, since glibc refuses a library whose last LOAD ends at zero.
  When a LOAD holds the headers, an empty one declared before every other, or
  whose address is past the next one's, is dropped as in ld.lld: loaders take
  the first LOAD for the start of the image and want ascending addresses.
- In LLD mode an empty `.bss` at the end of a read-only `PHDRS` LOAD does not
  extend its memory past its file bytes, which loaders refuse. ld.lld drops
  the section when `--gc-sections` leaves it no input, or makes the segment
  writable otherwise.
- In LLD mode a section that only moves `.` is NOBITS, as in GNU ld (ld.lld
  writes PROGBITS zeros), except when it is read-only: loaders cannot zero
  the end of a read-only segment, and qemu refuses one. It stays NOBITS there
  too in firmware: under `PHDRS` that load no ELF headers (LLD #81657), or as
  the script's first section when nothing gives it an address (LLD #108482).
- GNU mode reads the `SIZEOF` of an unused backend table (`.got.plt`, `.plt`,
  `.dynbss`, ...) as 0 in a dynamic link or once there is a `.got`, on every
  target. In other links the section is undefined, as in GNU ld.
- In GNU mode an `OVERLAY` member always loads after the previous one unless
  the overlay has an `AT`. When any later section, even an empty one, sits
  above the member, GNU ld loads it at its run address instead, on top of the
  first member, and then refuses the overlap.
  One with an empty first member takes no `AT>` from the section before it.
- Under a `-z now` script's `.got` the GOT's own slots precede `.got.plt` (ld
  puts `.got.plt` first).
- Without a script, strings are not tail-merged, in both modes.
- An output section with no input sections that a script fills with data
  statements (`LONG`, `BYTE`, ...) is read-only (`A`) in both modes, even
  after a symbol assignment or `FILL`, unless its name implies otherwise
  (`.data`); GNU ld 2.44 makes it writable (PR 34024). One that only
  reserves space with assignments stays writable. The implicit `MEMORY`
  region is still GNU ld 2.44's in GNU mode: a section that starts with a
  data statement, `.data` included, matches `r` and not `w`; one that starts
  with an assignment or `FILL` matches `w`. (GNU ld also makes the former
  match `w` if an earlier statement uses its `ADDR` or `LOADADDR`; Bald does
  not.)
- In GNU mode an orphan joins the only description of its name when that holds
  nothing but data statements, as in LLD; GNU ld writes a second section of
  that name. The first orphan of an otherwise empty description does not fix
  its class either: one of another class (`@nobits`, not allocated) joins it
  too, where GNU ld separates them.
- In a scripted output section, branch veneers go beside code where a branch
  reaches such a place, as in GNU ld and LLD, rather than into a table that the
  script bounds with symbols.
- RISC-V and LoongArch sections and `MEMORY` regions are checked for overlap
  and overflow after relaxation. LLD mode still refuses a `.` that a script
  computes from the size of code (`. = . + (N - (. - start))`) when the
  unrelaxed code exceeds it; GNU ld refuses it too, LLD links it.
- GNU mode refuses a loadable section without a `MEMORY` region on every
  target. GNU ld 2.44 has the same check, but skips it wherever it may relax
  (Arm, RISC-V, LoongArch, `--relax`) and puts the section at address 0.
- LLD mode's `.eh_frame_hdr` has no rows for functions of no length. LLD 23
  can list one in place of the function that follows it, whose exceptions
  then end the program.
- In a joined `.sframe`, a function of no length comes before the one that
  follows it at the same address. GNU ld 2.42 can put it behind, and then
  a reader finds no way through the function that follows.
- With `--gc-sections`, LLD keeps each section without code that an FDE
  names, such as an LSDA or a string, also if its function is dropped
  (checked with LLD 18). GNU ld and Bald keep it only for a live function,
  in LLD mode too.
- A global defined in an input section the link drops (`/DISCARD/`,
  `--gc-sections`) stays defined to GNU-mode `DEFINED` and `PROVIDE`, as in
  GNU ld. LLD demotes it to undefined, so its `PROVIDE` of the same name
  defines the symbol; LLD mode reads the symbol as undefined but does not
  apply that `PROVIDE` (the choice is made before sections are placed).
- `ENTRY(sym)` inside `SECTIONS`, which GNU ld documents and scripts use,
  is read in both modes as a top-level `ENTRY` (lld refuses it). In LLD mode
  `ENTRY` followed by `:` there is still an output section of that name.
- An empty (0-byte) input file is read as an empty linker script, as GNU ld
  and lld do, but warns ("empty file treated as an empty linker script; was
  it truncated?") when its name ends in `.o`, `.obj`, `.a`, `.so` or
  `.so.N` (GNU ld PR 29284).
- `OUTPUT_FORMAT` must match the input class and machine, including the
  distinction between x32 and LP64. `TARGET(binary)` makes the script's
  later `INPUT`/`GROUP` entries and the later command-line inputs raw data.
- As in GNU ld, a GNU-mode link whose `-T` or `-dT` script names no
  `OUTPUT_FORMAT`, without `--oformat`, writes a raw image when the input
  format selected last (`-b`, or a `-T` script's `TARGET`) is binary; add
  `-b default` or `OUTPUT_FORMAT` for ELF. With `-r` this is refused, as
  `-r --oformat binary` is (GNU ld writes the raw bytes).

### Layout control

- `--filler=HEX` fills file gaps (mold 2.42 accepts it but zeroes them).
- x86-64 medium/large-model data stays out of the small-model window in both
  ELF drivers, as in lld, so a GNU-mode non-PIE whose `.lrodata` passes
  2 GiB pushes text out of 32-bit range (GNU ld puts `.lrodata` after
  `.bss`).
- `--oformat binary|ihex|srec` images are laid out as GNU ld does; with unwind
  tables they differ only by the 4-byte `.eh_frame` terminator.
  These formats require ELF inputs. In Bald's native CLI, `--oformat` and
  ELF `-m` emulations are errors on Mach-O or PE/COFF links.
- With `--section-start` or `-T<section>`, LOADs with different permissions
  that share a page become one, with a warning, as in GNU ld. Overlapping
  ones are refused.
- A `.tbss` placed (by `--section-start`, a script or orphan placement) below
  initialized TLS data is refused in both modes: it would lie inside PT_TLS's
  file image and start every thread with the file's bytes instead of zeros
  (GNU ld and LLD link it).
- GNU mode follows ld 2.44's load addresses around empty outputs. One that
  holds only empty inputs (every object has an empty `.bss`) and assigns a
  symbol or `.` moves the default region to its address; one that assigns
  nothing is ignored. Neither ends the load offset the sections before it
  gave, unless it lies above the next section and at or above the last
  tracked one, counting the linker's own empty outputs such as `.got`. A
  `/DISCARD/` between two sections in a region ends an inherited `AT>`.
- `--oformat binary` places sections by load address (`AT()`, `AT>`) in both
  modes and ignores `-pie`, `-shared` and `--build-id` there (LLD lays the
  image out by VMA and keeps the dynamic data).
- A default non-PIE image base below `-z max-page-size` is raised to that
  page, as in GNU ld 2.47 (PR 34184). A `-z max-page-size` above the
  target's default page separates only code from other LOADs, and one
  above 64 KiB ends RELRO on a 64 KiB boundary, so huge pages add no
  megabytes of file padding.
- In GNU mode with the built-in layout and an explicit `.text` address, a
  lone `.note.gnu.property` ahead of the code moves to the end of the
  read-only data as in GNU ld 2.47. This keeps `__ehdr_start` within reach
  of the code even when the assembler emits the note by default. An
  explicit address on the note still wins.
- LLD mode without `--image-base` moves the image base (and the headers)
  just below the lowest `--section-start`/`-T<section>` address when that is
  below the default base or more than 64 KiB above it; LLD refuses the
  first and pads the file up to the second. Assignments (a computed
  `--defsym` or a script without SECTIONS) and INSERT keep this default
  layout, segments included, as in LLD. `-Ttext-segment` is refused in
  LLD mode with LLD's message, which points to `--image-base`.
- `-n` gives one LOAD segment in both modes, as GNU ld does (LLD's separate
  R, R E and RW LOADs share pages, so the code loses execute permission).
  A `-n`/`-N` segment placed by address keeps its file offset congruent to
  its address modulo 4 KiB so the kernel can map it.
- With `-n` or `-N`, LLD leaves out PT_INTERP and PT_PHDR, so a program that needs a shared library crashes at its start. In LLD
  mode Bald keeps both for such a program, and it runs. Without a shared library, `-n` leaves them out as LLD does. GNU mode refuses
  these programs, as GNU ld does.
- GNU mode links `-pie` with `-n` or `-N` unpaged, as GNU ld does: the
  non-PIE `-n`/`-N` layout (from 0x400000 without a script), an ET_EXEC
  when the lowest LOAD is not at 0, still with DF_1_PIE and relative
  relocations. Like GNU ld it refuses ("PHDR segment not covered by LOAD
  segment") a PIE with an interpreter, which needs a PT_PHDR that only a
  `PHDRS` command can map in an unpaged image. That includes GNU ld's
  default interpreter, which bald leaves out of a PIE (see Dynamic linking),
  unless a script discards `.interp`. So `ld -pie -n x.o` fails, while edk2's
  firmware links (`PHDRS` with no PT_PHDR, `.interp` discarded) and
  `--no-dynamic-linker` PIEs link (checked against GNU ld 2.44, and edk2's
  links against 2.47, 2026-12-16). `--noinhibit-exec` does not turn the
  refusal into GNU ld's image whose PT_PHDR no LOAD maps.
- GNU mode's `--rosegment` puts the headers and read-only data before the
  code, as GNU ld 2.47 does (2.43 to 2.46 made the headers executable).
- With `PHDRS`, sections before the first tagged output take that output's
  segments for every declaration (GNU ld before 2.46 put them in the last
  named LOAD, PR 33720), and an untagged section never inherits
  `PT_GNU_EH_FRAME`.
- In GNU mode, a NOBITS output (`.bss`, or `NOLOAD` data) that a `PHDRS`
  `PT_NOTE` header names stays NOBITS. Other outputs in such a header become
  `SHT_NOTE`, as in GNU ld. GNU ld 2.44 also retypes the NOBITS output to
  `SHT_NOTE` and gives it zero-filled file bytes.
- A `PHDRS` segment without `FLAGS()` takes its permissions from the
  members that hold bytes; LLD also counts empty ones (an empty orphan
  `.data` makes a code segment RWE). Every personality warns, as GNU ld
  does, when a member's address and file position disagree with its LOAD
  (`AT()` load offsets that differ within one segment).
- `NOLOAD` on a non-allocated section (`.debug_info 0 (NOLOAD)`) keeps its
  relocated bytes; GNU ld fills it with zeros and LLD makes it NOBITS. Unlike in
  GNU ld, the names it references must be defined, as outside `NOLOAD`.

### mold output options

- `--zero-to-bss` stores all-zero writable data as NOBITS (not TLS,
  `.data.rel.ro`, mergeable or C-identifier sections, unlike mold).
- `--no-apply-dynamic-relocs` leaves zero at RELA dynamic-relocation places;
  refused on REL targets (i386, 32-bit ARM) and SH-4. `--apply-dynamic-relocs`
  is the default except on riscv64 and sparc64, and refused on sparc64.

### Diagnostics

- Executable stacks and RWX LOAD segments warn by default (`--no-warn-*`,
  `--error-*`). On sparc64, whose PLT is RWX, only `--error-rwx-segments`
  reports.
- Maps open with GNU ld's "Archive member included to satisfy reference"
  section, which tools parse.
- Every missing `-l` library and input file is reported before the link
  fails, in both modes, as GNU ld (PR 4437) and lld do.

### Command-line compatibility

- Every option in GNU ld's, gold's and lld's `--help` is implemented,
  accepted as a no-op, or refused by name with a reason (MRI scripts,
  `--split-by-reloc`, options for architectures bald does not target).
- `ld.lld --help` and `ld.bfd --help` (`bald --help-all`) name the options
  that LLD's help lists and Bald implements, because configure scripts search
  this text before using an option (Limine requires
  `--fix-cortex-a53-843419`). Refused options and no-ops are not listed.
- `bald`, `bald-elf`, `ld` and `ld.lld` report Bald's version and LLD
  compatibility for build-tool probes. `ld.bfd` retains the GNU ld probe
  banner. The Mach-O, MSVC and WebAssembly LLD drivers report LLD compatibility
  without the GNU linker marker. `-v` and `-V` continue linking.
- LLD drivers validate only the last occurrence of a valued option LLVM
  reads with `getLastArg` (`--image-base=zz --image-base=0x200000` links), as
  lld does; GNU drivers check every occurrence, as GNU ld does.
- GNU `--sysroot DIR` (separate value) is accepted alongside `--sysroot=DIR`.
- One-dash spellings ld.lld and ld read differently
  (`-export-dynamic-symbol=x`, `-undefined-version`, `-library=b`, ...) are
  refused.
- GNU treats `-shared`, `-pie`, and `-no-pie` as ordered mode selectors.
  The LLVM driver rejects a shared link with PIE enabled and allows
  `-no-pie` with a shared link.
- As in GNU ld, GNU-mode `-r` also does what `-N` and `-Bstatic` do, which
  shows when a later `-no-pie` or `-shared` replaces the partial output (one
  writable, unpaged segment unless `--no-omagic` follows), so
  `-r -no-pie -pie` is an unpaged PIE (see `-pie` with `-n`/`-N` above).
- Glob patterns match bytes in the C locale (GNU ld uses `LC_CTYPE`).
- The automatic ELF driver accepts GNU, gold, mold and LLVM options,
  including gold's `--demangle[=STYLE]` (`none`, `auto`, `gnu-v3`, `java`,
  `gnat`, `dlang`, `rust`). `--plugin-opt` values without
  LTO inputs are accepted unapplied, as in mold. GNU numeric options use
  pre-C23 `strtoul` (GNU `0b` is not promised); LLVM integer options accept
  `0b` and `0o` but not leading spaces or `+`.
- Under the names `ld.mold`, `mold` and a prefixed `*-ld.gold`, Mach-O options
  (`-arch`, `-preload`, `--icf=safe_thunks`) are refused, as mold and gold
  refuse them, so those names do not link Mach-O. The automatic `bald` driver
  takes them, and prints their warnings, unless `-m` names an ELF emulation,
  as compiler drivers' links do. It then refuses the options only Mach-O or PE
  linkers have: Meson's `has_link_argument('-Wl,-dead_strip')` and CMake's
  `check_linker_flag` ask by linking, and a yes kept projects from
  `--gc-sections`.
- mold spellings `-nopie`/`--nopie`, `--no-build-id`, `--dc`, `--dp` work.
  `--warn-once`, `--warn-constructors`, `-nodefaultlibs`, `-z nocombreloc`,
  `--warn-ifunc-textrel`, `--no-mmap-output-file`,
  `--accept-unknown-input-arch`, `--disable-multiple-abs-defs`,
  `--warn-multiple-gp`, `--warn-alternate-em` are no-ops;
  `--warn-section-align` and `--traditional-format` warn that they are
  ignored. `-Ur` binds `__start_`/`__stop_` to the object's own sections.
- mold's `-run`/`--run` is refused; select bald through the compiler (see
  the [README](../README.md#using-bald-from-a-compiler)).

### Incremental layout

- Accepted difference (user decision 2026-12-19): the default incremental
  ELF layout differs from GNU ld's and LLD's on purpose. It keeps spare PT_NULL
  program headers, leaves 64 KiB of room between sections, and writes
  `.eh_frame_hdr`/PT_GNU_EH_FRAME even without `--eh-frame-hdr` (compiler
  drivers pass it anyway). Nothing loader-visible changes for the worse. Files
  are a little larger, and about 5 MB longer, mostly holes, once a patch has
  added its loaded area; `strip` keeps that area.
  `--no-incremental` gives the plain layout, which
  upstream test suites compare (`BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL=0`).
- Accepted limit: a patch puts the code and data that outgrew their places in
  a loaded area at the end of the file, after the debug sections, with
  `.bald.text`, `.bald.rodata` and `.bald.data` headers after those of the
  other loaded sections: `strip` numbers the sections it keeps again, but not
  in `.dynsym`, so no loaded section may come after one it removes.
  `dwz` 0.15 refuses such a file ("Allocatable section in x after
  non-allocatable ones"), since it moves only what follows the last loaded
  section. Packages are linked once or with `--no-incremental`, which
  `dwz` accepts.

The layout used for patch relinks and the cache used for replaying unchanged
output are separate controls. Use `--cache=0` when you need a link to run
without reusing saved state. With caching enabled, an unchanged ELF, Mach-O,
or Wasm link can reuse the previous output even with `--no-incremental`.

An output keeps its cache in the user's cache directory, unless
`--cache=PATH` or `BALD_CACHE` names another file:
`$XDG_CACHE_HOME/bald/links/` (else `~/.cache/bald/links/`, or
`%LOCALAPPDATA%\bald\links\` on Windows), one directory per output, named
by a hash of the output's absolute path and the start of its name. With no
such directory the link keeps no cache. A build directory then holds only
the files a link was asked for: elfutils' tests remove the directory they
linked in with `rmdir`, and configure scripts clean up with `rm -f
conftest*` (found by the Gentoo corpus's test-suite runs, 2026-12-16). Other
linkers keep no state or keep it where the user names it, except MSVC's
`.ilk` beside the output in debug builds. A link that makes a new entry
looks over the others at most once an hour: entries whose output has been
gone for a day go, then the least recently used beyond 10 GiB, but none
used within the hour. A [copy of a deleted output](deleted-outputs.md) goes
once the output has been gone and the entry unused for an hour. A C or C++ program's cache is tens of megabytes.

An output in a directory marked with `CACHEDIR.TAG` within seven levels
(Cargo's `target/`) keeps its cache beside it instead, in
`.out.bald-cache.d/`: the build tool owns that directory and removes it
whole, and rustc deletes its output before every link, so Bald restores it
from a copy kept beside the cache by a rename or clone, which needs the same
file system (a 1.25 GB cache with that copy for one Rust binary). Cargo tags only a target
directory that it made, so one that was there before, such as `mkdir D:\target`, is known by the
`.cargo-lock` beside `deps/`, `build/` and `examples/`. The
leading dot keeps the directory out of a build's `out.*`: Chromium's
`reorder-imports.py` copies every `chrome.exe.*` beside it and could not
copy a directory. For Cargo outputs in `build/<package>/<unit-hash>/out/`,
the cache directory lives one level above `out/` so it survives Cargo
recreating that directory. A link whose cache moved removes the one an
earlier Bald kept beside its output and links in full once.

A relink takes an input whose recorded size and times still match as
unchanged, without reading it. On Linux the times include the ctime, which
every write moves; on APFS, the file's write generation. On Windows they
are the last-write and creation times, and NTFS moves neither for a write
through a memory mapping (checked 2026-12-13: not after a flush, unmap,
close or a minute). An input rewritten in place that way, at the same size,
relinks to the old output. Deleting the output does not help, as the cache
restores it: rustc deletes its output before every link, so a missing output
cannot mean "rebuild". Delete the output's cache directory, or link once with
`--cache=0` or `BALD_CACHE=0`. Build tools that go by last-write time,
Cargo's among them, miss such an edit as well.

On Linux, a forked ELF link driven by rustc can protect the output with a
read lease before releasing Cargo. Cargo can hard-link the executable while
Bald copies it in the background. If a writer requests access, Bald releases
the lease and discards the unverified copy. Where a lease is unavailable,
Bald can take a filesystem snapshot before release. Alternatively, a
20-byte content-hash build ID lets Bald verify a background copy. With a
Clang driver, `-C link-arg=-Wl,--build-id=sha1` requests that ID.
See [measuring Cargo relinks](cargo-relink-benchmark.md) for a comparison
on a particular filesystem or project.

An ELF link that does not ask for the incremental layout (no `--incremental`,
`BALD_INCREMENTAL=1` or named cache), whether the layout is on by default,
off by default (a release build, or objects without debug information), or
turned off by `--no-incremental` or `BALD_INCREMENTAL=0`,
prepares no cache on its output's first link: a build
from scratch links most outputs once, and preparing a cache costs CPU. Nor
does that first link leave room for patches, as nothing will patch its
output, so it writes what `--no-incremental` writes. A link that has no
place for a cache (no home directory, as in Bazel's and Nix's sandboxes)
leaves none either. [What ordinary builds get](default-incremental-builds.md)
from these defaults was measured for the usual build systems. The
output's next link prepares the cache (and leaves the room), so the first
relink after a clean build links in full and later ones patch. Nor does such a link prepare one when the
output's last link left it moved or changed (a build that strips it in place), as nothing could patch it;
rustc's links, whose output is restored from a copy kept beside the cache,
still do. So does a build that links to `<name>.tmp` and renames it to
`<name>` (`-o $@.tmp && mv $@.tmp $@`): when `<name>` is still exactly the
file the last link wrote (same size, modification time, inode and device),
the next link puts it back at `<name>.tmp` and patches it there. An output
of up to 4 MiB is copied back, leaving `<name>` as it was until the build
renames over it. A larger one is moved back (copying firedancer-dev's 63 MB
cost 150 ms against a 58 ms link in full), so `<name>` is missing while the
link runs; a link that fails moves it back to `<name>` unless the patch had
begun to write it, and then make relinks the missing target. A `<name>` with
another hard link is never moved, and is linked in full. An output that its build deletes before each link, as libtool and Automake
do, is patched, if it is at least 1 MiB, from a copy in the cache's directory once a link has found it
deleted: see [deleted outputs](deleted-outputs.md). A copy of a rustc-driven output is kept beside its cache only once a
link has found that output deleted (rustc deletes a binary Cargo also names
under `target/<profile>/` before each link); that link links in full. Test
binaries, which rustc leaves in place, keep no copy. Pass `--incremental` to
prepare a cache at every link. Links share
the digests of the inputs they read through `$XDG_CACHE_HOME/bald/digests` (or
`~/.cache/bald/digests`), which may be deleted at any time.

MinGW links that keep DWARF in the image (those without `-S` or `--pdb`)
skip the first link in the same way when they give neither `--incremental` nor
`--no-incremental`, and so do those with `/OPT:REF,NOICF`, as rustc's debug
builds write it. Other PE links and Mach-O links do not: a first Mach-O
link with the layout on by default prepares its cache and leaves room for
patches, so its first relink can already patch (`speculative_cold` in
bald-relink-strategy decides).

A WebAssembly link follows the ELF rule when the layout is only its default (`plain` in bald-wasm-cache-policy):
its output's first link, and any whose last output was moved, deleted or rewritten, leaves no room and prepares no
cache, unless rustc drives it. A renamed `<name>.tmp` counts as moved, as WebAssembly links do not patch one. With the
cache off or nowhere to keep it, no link leaves room. So the modules that Emscripten rewrites and those that
`wasm-component-ld` links to a new temporary name have none, which made them about 60% larger
([sizes](wasm-toolchains.md#debug-builds)).

A relink patches an ELF output only while that is sooner than a full link:
when the changed objects are at most a 48th of the output's size, or 1 MiB
(for `rustc`'s, a 64th, or 5 MiB). Except for `rustc`'s, eight bytes of
uncompressed debug information count as one, as a patch only moves them; the
sum counts for more in an output smaller than 8 MiB (`cost` in
bald-elf-replace-budget), where a full link is quick. A
patch adds the new debug information to the file and leaves the old there, so
the output grows with each. Once a debug section is past three times what the
last full link made it, and 8 MiB, the next edit links in full, and the output
is small again.

Unlike GNU ld and lld, a link leaves room in its output for relinks to
patch, unless given `--no-incremental` or any of `-O1` and above, an LTO
level of 1 and above, `-s`, ICF, `-r`, `-T` or a section address. With none
of these, it does so only if its objects have debug information. A MinGW link that keeps DWARF leaves less
room by default than with `--incremental`, and none without a cache, as `strip`
cannot take it out ([sizes](pe-relink-histories.md#mingw-debug-builds)).

A GCC driver tells of its own `-O1` and above, `-Os` or `-Ofast` in
`COLLECT_GCC_OPTIONS`. Until 2026-12-24 that alone turned the room off, as
first links left room then, which made packages larger. Now the same rule
holds for such a link, except that it also leaves none

- for Mach-O, for MinGW with `-S` or `--pdb`, and for ELF on hosts other than Unix, where
  first links leave room,
- with the cache turned off, as nothing would use the room,
- with LTO, whose level only `lto-wrapper` gets: `-flto`, or objects with GCC's
  LTO code among the first eight or first in the first eight archives, which GCC compiles without that option too, or
- if no object could be read to look for debug information.

No default link leaves room, whatever the driver, if each of the first eight objects defines a global symbol as COMMON
or in a section that is not loaded, as those of Clang's ASan and source-based coverage do. No patch can place such an
object again (`sample_patchable` in bald-debug-probe).

The room is in proportion to the program, so that a small one stays small. After a section that no segment loads the
link leaves half its size and as much again, at least 4 and at most 64 KiB (`room` in bald-layout-unloaded). The areas
that the first patch adds at the end of the file take four times what they serve, within bounds, or the share that a
large program gets, whichever is more (bald-elf-replace-first). `.eh_frame` gets most, as each patch adds the records of
every object it places and frees none.

So a program built with `-O2 -g` is linked incrementally. CMake does the same with Microsoft's linker: it passes
`/INCREMENTAL` for Debug and RelWithDebInfo, and `/INCREMENTAL:NO` for Release and MinSizeRel. For anything that is
shipped, pass `--no-incremental` (a [clean build](default-incremental-builds.md#clean-builds) is not always enough), or set
`BALD_INCREMENTAL=0` where the command line is out of reach
(`BALD_INCREMENTAL=1` is `--incremental`). An incremental LTO
link keeps a ThinLTO or GCC LTO cache beside its output (no ThinLTO cache
with `--save-temps`, split DWARF, remarks or an LLVM option that reports on
each module, such as `-time-passes`: a cached module skips the backend, which
writes those. With a cache directory the command line names, modules found
there leave them out, as in LLD). The room is
written out as zeros, which keeps a large link alone fastest; a large new
output linked while the machine is busy (dirty pages waiting to be written,
or more runnable tasks than CPUs, as when Cargo links many test binaries at
once) leaves it as holes instead, which take no disk space. The output's
bytes are the same either way.

A Mach-O static executable (`-static`) is patched as a dynamic one is,
keeping what a static link writes: no fixups, no dynamic symbol table, no
export trie, and pointers that hold their targets' addresses. So is an
image linked with `-no_data_in_code_info`. A patch needs the image's
UUID, so `-no_uuid` outputs still relink in full. The byte-for-byte relink
tests rely on that (`bald_test_support_incremental::macho_static`): a patch
places a grown atom in its section's reserve, where a fresh link moves its
neighbours, and toolchains do not pass `-no_uuid`. `-why_live` without
`-dead_strip` only warns that it is ignored, and leaves relinks
incremental; with `-dead_strip` its report needs a full link.
`-export_dynamic` (clang's `-rdynamic` on Darwin) makes an executable's
globals dead-strip and LTO roots, which a dylib's and a bundle's already
are, so it is dropped for those. An executable linked with it exports
Rust's mangled names too, as a patch of it does. An edit of an object that
`-r` wrote and that forwards debug maps relinks in full once its symbols
change: the old debug-map groups name the objects it was made from, not it.

rustc writes a `cdylib`'s export list to its per-link `rustcXXXXXX`
directory: `--version-script=` for ELF, `-exported_symbols_list` for
Mach-O, `/DEF:` for PE. The relink identity takes such a list by its stable
name and contents, as it does a Natvis file, so an edit that keeps the
exports relinks incrementally and one that changes them links in full; a
PE link then notes no module-definition file as an input either.

A Wasm in-place patch changes only what a changed object's structure
fingerprint leaves out, its code bytes and code relocations, so every body
keeps its ordinal and all data its address. It re-stamps the re-place
state of the image it patched, and the next edit that only a re-place
takes no longer links in full first.

An ELF patch puts new code and data behind the image, outside the ranges
that end at `etext`, `_edata`, `__bss_start` and `_end`. If anything can read
one of these names, such an edit links in full: an object that refers to it, or
any library or plugin where the image exports it. GNU mode's `-rdynamic`
exports the last three, so an edit there that needs new room for writable data
links in full, and other edits are patched. A program whose object or
library reads `etext` links in full for each function that needs new room.
The names are not moved, because the old and new ranges are not contiguous.
Neither glibc's `sbrk` nor the kernel uses `_end`: the heap starts behind the
last segment.

An ELF patch moves a function that outgrew its place and leaves a jump
there. A jump serves only references to the entry, so a full link that
finds one to `function+offset`, or a load from a function, records it, and
such an image's patches lay out again what refers to a function they move.
The first such reference an edit adds links in full.

A program may read a function's bytes through a pointer (to copy or hash its
code; at `-fPIE` every such read is one), and no relocation tells that
pointer from a callback or a vtable's entry. So a function that left a jump
has two addresses: calls keep the jump's, and everything else that names it
holds its body's: words of data, code that forms the address or loads it
from a GOT slot, the slot itself (also where a call reads it) and the
dynamic symbol. Each patch that moves the function writes the new address
over all of these (`bald-elf-replace-pointers`), in the objects it leaves
alone too, which are not laid out again. It finds them by the relocations
the cache keeps, and reads the object where those do not suffice. Each
field must hold the address the last link wrote, in a form known there. If
one does not, none of the function's pointers is written over: what names it
is laid out again, or the link runs in full if that is more than a patch
lays out. So pointers to a function are always equal.

What stays the jump's: the personality routine that unwind records name,
`DT_INIT`, `DT_FINI` and the entry point, which are called. A program that finds code by the displacement of a call
instruction still meets a jump: link it with `--no-incremental`.

Data right before a function's entry (GHC's info tables, the type hashes of
`-fsanitize=kcfi` and `-fsanitize=function`) is read through the function's
address and moves with it. PE and Mach-O patches, which leave pointers at
the jump, lay out the users of such a function again. Their symbols have no
sizes, so only bytes that no code could end in are known as data.

Debug information of an object left alone holds a moved function's address
too, by its symbol: Clang gives that of a function of any object that is a
template's argument, in `.debug_info` or, for DWARF 5 and split DWARF,
`.debug_addr`; GCC only that of a function of the same object, which may be a
COMDAT copy of the edited one's. A patch writes the body's address there
(`bald-elf-replace-pointers-debug`), as a full link does. (Ranges, line tables
and `.debug_aranges` tell of the object's own code, by its sections.) The
cache keeps no relocations of these sections, so it searches the image's parts
of the objects that name the function for the old address, and reads only the
objects that have it there. An object's `.debug_info` is skipped if its unit
indexes `.debug_addr`, or if GCC wrote it and the function is not the
object's own. Nothing refuses the patch for a field it cannot tell: these keep
the address of the full link, where the jump is. They are those of sections
the link compressed (`--compress-debug-sections`), and `function+offset` in an
object that nowhere has the address itself.

Unchanged callers still call the jump, and a debugger's `step` goes over a
call to code without lines. So `.symtab` names the jump to `f` as a compiler
names a thunk (`_ZThn0_1f`), which GDB steps through to `f`, and if its
object has debug information the jump gets a compile unit whose lines are 0,
which LLDB steps through. (GDB 15 and LLDB 18 do on x86-64, AArch64 and
RISC-V; both ignore `DW_AT_trampoline`.) GDB finds `f` by its name, so where
the table has a C function as a local and another function of that name, the
moved body is also named `f.moved`, and the jump is a thunk to that.

A Mach-O patch adds an `N_GSYM` debug-map entry `_f.island` for the jump to
`_f`, before the first object's group. LLDB 21 steps through code so named,
as through a linker's branch islands; LLDB 18 has no such rule and steps
over the call. An ordinary symbol does not do: LLDB prefers the exported
`_f` to a local one, and `dladdr` answers with the first global at an
address. Xcode 26's LLDB steps through them on arm64 and x86-64 Macs, and
Xcode 16.4's does not. A breakpoint on the name `f` also gets a place in the
jump, where the program stops once without a line: LLDB takes any code symbol
of the name, and `dladdr` needs that one. A PE patch gives each jump the
`S_TRAMPOLINE` record in the PDB that link.exe gives those of its
incremental links, and a contribution of the linker module. CDB steps through
them on x64 and ARM64 Windows, and Visual Studio 2026 on x64. LLDB does not read the record.

Of the copies objects have of an inline function (a COMDAT group), an ELF
patch keeps the one a full link would, the first input's. The image does not
say whose copy it has, so the patch asks the cache's records and the
patches' own: an edited object's copy that is not the first is dropped, and
nothing that calls the function moves, however many objects do. An edited
object that comes first now takes the name over, unless its copy is the same
as the one there; then the state notes that a later object's stands for it,
and an edit of either compares them again. (With `-g` a debugger then finds
the function where that object's copy was written: the same line of a
header, unless the objects were compiled from different versions of it.)
Where the object whose copy was kept drops it, the next object's takes its
place. A patch still links in full where such a copy brings writable data of
its own, a static variable, to an object the edit does not touch, and where
the copies are weak definitions outside a COMDAT group and an edit adds one.

In an executable at a fixed address, a patched object's pointers to a
shared library's function hold what the image publishes for it, its
canonical linkage entry; C++ unwind records point to the personality
function so. A word of writable data the loader fills in, as in a full
link. Code that is the first to need such an entry links in full.

A changed object also links in full if it has a section no patch writes (one
not loaded, other than debug information: SystemTap's `.note.stapsdt`), or if
its part of a section the program names itself (`.cmds`) changed size: a first
and a last object may bound it. A `.data.NAME`, `.rodata.NAME` or the like is such a part
where its object has no symbol `NAME`: `-fdata-sections` names a section
after its symbol (of 20,000 such sections in the system's and Rust's
libraries, 4 are not). One named as a symbol of its object is taken for
compiler output; name such a table as a C identifier, or link with
`--no-incremental`.

Assembly may split code over sections and run on from one into the next.
The section's last bytes show it on AArch64, x86-64 and RISC-V (32-bit and
big-endian too): not a branch,
a trap, filler (on RISC-V after another end), eight zeros, an `exit` system
call, or a call that ends a function with a size. Other system calls return.
No compiled code, nor any in glibc, musl, libstdc++ or
libgcc, is taken for it; nine of OpenSSL's x86-64 objects, with tables at the
end of `.text`, are, which costs only speed. x86-64 instructions cannot be read
backwards: one in 30 has an operand that looks like an end, and code that runs
on after it is not recognized. A link with such an object gives no section a
slot, as for short-reach references; an edited object with such code links in
full, and so does an edit that would move a function the code before it runs on
into. Where it is not recognized, `--no-incremental` keeps such code together.

Sections placed by `-Ttext`, `-Tdata`, `--section-start` and the like may
share a page, which has one mapping only. Where one LOAD would map over the
other, they become one LOAD with the permissions of both, in GNU and LLD mode
alike, and so do the other LOADs that share a page. The section table is then
in the order of the addresses where another section stood between them, and the
RELRO region is left out if it shares a page with other sections. A LOAD that
becomes writable and executable is warned of: a page of distance avoids it, or
a smaller `-z max-page-size` (AArch64's default is 64 KiB). Sections that
overlap are refused, as are bytes placed over the ELF and program headers.
LLD 23 maps `.text` over the headers with `-Ttext=0x200000`, its default image
base, and static glibc programs then crash. Bald's LLD mode moves the headers a
page down, unless `--image-base` is given.

Slots and the room for patches may not fit a linker script's memory regions,
assertions and addresses, nor those of `-Ttext`, `-Tdata`, `--section-start`
and the like. Where the layout with room fails, the link lays the image out
again as `--no-incremental` does, and only an error of that layout is
reported.

A Wasm re-place declines, and the link runs in full, when an edit could
make a full link bind, extract or run something else. A new strong
reference may load an earlier archive's member. A dropped one may leave a
member unselected, also one still used by a name several inputs define:
alone, that use extracts the first archive's. Thin or unindexed archives,
`--start-lib` files, shared libraries and bitcode are not searched, so
they may define any name nothing defined strongly before. A pulled member
the link had nothing of must bring no constructors, exports or retained
data, nor request, even in dead code, a member the link has not loaded. Nor may an edit move the loading of a member whose place shows
(constructors of equal priority, or data in a section with `__start_` and
`__stop_`), or of one that requests a name several inputs define. Nor may a
member leave with the last use of a feature or producer, which the
module's sections would keep naming. An
import, or a member with constructors or retained data, that only a weak
reference keeps live has no witness: such a link's edits all run in full.
So do those of a link whose witnesses would have more than a million nodes:
thousands of imports at the end of calls thousands deep.

Gold's `--incremental-full` and other `--incremental-*` modes are rejected;
they do not map to Bald's relink cache. Use `--incremental` to enable Bald's
incremental linking.

### LTO

`-flto` inputs are linked through the compiler's linker plugin
(`ld-plugin.h`: GCC's `liblto_plugin`, LLVM's `LLVMgold`). In GNU mode
several `-plugin` entries may be given, each `--plugin-opt` belonging to the
preceding one, and GCC and LLVM IR may coexist.

In LLD mode Bald uses the GCC driver's `liblto_plugin` for GCC IR. This
includes final links where every GCC LTO input is a fat object
(`-ffat-lto-objects`), even in archives. GCC's `-fno-lto` omits the
plugin and links the machine code instead. A relocatable link with only
fat objects keeps the native code and IR, and one without the driver's
plugin (`ld.lld -r`) keeps the IR of slim objects too, as LLD does. In a
final link slim objects have no machine code, so without a usable driver
plugin Bald asks `gcc -print-file-name=liblto_plugin.so`. The driver's
plugin comes first because the `gcc` on PATH may differ from the compiler
that wrote the IR.

Bald uses the driver's `COLLECT_LTO_WRAPPER`, which honours `-B`, or the
wrapper beside the plugin. It ignores collect2's `lto-wrapper`,
`-fresolution=` and `-pass-through=` plugin options in LLD mode.
ld.lld's own LTO options (`--lto-O`, `-plugin-opt=mcpu=`, `-mllvm`, ...)
configure LLVM only: GCC IR is compiled without them.

GCC can compile an OpenMP or OpenACC region for a device while emitting
native host code, even without `-flto`. Its plugin records each selected
object with a `.gnu.offload_lto_.opts` section. It can decline ownership
of the host symbols and still need `all_symbols_read` to run `mkoffload`
and supply the registration objects. Bald uses the native definitions
to select archive members and keeps them alongside the generated code.
The host compiler cache check cannot account for all the accelerator
tools, so these links rerun the plugin.

GCC 13 on Ubuntu 24.04 puts absolute pointers in the read-only
`crtoffloadtable.o`. For PIE this triggers Bald's usual text relocation
diagnostic. The non-PIE and explicit `-z notext` PIE checks produced
the same embedded AMDGCN and NVPTX images as GNU ld for direct objects,
archives and combined host and device LTO. These checks exercised host
fallback on a CPU.

LLVM reads bitcode only from its own release or older, so bald checks the
found plugin's LLVM against the newest bitcode in the link and, if it is
older, takes LLVMgold.so from the nearest installed LLVM at least as new
(`clang`/`clang-<major>` on `PATH`, `/usr/lib/llvm-<major>`,
`/usr/lib64/llvm<major>`, Gentoo's `/usr/lib/llvm/<major>`, Homebrew
`llvm`/`llvm@<major>`). With none, the link
fails naming the release to install (Debian/Ubuntu:
`llvm-<major>-linker-tools`).

Set `BALD_LLVM_PLUGIN` to the absolute UTF-8 path of `LLVMgold.so` to replace
that search. A missing or unloadable plugin stops the link. If its ELF
dependencies name a libLLVM release, Bald checks that release against the
link's minimum. Otherwise it lets the plugin read the bitcode.
In GNU mode an explicit `-plugin` takes precedence. Use `--verbose` to see
which plugin Bald selected.

Bald supports compiler LTO plugins only, not arbitrary `ld-plugin.h`
plugins. In GNU mode it loads the named plugins only when the link has LTO
IR inputs. A loaded plugin's `onload`, `claim_file`, `all_symbols_read` and
cleanup hooks run, but `claim_file` sees only IR inputs, not ELF objects or
other files. Files a plugin adds with `add_input_file` must be ELF objects:
a linker script or archive fails the link (GNU ld PR 33764), and so does an
IR input that no plugin claims. Plugins are never ignored silently:

- In a GNU-mode link without IR, Bald warns about each named plugin that is
  not GCC's `liblto_plugin` or LLVM's `LLVMgold`, saying its hooks do not
  run. The check uses only the file name, or the name a symlink resolves to.
- In LLD mode, only GCC IR uses the driver's `-plugin`. Bald selects
  LLVMgold itself for LLVM bitcode and warns the same way about a plugin
  that is not a compiler's.
- A PE/COFF (MinGW) link loads no `-plugin` either, in a GNU-style PE
  emulation (`-m i386pep`, `i386pe`, ...) as in ld.lld's MinGW driver: Bald
  runs its own LTO for LLVM bitcode and refuses GCC's slim LTO objects
  ([below](#llvm-lto-mach-o-and-pe)). It warns the same way about a plugin
  that is not a compiler's. As no plugin runs, none can add input files.
- Compiler drivers pass their own plugin on every link, so GCC's and LLVM's
  plugins stay silent and cost nothing when there is no IR.

- The plugin's objects take the place of the first claimed IR file, as in GNU
  ld (lld appends them), so `.init_array` follows GNU ld's order. References
  code generation adds (`memset`) extract an archive member that comes before
  a shared library defining the name. IR definitions such a member refers to
  stay global (GNU ld 2.44 fails with undefined references).
- GNU mode keeps a shared library needed by strong IR references even if
  optimization removes them; LLD mode decides from the generated objects.
- LLD mode links GCC IR (ld.lld cannot). GCC's plugin has no
  get_wrap_symbols hook, so when one GCC IR object defines a `--wrap` name
  another GCC IR object calls, LTO may bind or inline those calls and they
  bypass `__wrap_foo`, while address-taken uses and native callers are
  wrapped. Bald warns in that case. (GNU ld wraps none of the IR's uses.)
- In GNU mode a wrapped IR reference gives its visibility to `__wrap_foo`,
  and a `__real_foo` reference to `foo`, as native references do.
- In GNU mode a member of a discarded IR group that no kept input defines is
  answered `UNDEF`, as in GNU ld, and GCC then keeps that copy.
- With `--wrap=foo`, a bitcode call to a `foo` that is only weakly defined,
  and no `__wrap_foo` outside of archives, is an undefined symbol. LLD 23
  links it, as both do for native objects, and the call jumps to address 0.
- With `--wrap=foo`, an IR `__wrap_foo` that nothing references (no
  reference to `foo`, and in GNU mode none to `__real_foo`, which stands in
  for builtins such as `malloc` GCC's IR does not list) is reported IR-only,
  so LTO may drop it (GNU ld PR 31956, follow-up).
- An IR reference keeps an `--as-needed` library and binds its symbols as a
  native reference does, also when the library defines the name at a default
  version (`foo@@V`); GNU ld 2.44 let a later archive member win (PR 32854).
  A definition the IR shares with such a library is exported, as without
  `--as-needed` (PR 22220).
- An IR archive member is claimed only when it is extracted. GNU ld also
  hands the plugin a member it only inspected for a COMMON upgrade, whose
  constructors and weak definitions then reach the program (PR 32083).
- ld.lld's LTO options become LLVMgold options. LLVMgold uses one level
  for IR and machine code optimization. Bald accepts `--lto-CGO<n>` when
  it matches the final `--lto-O<n>` or `-plugin-opt=O<n>` (default 2).
  An independent code generation level, `--lto-newpm-passes`,
  `--lto-aa-pipeline`, the vtable checks,
  `--thinlto-single-module` and `--load-pass-plugin` have no plugin
  counterpart and are refused. `--lto=full|thin` needs an LLVM 20+ gold
  plugin. `--lto-partitions` is capped at 1024.
- `--lto-emit-llvm` writes what ld.lld writes: the module as code generation
  would see it, optimized, from the last task (LLVMgold's own `emit-llvm`,
  which GNU mode keeps, writes the regular module before optimization). For
  full LTO without a matching LLVM helper Bald runs the LTO once more in a
  worker that saves LLVM's stages and takes the pre-codegen one, so
  `--save-temps` keeps the stages ld.lld keeps and no `precodegen` stage.

- LLVM's ThinLTO cache key omits LLVM's own command line options (`-mllvm`,
  `--lto-basic-block-sections`). A link that passes any keeps its modules in a
  `bald-options-<hash>` subdirectory of `--thinlto-cache-dir`, which the cache
  policy prunes on its own. ld.lld reuses modules compiled under another
  `--lto-basic-block-sections`.

### x32

The x86-64 ILP32 ABI uses `EM_X86_64` with `ELFCLASS32`. Select it with
`-m elf32_x86_64`, `OUTPUT_FORMAT(elf32-x86-64)` or `OUTPUT_ARCH(i386:x64-32)`.
It has four-byte pointers and 12-byte RELA records. Long-mode indirect
branches still read eight-byte GOT and PLT slots. Wide base-relative
fields use `R_X86_64_RELATIVE64` outside the 32-bit RELATIVE and RELR runs.
A symbolic `.quad` with a nonzero addend keeps `R_X86_64_64` because
addition can affect the upper word. GNU ld uses `R_X86_64_32` when the
addend is zero.

A library's function or variable that code or read-only data names gets a PLT entry or a
copy, as on x86-64, and a PIE's pointer to its own IFUNC gets `R_X86_64_IRELATIVE`. A
PIE's code that takes such a function's address gets the PLT entry too, so that all its
pointers are equal. GNU ld 2.42 gives them different addresses.

GNU mode treats two more things as on x86-64: in an executable `_TLS_MODULE_BASE_` is
the end of the TLS block, and at a fixed address the GOT slot of an own IFUNC that code
or data names directly holds its PLT entry.

The Linux x32 vDSO places its data pages below the image. A script symbol
set to `. - 4096` at address zero stays negative for RIP-relative arithmetic
and appears as `0xfffff000` in the ELF32 symbol table. An explicit positive
`0xfffff000` still has to pass the signed displacement check.

GCC's x32 general-dynamic sequence is 15 bytes. Its thread-pointer load
uses `%eax`. A descriptor call through `(%eax)` includes an address-size
prefix and takes three bytes when replaced by a NOP.

### 32-bit x86

- GNU mode with no target (no `-m`, `LDEMULATION`, target-prefixed program
  name or script `OUTPUT_FORMAT`/`OUTPUT_ARCH`) on an x86-64 host refuses an
  i386 input as GNU ld's default elf_x86_64 emulation does ("i386
  architecture of input file `x.o' is incompatible with i386:x86-64
  output"); GCC's configure probes depend on it. `--no-warn-mismatch` and
  `--noinhibit-exec` let it link, as i386 (GNU writes an x86-64 image).
  Foreign-machine inputs (AArch64, RISC-V, ...) still name the target in
  unprefixed GNU mode, where GNU ld rejects them as an unknown format; LLD
  mode always infers the target from the first input.
  A script `OUTPUT_FORMAT(elf32-i386)` without `-m` also links i386 inputs
  (GNU ld 2.42 keeps the elf_x86_64 architecture and refuses them).

- A 16-byte reset vector at `0xfffffff0` fills the last bytes of
  the ELF32 address space. GNU script expressions see the location counter
  reach `0x100000000`. A section that follows by alignment, such as the
  assembler's `.note.gnu.property`, can start at zero in a separate LOAD.
  Bald still checks for overlap, explicit out-of-range addresses and
  sections crossing the boundary.
- TLS: `R_386_TLS_LE`/`LE_32` are refused in a shared library, as by lld, and
  an executable's local-exec reference to a shared library's thread-local is
  refused in both modes (LLD 23 accepts it). `R_386_TLS_LDO_32` against
  another module's thread-local is refused.
- `R_386_SIZE32` works as on x86-64 (lld has no i386 SIZE32).
- `R_386_GOT32`/`GOT32X` without a base register is refused in PIC output
  (LLD 23 links it). GNU ld refuses it on a `mov` but takes `lea foo@GOT` as
  the old GOT offset; Bald refuses both, explaining that the field needs the
  GOT's absolute address and that `foo@GOT(%reg)` is the PIC form (not
  "recompile with -fPIC").
- An `R_386_32` word naming an import is a symbolic dynamic relocation in PIC
  output and in an executable's writable data (an i386 PIC PLT entry needs
  %ebx, so its address is useless elsewhere); only an executable's read-only
  reference gets a canonical PLT entry or copy. GNU mode's `-z nocopyreloc`
  uses symbolic records instead. A direct call (`R_386_PC32`) to the function
  changes nothing: GNU ld 2.42 and 2.44 then store the PLT entry's address in
  writable data without publishing it, so the pointer differs from the
  library's own. Only if code takes the address by `R_386_PC32` does GNU mode
  store the PLT entry too, to keep the two equal.
- A PIC image's pointer to its own IFUNC is `R_386_IRELATIVE` in GNU mode (with an
  addend, the stub's address), and `R_386_GOTOFF` or PC-relative references to it are
  refused. As ld.lld, Bald makes the `.iplt` stub the address, which `@GOTOFF` code from
  Clang needs. lld's stub finds its slot through %ebx, so calls from another module
  crash (LLD 23). Bald's finds it by its own address, and keeps all registers.
- Non-PIC code's `R_386_PC32` to a shared library's function in a PIE is a
  dynamic `R_386_PC32` text relocation (needs `-z notext`); `PC16`/`PC8`/
  `GOTOFF` there are refused ("recompile with -fPIE").
- PIC output has no dynamic relocation for an `R_386_16`/`R_386_8` field.
  LLD mode refuses one against anything that moves (lld's own output there
  is broken: a symbol-less dynamic `R_386_16` and the bare addend). GNU mode
  writes the link-time address of a symbol the output defines and binds
  locally, as GNU ld does silently, and warns once per input: the output is
  right only when it runs at its link address, as syslinux's boot core does
  (it is a PIE only for its dynamic symbols). An interposable or
  shared-library symbol stays refused in both modes.
  `R_386_32` in read-only sections of PIC output needs `-z notext`.
- General-dynamic access to an imported thread-local, relaxed to initial-exec,
  uses an `R_386_TLS_TPOFF` slot in LLD mode, as LLD does (Android's loader
  refuses `R_386_TLS_TPOFF32`), and an `R_386_TLS_TPOFF32` one in GNU mode.
- Both modes put `DT_JMPREL` after `DT_PLTREL`, following GNU ld. The i386
  and x86-64 module loaders in Syslinux 6.04 fall through from `DT_PLTREL`
  to `DT_JMPREL` and store both values as the PLT relocation address. In
  the opposite order, ISOLINUX hangs on the first call through the PLT
  in `ldlinux.c32`. This applies independently of the boot core's fixed
  load address.

## Mach-O

- `-segprot` applies to any segment except `__LINKEDIT`.
- Absolute exports carry the raw `N_ABS` value in the export trie, as Apple's
  ld does (LLD subtracts the image base, changing what dyld resolves).
- `-r` objects follow ld64 -r (sorted `LC_DYSYMTAB`, weak_def_can_be_hidden
  preserved, losing weak copies dropped, `-x` renames locals).
- `-ld_classic` and `-ld_new` are ignored.
- `-all_load` and `-ObjC` pass over an archive whose file name starts with
  `libclang_rt` or `clang_rt`, as in Apple's ld (ld-1230); `-force_load` still
  loads it. clang adds its runtime to every link, and LLD, which loads all of
  it, reports duplicate symbols if an input holds another copy (Zig's in
  Homebrew's `herdr`).
- `-no_weak_imports` and `-no_inits` refuse with ld64's messages.
- Mach-O `-O` takes any spelling, because Apple clang 21 forwards its own
  `-O` argument (`-Os`, `-Oz`, `-Ofast`). As in ld-1267, every level except
  `-O0` deduplicates identical functions, and the last one wins.
  As in Apple's ld, a bare `-O` has no value, except under the name `ld64.lld`
  (or `ld64`), where it reads the next word as LLD does.
  `-image_base`/`-seg1addr` moves a dylib or bundle with classic fixups (a
  warning for PIE or chained fixups; refused for `-no_pie`/`-static`
  executables). `-lazy-l`, `-lazy_library` and `-lazy_framework` link as
  plain dependencies with a warning. `-random_uuid`, `-bitcode_bundle`,
  `-keep_dwarf_unwind`, `-no_keep_dwarf_unwind`, `-warn_compact_unwind`,
  `-no_eh_labels`, `-merge_zero_fill_sections`, `-dirty_data_list`,
  `-order_file_statistics`, `-exported_symbols_order`,
  `-allow_dead_duplicates` and `-sectobjectsymbols` are ignored with a
  warning, as ld64.lld does. `-weak_reference_mismatches` takes only
  `non-weak`.
- `-current_version` and `-compatibility_version` are checked in any link and
  recorded only in a dylib, as in ld-1267. LLD refuses them elsewhere, but
  SQLite's configure tests for them by linking an executable.
- Without `-platform_version` or a `-<platform>_version_min`, the first object
  file on the command line that states a platform gives it, with its minimum
  system and SDK, as in ld-1267. LLD refuses such a link, but Redis's test
  modules call `ld` this way. Bitcode and archive members are not read for it.
  The option is still needed when only an input shows that the link is Mach-O,
  and a malformed dylib version is reported after a missing platform.
- With no `-headerpad`, 32 bytes follow the load commands, and 8 more for each
  dependent dylib, which is the most that ld-1230 was seen to leave. An
  unsigned image gets room for `LC_CODE_SIGNATURE` too. LLD leaves 32. Homebrew
  could not lengthen the install names of unar's libraries, which Xcode links
  without padding options and signs afterwards.
- `-flat_namespace` loads the dependencies of the dylibs it is given, and goes
  without one that is not found, as ld-1230 does. LLD refuses the link, and so
  Open MPI, whose libraries are not installed yet when it links with them.
- Exported and unexported symbol lists cannot be combined.
- A `-alias` name is global even when its target is hidden, as in ld64
  (`AliasAtom` is `scopeGlobal`); only the export lists hide it. ld64.lld
  gives the alias its target's visibility. An alias of a hidden absolute
  symbol is exported as an absolute.
- These follow ld64 where ld64.lld differs:
  - `-dead_strip` keeps the data of an object without
    `MH_SUBSECTIONS_VIA_SYMBOLS`. It still strips that object's literals,
    C strings, non-lazy pointers, `__eh_frame`, `__cfstring` and ObjC lists.
    From an object with the flag it also strips interposing tables, as
    [both of Apple's linkers](macho-link-claim.md#what-stays) do.
  - `__objc_imageinfo` keeps arm64e class_ro signing (0x10) when every
    input has it; a mismatch warns, as `-warn_on_class_ro_signing_mismatches`
    makes ld64 do. The simulator flag (0x20) is kept when every input has
    it. Bits 16-31 keep the oldest Swift language version.
  - A `-flat_namespace` dylib binds its own references to its exported
    commons by flat lookup, as it does its strong definitions'. A common
    that a hidden definition or hidden copy makes local stays unbound.
  - A `-static` executable gets no chained fixups, so its initializers stay
    in `__mod_init_func` rather than becoming `__init_offsets`. So do an
    `--incremental` image's without `-init_offsets`: a patch places pointers,
    and not offsets, so a C++ program with a static initializer would link in
    full after each edit that moves a function.
  - An x86_64h object is refused in a plain x86_64 image; plain x86_64
    objects may go into an x86_64h image. armv7s and armv7 are alike.
    arm64 and arm64e objects do not mix, nor armv7k with other 32-bit ARM
    ones. ld64.lld mixes arm64 and arm64e, and a signed call through an
    unsigned pointer then traps. `-allow_sub_type_mismatches` allows any
    mix, and `-r` makes an arm64e object of one.
  - A function placed anywhere, as `-dead_strip` or `-order_file` may put
    it, keeps its address modulo its section's alignment
    (`alignmentForAddress`), so data that hand-written code keeps aligned
    at an offset from the function's start stays aligned. ld64.lld aligns
    the function's start alone. An incremental patch that moves a body
    leaves a jump at the old address, which need only be as aligned as the
    body's start.
  - A library with allowable clients may be linked by its parent umbrella
    (the install path's leaf, `.../System`) and its siblings
    (`-umbrella System`), and, with no `-client_name`, by the client the
    install path's leaf names (`.../libFoo_debug.A.dylib` gives `Foo`).
    ld64.lld infers the client from the output's basename alone. As in
    ld64.lld, a library naming only an umbrella stays linkable, where ld64
    refuses a direct link from outside that umbrella.
  - Bitcode archive members for another architecture are skipped like
    native ones.
  - A name still only a common after undefined names are resolved loads
    each archive's first member defining it, if that definition is data
    (rdar://5894163), native or bitcode, with or without LTO in the link;
    ld64.lld keeps the common.
  - Under flat lookup, selector stubs import `_objc_msgSend` even when no
    input names it.
  - An armv7 tail jump, or a conditional ARM call, between ARM and Thumb code
    of one image goes through a veneer in `__TEXT,__thumb_thunks`, beside the
    Thumb entries of import stubs. Branches out of range are refused: armv7
    has no range-extending islands.
  - armv7 movw/movt (`ARM_RELOC_HALF`) taking an in-image address is refused
    in slidable images, since no fixup can slide it; link with `-no_pie`.
    ld64 refuses it in dylibs and turns PIE off in executables with a warning.
  - If an object or a `-force_load`ed archive follows an archive, members are placed by their
    position on the command line and in the archive. ld64.lld places them
    in the order it finishes loading them, as Bald does otherwise. Their constructors
    can then run in another order. In both cases the first weak copy read
    stays among those alike, as with ld64 and ld64.lld ([others](macho-link-claim.md#which-definition-a-name-has)). LTO merges bitcode members by their place in the
    archive and keeps the first copy in that order, as ld64 does. ld64.lld keeps the
    first one read there too.
- To place functions used at startup together, pass
  `--bp-startup-sort=function --irpgo-profile=PATH` with an LLVM temporal
  profile. Bald accepts text, raw and indexed profiles. A profile without
  temporal traces produces an error. The linker reads only the last path
  and only if startup ordering is enabled.
- `--bp-compression-sort=function|data|both` groups similar code and regular
  data by content. Add `--bp-compression-sort-startup-functions` to include
  compression in the startup ordering. `--irpgo-profile-sort=PATH` and
  `--compression-sort*` are aliases. The last setting wins, including
  `=none` and the `--no-` forms.
- Repeat `--bp-compression-sort-section=GLOB[=LAYOUT[=MATCH]]` to group
  atoms by segment and section name together, for example `__TEXT__text`.
  The lowest explicit match priority wins, with the last flag breaking
  ties. Groups follow startup code in increasing layout priority (default
  zero), then glob order. Code and data settings apply to unmatched atoms.
- An explicit `-order_file` takes priority. Balanced partitioning replaces
  default call-graph sorting for the remaining atoms. Requesting both
  explicitly is an error. `--print-symbol-order`
  lists the symbols it placed and `--verbose-bp-section-orderer` reports
  section counts. An unchanged link can reuse the image. A fixed-size
  edit can patch it when the profile, symbols and layout stay valid and
  compression ordering does not use the changed bytes. Changes to the
  profile or a compression input require a fresh layout.
- `--tail-merge-strings` shares aligned suffixes of live NUL-terminated
  strings within their output section. Symbols and references into the
  suffix keep their byte offsets. The last tail-merge switch wins.
  `--no-deduplicate-strings` disables sharing. Tail merging requires
  a full link.
- `-objc_category_merging` and `-objc_relative_method_lists` are refused
  only if a later `-no_` form does not undo them.
- The last `-sectalign` for a section wins, as in ld64.lld, but never lowers
  the section below its inputs' own alignment (ld64.lld then misaligns them).
- `-upward_library`, `-upward-l`, `-upward_framework` write
  LC_LOAD_UPWARD_DYLIB in dylibs (ld64.lld ignores them).
- `-sectcreate` into a zero-fill section (`__bss`, `__common`,
  `__thread_bss`) is refused: its bytes would never reach the file.
  ld64.lld grows the section and drops them.
- A pointer that needs a rebase or bind in a data segment `-segprot` maps
  read-only, other than an `SG_READ_ONLY` one dyld unprotects, is refused
  as a text relocation is: dyld could not write it. ld64.lld links it.
- An `ARM64_RELOC_AUTHENTICATED_POINTER` in a plain arm64 image becomes an
  unsigned pointer, as ld64 strips it when the output cannot authenticate
  (ld64 also warns). ld64.lld refuses it.
- Deduplication of identical functions runs only at `-O1` and above or with
  `-deduplicate`, not by default as in ld64.
- Deduplication folds a local or hidden function only when every reference
  to it is a branch, as ld64 does: the program may compare an address that
  anything else takes. Auto-hidden weak definitions
  (`.weak_def_can_be_hidden` in every copy, none private extern) and Swift
  functions other than `@objc` thunks fold even then. Until 2026-12-25 Bald
  ignored the references, so two such functions could compare equal. Where
  ld64 folds more, Bald keeps two copies: exported Swift functions, a
  function whose address only `-dead_strip`ped code takes, an auto-hidden one
  whose address is taken through another local name, and functions whose
  unwinding only `__eh_frame` describes. Bald also folds groups of mutually
  recursive functions, which ld64 leaves apart.
- Not done: `-static -pie` (ld64 slides a static PIE through local
  relocations); bald refuses it rather than writing a fixed image.
- References to a symbol a dylib exports weak are weak-bound in every output
  kind (weak-lookup chained imports, or a bind plus a weak bind), as ld64 does.
- A dylib re-exports each linked library whose `LC_SUB_FRAMEWORK` or tbd
  `parent-umbrella` is the leaf of its own install name, as ld64's
  `markSubDylibsReexported` does. A classic (uncompressed link-edit) input
  dylib, without `MH_NO_REEXPORTED_DYLIBS`, also re-exports the dependencies
  its `LC_SUB_UMBRELLA` and `LC_SUB_LIBRARY` name and, if it has no
  `LC_REEXPORT_DYLIB`, each dependency whose `LC_SUB_FRAMEWORK` is its file
  leaf, as ld64 reads one; a missing such dependency is skipped.
- A public library that others only pass on is searched after the whole command
  line, as Apple's linkers do. ld64.lld searches it together with the library that passes it
  on, so a later archive or library that defines the name loses there.
  [The measurements](macho-link-claim.md#which-library-a-name-comes-from).
- `$ld$...$os<version>$` symbols of text stubs match the target version
  exactly; those of binary dylibs match as ld64 compares them, as the text
  `<major>.<minor>` of a macOS target (`0.0` on other platforms).
- Under `-flat_namespace` a stub's slot is bound at load time rather than
  lazily.
- Out-of-range arm64 branches go through thunks without symbols. Incremental
  links keep each caller's thunks in its own slot so edits can rebuild them.
  If a changed caller lacks room for a required thunk, Bald links in full.
- LTO: see [LLVM LTO (Mach-O and PE)](#llvm-lto-mach-o-and-pe).

## PE/COFF

### Linking

- An input section aligned past `/ALIGN` (COFF allows 8192) raises the alignment
  of every section in the image, as Windows refuses a gap between sections. lld-link
  leaves the section misaligned, and link.exe refuses it.
- The COFF driver defaults to incremental layout with `/DEBUG` unless
  explicit `/OPT:REF` or `/OPT:ICF` disables the default. `/INCREMENTAL[:NO]`
  and Bald's `--incremental` and `--no-incremental` set the same layout
  control. The last explicit setting wins. Explicit `/OPT:REF` disables
  incremental layout and warns if the command also requests it.
- **`/OPT:REF` beside `/OPT:NOICF`** (deliberate difference). With `/DEBUG`,
  a command that gives both REF and an explicit NOICF, as rustc does for
  every debug build, keeps the incremental layout and still removes
  unreferenced sections. link.exe turns `/INCREMENTAL` off. Bald's reason for
  that rule is that a patch must know what the link removed, and it does now
  (see [Rust debug builds](native-relinks.md#rust-debug-builds)). REF alone
  turns folding on too, and is what C and C++ release builds write, so it
  still asks for the plain layout, as do ICF, `/PROFILE`, `/ORDER`,
  `/INCREMENTAL:NO` and LTO. rustc's release builds write `/OPT:REF,ICF`.
  The rule reads only the options: a C++ build that writes `/OPT:REF,NOICF`
  itself gets the same, and `/INCREMENTAL:NO` turns it off. The first link of
  an output is laid out as without the layout, and room for patches comes
  with the second. Unlike a full link, a patched image may keep code that
  only earlier versions of the program used, until the next full link. Run as
  `lld-link`, an explicit `/INCREMENTAL` is ignored, with lld's warning,
  beside `/PROFILE`, `/ORDER`, or an explicit REF or ICF. Unlike lld, and as
  link.exe does, the REF that is the default without `/DEBUG` does not turn
  it off.
- Incremental layout gives a contribution of 16 MiB or more a quarter more
  room in place, not the slot ladder, and no share of the tail reserve. An
  edit that outgrows that room links in full. Before this rule, the slot plus
  the reserve made a 100 MiB array 400 MiB of image. A 1 GiB array also
  failed `/DEBUG` links as too large for a PE.

- **Imports.** Without `/OPT:REF` lld-link also makes jump thunks for
  `dllimport`-only imports; bald deliberately does not (nothing can reach
  them), so `.text` addresses differ from lld-link's. An incremental patch
  that leaves a function import's jump thunk unreferenced (calls now go
  through `__imp_`, or the import retires) keeps the thunk and its base
  relocation: dead bytes in linker-made space that no placement reuses
  (new thunks and cells take fresh reserve), where a full link has none.
- GNU import libraries (mingw's `libkernel32.a`, `dlltool` output) in an
  lld-link-style link: their `.idata$N` members merge into `.rdata`, and
  incremental links record patch state for them. A patch that would re-place
  those members (for instance when an ordered `$` table changes beside them)
  links in full instead: the re-placer does not know the header, members,
  tail order a full link gives each DLL's members, and moving them broke the
  import directory.
- Incremental patches may move a definition between objects they both
  change. A name something outside the patch uses keeps its address (a jump
  stays there for code). A name only the patch's objects use takes a new
  address in its new object (`bald_pe_incr_adopt`). A unique (`one_only`)
  COMDAT may hold the moved definition. Names no archive member offers skip
  the archive selection proof. Still linked in full: moving a shared COMDAT
  whose kept copy stands for another object's.
- lld-link incremental patches of an x64 or ARM64 DLL may change objects'
  `/EXPORT` directives (`__declspec(dllexport)`, aliases, ordinals, `NONAME`,
  `PRIVATE`, `DATA`, forwarders), so moving an exported name patches too. The
  patch writes the export table a full link would into `.rdata`'s reserve,
  points the export directory at it, and rewrites the import library when
  its bytes change (`bald_pe_incr_export_patch`). From then on each patch
  rewrites that table's address cells. Still linked in full: changing the
  exports of an archive member, of an i386 image, of an EXE, or of a link
  with `/DEF`, `/EXPORT` options, `/OUTPUTDEF`, `/guard:cf`, export-all
  options or an input `.edata`; and any export change that may change archive
  selection (a recorded selection order).
- **MinGW (GNU-style) links:**
  - `--gc-sections` works with the incremental layout: a patch works out what
    the changed objects still need and brings in what they need anew
    ([how](native-relinks.md#rust-debug-builds)). Code that an edit leaves
    unused in an unchanged object stays until the next full link.
  - A replacement `-T` script controls whether an import-free image contains
    an `.idata` section. The default script and `INSERT` scripts retain GNU
    ld's null import descriptor.
  - A DLL exports every global symbol when the code exports none
    (`--exclude-all-symbols` turns it off); the built-in exclusions are lld's
    MinGW lists, which differ from GNU ld's in a few names.
    `--no-default-excludes` drops them. A `--version-script` local keeps a
    symbol out of the automatic exports.
  - A `.def` file's `VERSION` is ignored.
  - `-r`/`-i`/`-Ur` are refused.
- Relocation ranges: AMD64 and ARM64 ADDR32 and ADDR32NB fields, and AMD64
  REL32 displacements, are range-checked in every PE driver (LLD silently
  drops high bits). A REL32 call to an unresolved weak function at zero is
  allowed (GCC's `if (f) f();`). i386 REL32 wraps modulo 2^32.
- PE emulations `thumb2pe` and `arm64xpe` are refused.
- MinGW can select ARM64EC with `-m arm64ecpe` or the
  `arm64ec-w64-mingw32-ld` program name. Clang emits a separate
  `.wowthk$aa` COMDAT for each thunk and shares one pair of
  `.pdata$aa` and `.xdata$aa` sections across the thunks in an object.
  Selection keeps the pair if any thunk wins. With section GC, each
  live thunk keeps the corresponding unwind table. The usual link-wide
  COMDAT key would collapse these pairs across unrelated objects. This
  dropped 33 live unwind records in the llvm-mingw64 C ABI check.
- ARM64EC (`/machine:arm64ec`, lld-link 23's behaviour, stage 1 of the
  approved ARM64EC/ARM64X work): plain EC images link. The header names x64;
  x64, ARM64EC, ARM64 and ARM64X (resource) objects mix, each relocating as
  its own machine (an ARM64EC section marked `IMAGE_SCN_GPREL` as x64); code
  sections hold data, ARM64, ARM64EC and x64 code in that order, each code
  range on its own page, padding zero; `.pdata` holds the ARM64 records (the
  extra RFE table) ahead of the x64 ones (the exception directory); the code
  map goes at the end of `.rdata` and the redirection metadata in `.a64xrm`.
  ARM64EC objects cannot by themselves select the machine. Use one of
  the MinGW forms above or `/machine:arm64ec`. Refused until later stages:
  `/machine:arm64x`, imports through an import library's `.idata$N`
  sections (rather than short imports), LTO and incremental patches. Unlike lld-link, the
  code map, linker tables and directory merges that land in a code section
  (`/merge:.rdata=CODE`) follow its code rather than lead it. ARM64 objects
  share the EC objects' symbol namespace (lld-link keeps a native one), so
  an ARM64 object's reference resolves against the EC names, and a library's
  native index is not read when it has an EC one.
- ARM64EC names (stage 2): function `f`'s ARM64EC spelling is `#f`, or
  `$$h` after a C++ name's qualified name (`bald-pe-arm64ec-names`). A
  library's `/<ECSYMBOLS>/` index replaces its native one
  (`bald-pe-arm64ec-archive` rewrites the library's linker members). An
  ARM64EC object's anti-dependency alias fetches library members as an
  undefined name does, except the `f` → `#f` alias an object defining `#f`
  carries; a real definition replaces it. A library does not offer `f` when
  a library read earlier offers `#f`, or the other way round
  (`checkLazyECPair`). An x64 object's undefined `f` reaches `#f`, which a
  library may provide (Bald lets any plain reference fetch `#f`; lld-link
  only an x64 one, so hand-written ARM64EC code that names `f` without the
  alias compilers emit may load one more member). The entry point (default, `/ENTRY` or `.drectve`) may be `#f`.
  `/ALTERNATENAME` replaces an anti-dependency of `f` to an undefined name,
  or of an ARM64EC name, when its target is defined or an ordinary alias.
- An anti-dependency chain reaches a strong definition /OPT:REF collected
  (lld-link resolves before it collects), on every machine.
- ARM64EC thunks (stage 3): each `.hybmp$x` entry thunk of a live function
  stays live, and its offset (plus one) is in the four bytes placement adds
  ahead of the function, which must start a COMDAT section, live or not
  (`bald-pe-arm64ec-thunks`). Each pair indexes symbols in one input
  object. Local functions and thunks use their own section and offset
  through collection, folding and placement. External symbols resolve
  by name across objects. Identical code folding undoes a fold of
  functions whose entry thunks or offsets differ (lld-link compares them while it
  folds, so it can still fold such functions with each other where Bald
  leaves them apart). An entry point in ARM64EC code, and each referenced
  `EXP+f` whose `f$hp_target` is defined (a hybrid patchable function, kept
  live), get an x64 export thunk in `.hexpthk`, after `.text`: an x64 code
  range, a code range to entry point and a redirection; the header's entry
  is the thunk. A live x64 `EXP+f` an object defines is a thunk of
  `f$hp_target` (kept live) or else of ARM64EC `f`: it gets the code range
  and redirection. Diagnostics keep Bald's wording.
- ARM64EC imports (stage 4, `bald-pe-arm64ec-imports` and
  `bald-pe-arm64ec`'s `imports`): an import member of any machine (an
  ARM64EC one named by its ARM64EC spelling) imports its plain name. A
  function import `f` defines `f` (an x64 thunk through the regular IAT),
  `#f` (an ARM64EC thunk through the auxiliary IAT), `__impchk_f` (a check
  thunk calling the regular entry through `__icall_helper_arm64ec`, which a
  function import roots, with the exit thunk `.hybmp$x` names for `f` or
  `__imp_f`, kept live while the import is used), `__imp_f` (the auxiliary
  entry; the regular one for x64 objects), `__imp_aux_f` (the regular one)
  and `__auximpcopy_f`; a data import's `__imp_` and `__imp_aux_` are the
  other way round. An import replaces a weak or anti-dependency alias of a
  name it defines. The IAT starts `.rdata` (its directory a page), the
  auxiliary IAT ends it on a page of its own, and its copy follows `.idata`;
  the ARM64EC thunks follow the ARM64EC code `.text` holds itself, ahead of
  what merged into it, the x64 thunks the x64 code. A check thunk out of
  its helper's reach ends in a range extension. `__imp_aux_f` and an
  ARM64EC spelling find a local import's target too. ARM64 range-extension
  thunks reach ARM64EC code as they do ARM64 code (Bald pads an island to
  its section's alignment, as for ARM64), and a range whose start an island
  moves starts the next page. An ARM64EC image's import library is
  llvm-lib's: functions named for their ARM64EC spelling, importing the
  plain name, indexed in `/<ECSYMBOLS>/` alone.
- ARM64EC exports (stage 5): a function export (`/EXPORT`, `.def`,
  `.drectve`, MinGW's automatic exports) lists the function by its plain
  name (`#f` as `f`, unless EXPORTAS names it), and an export of `f` the
  link defines only as `#f` exports that, a plain reference to an exported
  `#f` reaching it too. An exported ARM64EC function's export table entry
  is its export thunk, `EXP+` the export name's ARM64EC spelling: an object's
  own (rooted) or one in `.hexpthk`, in the order the link meets their names
  (the objects' references, the entry point, then the exports, directives
  first), shared by exports of one name; each has its code range and
  redirection. A directly linked DLL offers an ARM64EC link its functions'
  `#f` and `__imp_aux_f`; its imports take GNU ld's hints, as elsewhere.
  `.rdata` holds an ARM64EC image's local imports, then its code map, then
  its pseudo-relocations, as lld-link's does (lld-link writes its MinGW
  constructor lists twice there; Bald once).
- ARM64EC delay-loaded imports (stage 6): a delay-loaded DLL's imports get
  x64 load thunks and an x64 tail merge (with its x64 unwind records, among
  `.pdata`'s x64 ones), after the x64 import thunks, and the same ARM64EC
  and check thunks as other imports, through the delay-load IAT
  (`__imp_aux_f`) and auxiliary entries (`__imp_f`) of their own, which
  follow the auxiliary IAT on a page of their own; their copy and the tail
  merge's unwind information go in `.rdata`, as lld-link puts them. The CHPE
  metadata names the delay-load auxiliary table and its copy, and
  `__delayLoadHelper2` may be `#__delayLoadHelper2`.
- Timestamps default to zero in every PE driver.
- `--use-nul-prefixed-import-tables` is ignored. The non-default
  `--[no-]leading-underscore` is refused.
- ld.lld's MinGW driver options work in GNU-style links: `--guard-cf`,
  `--[no-]guard-longjmp`, `--delayload=DLL`, `--dependent-load-flag=`,
  `--functionpadmin[=N]`, `--Xlink=OPTION`.
- **Direct linking to a DLL:** ordinal-only exports cannot be imported.
- **Auto-import.** `--enable-runtime-pseudo-reloc-v1` is refused unless a
  later pseudo-relocation option overrides it, as GNU ld's last one wins.
  ARM64 split instruction relocations cannot be auto-imported (use
  `__declspec(dllimport)` or `.refptr`). GNU modes take image-relative
  fields, as GNU ld does and LLD does not. Section numbers and
  section-relative fields are refused; GNU ld links them to wrong values.
- **Librarian mode.** `lld-link /lib` is refused; use `llvm-lib`.
- **COMDAT** size mismatches are an error in every PE driver (GNU ld only
  warns).
- **Pointers to numbers.** Where a program names `__imp_x` but defines `x` itself,
  the linker makes a pointer. If `x` is an absolute symbol, or a weak name that
  nothing defines, the pointer holds a number, and Bald gives it no base
  relocation. lld-link 23 does, so the number changes wherever the image is not
  loaded at its preferred address.
- `/OPT:LBR`/`NOLBR` and `/OPT:[NO]LLDTAILMERGE` do nothing.
- **Archives** are extracted lazily in every PE driver, as in lld-link: the
  first archive provider wins regardless of position (`rt.o -lf1 o2.o -lf2`
  takes `foo` from `f1`; GNU MinGW ld takes it from `f2`), an intentional
  exception. lld-link links load the members lld-link 23 loads, in its
  order of reading libraries, including where link.exe's library search
  would choose others (LLD #193627, #31950; LLD PR #85290 would adopt
  link.exe's order, not merged). As lld-link does, an import library never
  provides `DllMain` (LLD #82050), with a warning `/IGNORE:importeddllmain`
  silences. A chain of `/ALTERNATENAME`s lld-link leaves undefined (LLD
  #159669) resolves, as in link.exe. An `/ALTERNATENAME` whose source a
  loaded object declares as a weak external with a different default links,
  taking the object's default; lld-link 23 reports it as a duplicate symbol.
  `fuzz-weak-resolution-pe` keeps both cases out of its generated links.
- An object whose file header is all zeros (what a crash or a full disk leaves)
  is refused, as GNU ld refuses it; lld-link links it as an empty object. A
  `.res` file too short for its first resource is refused as well.
- In GNU mode the first default of a weak name wins, as in GNU ld, except
  between LTO's own outputs: there an optional reference in one ThinLTO module
  does not hide the default another module defines, as in full LTO.
- In lld-link and MinGW LLD mode, two ThinLTO modules that both refer weakly
  to a name nothing defines fail with "duplicate symbol", as in LLD 18 and 23.
  The native objects LLVM makes of them fail in both linkers too: each defines
  the name's default. Full LTO links them.
- In full LTO, `dllimport` is lost when another module refers to the name
  without it first, so a data import can be undefined. LLD fails the same way.
- An archive with a symbol index is read as lld-link reads it: a member is
  read only when a link extracts it, and is named `lib.a(member.o)` in
  diagnostics, maps and PDB modules even when other members share its name.
  Until 1.0.1, such members were named `lib.a(member at 0x…)`. A link that
  extracts two members of one name records no incremental state, so it
  always links in full. A malformed member the link never reads is not
  diagnosed, as in lld-link.
- `.drectve` takes lld-link's image settings (`/SUBSYSTEM`, `/STACK`,
  `/ENTRY`, `/RELEASE`); `/HEAP`, `/GUARD` and `/OPT` there are refused.
  GNU-style links ignore these.
- **Section declarations** (an undefined section symbol naming a section)
  resolve as in lld-link 23: to an empty contribution of that name, its name
  cut to eight bytes. A reference to one keeps no other contribution live
  under `/OPT:REF`, as in both link.exe and lld-link (link.exe 14.44 probed
  on the Windows runner, 12-11: it collects same-named COMDATs, with or
  without an external of that name, and fails with LNK1000 when no input
  section has the declared name). Where the section ends up empty,
  lld-link rejects the reference and link.exe leaves it dangling; Bald
  gives it the first section's address, as for any zero-sized contribution
  in an empty output section.
- An input `.reloc` contribution has no address in lld-link links (lld-link
  replaces it with the base relocations), so a reference to it is an error.
  GNU-style links keep `*(.reloc)`, as GNU ld's script does.
- `/MERGE:source=destination` also handles import, export, exception, TLS and
  constructor sections; merges involving `.rsrc` or `.reloc` are rejected.
  A section-relative offset to a thread-local counts from the TLS template
  even inside another section (`/merge:.tls=.data`), and the template keeps
  its alignment. lld-link counts from the merged section, so its code reads
  the wrong thread-local.
- Images match lld-link in instruction graphs and directories but are not
  byte-identical, because section layout differs.
- An object (or `/WHOLEARCHIVE` member) given after an archive defines its
  names before that archive's members load. lld-link 23 queues a member as
  soon as an earlier object references a name the archive offers, so
  `a.lib main.obj b.obj`, where `b.obj` and a member of `a.lib` both define
  a name `main.obj` uses, is a duplicate-symbol error there; Bald, like
  link.exe, links `b.obj`'s definition (found by the 2026-12 `/DEFAULTLIB`
  fuzzing, left as is).
- GNU-style links reject duplicate resource leaves, as lld does; GNU ld 2.44
  prints ".rsrc merge failure: duplicate leaf" and writes both.
- Every PE link writes the largest alignment of thread-local data into
  `_tls_used`, as lld does. GNU ld leaves the field at zero, so Windows may
  give a thread a misaligned copy of data aligned to more than the heap is.
- GNU-style links keep resource names that differ only in case apart, and sort
  names by their UTF-16 units, as lld does and as Windows looks them up. GNU ld
  2.41 joins such names under the first spelling and sorts without case, so
  `FindResource` misses some of them (tested under Wine on 2026-12-29).

### DLLs and exports

- An explicit export of a symbol in a non-code section is `DATA` in the
  import library even without the keyword, on purpose: lld-link and GNU ld
  import it as code, so a client without `dllimport` silently reads a jump
  thunk's bytes. A PE32+ absolute export target that does not fit a 32-bit
  RVA is an error (GNU ld and LLD truncate).
- Under lld-link, import member names and name types follow lld-link 23,
  except that bald does not copy lld-link 23's members that import a name the
  DLL's export table does not list (i386 renames of decorated symbols such as
  `baz=_std@4`, and decorated names for undecorated targets): lld-link's bind
  to nothing and the program fails to load, bald's import the listed name.
- `EXPORTAS` works as in lld-link 23; GNU-style links accept it but GNU ld
  2.42 cannot read the resulting IMPORT_NAME_EXPORTAS members.
- A `.def` file's `foo == bar`: under lld-link it renames only the import
  library's name, as lld-link 23 does; GNU-style links follow GNU ld (the
  table lists `bar`), but sort the name table as the loader requires.
- Deliberate difference: as GNU `ld`, a DLL that exports every definition leaves out an absolute symbol whose value is no address
  of the DLL (`.set x, 0x1234` on x64), with a warning. GNU `ld` exports a useless address, which can lie outside of the DLL. An
  export of such a symbol by name is an error. LLD leaves all absolute symbols out and says nothing, and so does Bald as `ld.lld`.

### Options

- POSIX response-file quoting keeps an escaped LF (GNU ld removes it).
- lld-link also honours `--rsp-quoting=` in the `LINK` and `_LINK_`
  environment variables, so response files named on the command line are
  read with the quoting those variables select (lld-link reads only
  argv).
- GNU PE links also accept `/EXPORT:` and `-EXPORT:` directives (LLVM
  grammar); lowercase `-export` uses GNU's DEF grammar.
- GNU `--defsym` takes only `name=value` (32-bit) and `name=other`, the
  last assignment to a name winning; other expressions are refused. Either
  replaces every definition of `name`, for the defining object's own
  references too (its debug info still describes the original), as a PE
  script's assignment does. `--gc-sections` then collects the replaced
  definition's section, as GNU ld does.
- `/LLDMAP` (and GNU `-Map`) writes lld's map; `/MAP` writes link.exe's
  format (`/MAPINFO:EXPORTS`). Addresses are bald's: it keeps `.idata`,
  `.edata` and `.bss` in sections of their own.
- lld-link-style links take one resource object only.
- `/DELAY:UNLOAD` writes the unload delay-import table, as link.exe does;
  lld-link ignores it (LLD #40927). `/DELAY:NOBIND` is the default: delay
  IATs are never bound.
- `/VERBOSE` reports what lld-link's does, in Bald's words, on standard
  error: each input opened (`attempt to open ... succeeded`), each archive
  member loaded and the name that pulled it in, each object's directives,
  an inferred entry point, each auto-imported name and its DLL, the
  sections ICF keeps and folds, and the COMDATs collection removes. Like
  GNU `--verbose` it links on one thread, so the reports keep input order.
- Accepted and ignored, as by lld-link: `/ERRORREPORT:`, `/TLBID:`, `/TLBOUT:`, `/IDLOUT:`,
  `/IGNOREIDL`, `/ILK:`, `/MAXILKSIZE:`,
  `/ASSEMBLYDEBUG[:...]`, `/THROWINGNEW`, `/EDITANDCONTINUE`, `/FASTFAIL`,
  `/KERNEL`, `/PDBCOMPRESS`, `/EMITPOGOPHASEINFO`, `/NOCOFFGRPINFO`,
  `/NOEXP`, `/NOVCFEATURE`, `/GUARDSYM:`.

### DWARF and the COFF symbol table

GNU-style COFF symbol tables omit the section and file symbols GNU ld lists.

GNU-style PE scripts do not support `MEMORY`/`PHDRS`, separate load addresses
or ICF, and `--just-symbols` is refused. Common symbols may go to several
output sections: each goes where the script puts those of the first file with
its largest copy.

A PE script section with no contents gets no header, as in GNU ld, but its
symbol assignments still take effect and it still moves dot to its address. An
empty section that assigns nothing and has no address is ignored.

### PDB

When `/DEBUG` generates a PDB, `/PDBSTRIPPED:filename` also writes a
public PDB with the same GUID and age. It retains public symbols, section
information, the object list and contributions, and x86 FPO records. Private
symbols, types, line records, embedded sources and custom named streams
are omitted. An unchanged link can reuse both files. A changed link rebuilds
the companion together with the full PDB.

A missing type-server PDB gives LNK4099 and drops that object's debug info.
Application-level debugger parity is not yet validated (see [Windows
validation](../scripts/windows-perf.md)).

### ARM64

On ARM64 an ADRP or ADR to an absolute address out of reach (an undefined
weak at zero) becomes a MOVZ of the address where lld-link truncates.
Bald rejects negative addresses and addresses above 0xffff. The
[MSVC LTCG suite](msvc-ltcg.md#end-to-end-probe) runs ARM64 applications
on Windows 11 on Arm. It does not exercise this specific relocation case.

- An incremental link keeps a range-extension island past the section's growth
  slot, which a patch may fill. Where a short branch would not reach it there
  (TBZ, 32 KiB), the island follows the section's bytes and the link records
  no patch state: the next edit links in full.

## LLVM LTO (Mach-O and PE)

- The MSVC-style PE driver has [experimental MSVC LTCG](msvc-ltcg.md)
  for x64, x86 and ARM64. Bald detects selected `/GL` inputs automatically
  or starts C2 selection immediately with `/LTCG`. `/LTCG:OFF` compiles
  each selected module independently. `/LTCG:INCREMENTAL` reuses compatible compiler outputs and
  `/LTCGOUT` names the native object. The compiler must match the inputs.
  The explicit `--msvc-ltcg=<absolute-path-to-link.exe>` backend also
  supports VS 2017 x64.
- GCC `-flto` MinGW objects need GCC's plugin, which bald drives only for
  ELF; PE links report slim ones as unsupported IR. Fat objects link from
  machine code, or with lld-link's `/fat-lto-objects` from their bitcode.
- Newer bitcode takes libLTO from the nearest installed LLVM at least as new,
  as for ELF (see [LTO](#lto)). A GNU-style bitcode-only PE link needs
  `-m i386pep` (or `i386pe`, `arm64pe`).
- Mach-O refuses `--lto-emit-asm`, `--lto-obj-path`, `--thinlto-cache-dir`,
  `--lto-whole-program-visibility` and the remarks options.
- Mach-O Full LTO and ThinLTO support [context-sensitive and sample
  PGO](LTO.md#profile-guided-mach-o-links) with a matching LLVM helper.
- Mach-O `--lto-emit-llvm` and lld-link's `/lldemit:llvm|asm|obj` write the
  last task's bitcode only.
- Mach-O weak definitions stay exported when any copy is visible, native or
  bitcode, including copies beside `-load_hidden` bitcode members; a copy
  from a `-load_hidden` archive, native or bitcode, keeps no name visible.
  Not done:
  a native `-load_hidden` member that prevails over a visible bitcode copy
  still hides the name (LTO drops the bitcode copy first).
- A Mach-O link that bitcode takes part in strips dead code without
  `-dead_strip`, native code included, as Apple's `ld` does (ld64.lld does
  not). It is stripped before LTO too, so bitcode that only dead native code
  calls is neither optimized nor compiled (`bald-macho-lto-live`). Relinks
  follow the same rule. Bitcode counts every native name it mentions as used,
  even from its own dead code; what it generates calls to by itself is found
  after code generation, and LTO then runs again. `-r`, index-only and
  `--lto-emit-llvm` links, and images that export every global, keep every
  reference. Apple's `ld` also strips when an archive only holds bitcode
  that no reference loads; Bald does not.
- A Mach-O `-flat_namespace` executable references every undefined symbol of
  each flat (not `MH_TWOLEVEL`) binary dylib it links, as ld64's import atom
  does: those names load archive members and LTO keeps their definitions.
  As in ld64 they are not `-dead_strip` roots, so `-dead_strip` can still
  remove such a definition; export it, or pass `-u` or `-export_dynamic`.
  The stripping that LTO implies keeps them, so that dyld finds them. Whether
  Apple's `ld` does too hasn't been checked.

## AMDGPU ELF

Bald links AMDGCN device objects for ROCm into HSA code objects. A typical
native link is `bald-elf -shared --no-undefined -o kernels.co a.o b.o`.
The object headers select ELF64 little-endian machine 224. Explicit
`-m elf64_amdgpu` selects the HSA runtime ABI. Partial links (`-r`) carry
the target ID and code object version through to the next link.

- The selected objects must agree on code object version and GPU. Versions
  2 and 3 require identical flags. In versions 4 through 6, an unspecified
  XNACK or SRAM ECC setting can combine with on or off. Unsupported features
  must agree, as must the generic target version in version 6.
- Bald relocates kernel descriptors, scalar branches, PC-relative and GOT
  references including split high and low fields, and absolute data and debug
  addresses. The loader gets `R_AMDGPU_RELATIVE64` for rebased local pointers
  and `R_AMDGPU_ABS64` for symbolic pointers, including GOT entries. Device
  links have no PLT. The tested ABI uses ordinary function symbols and
  separate `.kd` descriptors. Legacy v2 kernel symbols are outside this scope.
  As in LLD, `.amdgpu_lds` declarations become absolute symbols, preserving
  the alignment and size without allocating storage in the image.
- For HIP bitcode, use LLVMgold built with the AMDGPU target and new enough
  for the compiler that produced the inputs. The general `bald` executable
  recognizes HIP's `-plugin-opt=mcpu=gfx…` even with only bitcode inputs.
  Clang can request matching optimization levels, for example
  `-plugin-opt=O2 --lto-CGO2`. Native links require no plugin.
- Use `-S` (`--strip-debug`) to drop debug information while keeping the
  symbols ROCr 10.1.0 reads by default. As in LLD, `-s` (`--strip-all`)
  removes `.symtab`. This runtime can then load the image but fail to
  look up its kernels. Its `LOADER_USE_DYNSYM=1` mode can use the exported
  descriptors in `.dynsym` instead.
- Device images are often embedded together in a host executable. By default
  Bald packs load segments in the file and keeps debug information without
  reserving incremental growth slots. Explicit `--incremental` still reserves
  them. A single device object under 1 MiB uses one worker by default.

Clang can select a separate linker for device images. Place symlinks
named `lld` and `ld.lld` to `bald-elf` in a private directory. Use
`-B/path/to/bin/` when Clang invokes the device linker directly. When
Clang 23 delegates device linking to `clang-linker-wrapper`, pass
`-Xoffload-compiler=amdgcn-amd-amdhsa -B/path/to/bin/` so the nested
compiler finds the same tools. The host link accepts `--ld-path`.

See [AMDGPU validation and performance](amdgpu.md) for reproduction steps.

## AArch64 ELF

- **Less common relocations**, as GNU ld carries them out: `GOT_LD_PREL19`,
  `TLSIE_LD_GOTTPREL_PREL19`, `TLSIE_MOVW_GOTTPREL_G1`/`_G0_NC`, signed and
  PC-relative MOVW, and local-dynamic `TLSLD_*` (small and tiny). Narrow
  absolute fields against globals in PIC output are refused as GNU ld (GNU
  mode) or lld (LLD mode) refuses them. `TLSLD_MOVW_G1`/`_G0_NC` and
  `TLSLD_LD_PREL19` are refused (GNU as and ld have no such form).
- **Tiny code model.** `adr` and literal loads reach ±1 MiB, so an incremental
  link of code that uses them for data or GOT slots leaves no room for patches
  after its unwind records, dynamic relocations and GOT.
- **Short branches between sections.** Nothing extends a `tbz` (±32 KiB),
  `cbz` or `b.cond` (±1 MiB), nor the short branches of the other
  architectures. An incremental link whose code uses one for
  another section, or tiny-model references, gives its `.text` sections no
  slots to grow in once they could put a target out of reach. A section whose
  slot could part a Thumb or PowerPC branch from its thunk does the same.
- **GOT relaxation** (as lld and mold): `adrp`/`ldr` GOT loads of a defined,
  non-preemptible, non-IFUNC, non-absolute symbol become `adrp`/`add`; a
  target beyond ±4 GiB keeps its slot. `--no-relax` keeps every GOT load (GNU
  ld never relaxes them).
- **Initial-exec TLS relaxation** in executables uses MOVZ/MOVK and avoids
  GNU ld's and LLD's stale upper bits from an unmatched MOVK.
- **Undefined weak symbols.** A `b`/`bl` to one with no PLT entry (static
  links) becomes a NOP, as in GNU ld (lld branches to the next instruction).
  In a static or non-PIE executable, where 0 is a fixed address, `adrp`,
  `adr`, literal `ldr` and relative words to one resolve to 0 plus addend
  when the field reaches it, so `&w` reads as null (GNU ld PR 22589; GNU ld
  2.44 and lld use the place). Otherwise, in PIC output, and for a call-like
  `R_AARCH64_PLT32` word, they resolve to the place itself plus addend
  (AAELF64's rule), so they are always in range; a PIE whose loader may bind
  it refuses them ("recompile with -fPIC"). An undefined weak thread-local
  sits at TP offset 0. A checked `MOVW_PREL` field that cannot hold the
  distance to 0 fails the link (GNU ld truncates it).
- **Code padding** is no-ops in GNU mode, with or without a linker script (GNU
  ld uses zeros, an undefined instruction, under a script that gives no fill).
  LLD mode writes zeros, except in `.init` and `.fini`, whose fragments run
  into each other across their padding (they crash when lld links them).
- Consecutive relocations at one offset are applied one by one, so the last
  wins, as in LLD; GNU ld composes them as the ABI describes. No assembler
  emits such a pair.
- **`--fix-cortex-a53-843419`** works as in lld, with GNU ld's `full`
  (default), `=adr` and `=adrp` forms. Stub room is reserved for every site,
  so `=adr` does not shrink the image as ld's does. Sections without mapping
  symbols are not scanned. A site near the start of an input section larger
  than the branch range gets its stub right before that section, where lld
  puts it after the section and reaches it through range-extension thunks.
  A sequence whose second instruction loads the SIMD register of the ADRP's
  number (`adrp x0; ldr q0, [x3]`) is fixed too, as in GNU ld; LLD 23 takes
  the load to write x0.
- Erratum stubs follow the last code of an output section, not a table that a
  script puts behind it (`.fini_array` between symbols in `.text`), which a
  program would walk into.
- Under lazy binding an IFUNC slot is in read-only `.got`, in reach of `-fpic`
  loads, but its `R_AARCH64_IRELATIVE` follows the jump slots in `.rela.plt` in
  GNU mode. BOLT (22) sorts that table by address, which breaks lazy calls: link
  with `-z now` for it. LLD mode has the record in `.rela.dyn`.
- **`--fix-cortex-a53-835769`** works as in GNU ld (lld lacks it).
- **Branch protection.** `GNU_PROPERTY_AARCH64_FEATURE_1_AND` is also merged
  from `.ARM.attributes`' `aeabi_feature_and_bits`, as mold does. A group
  of veneer landing pads (`bti c; b`) before an input is padded to its output
  section's alignment, as thunk islands are, so it can take more room than
  lld's, which only aligns that input. Under a linker script, islands and
  pads take their addresses from the final placement of the input they go
  with: the body, replayed around them (`. = ALIGN(4096)`), does not move
  inputs by the inserted sizes. In GNU mode the PLT entries of a BTI shared
  library take 24 bytes with a `bti c`, as in executables, when a script,
  `--section-start` or 64 MiB of code may put a veneer before a call; GNU ld
  keeps 16-byte entries and adds a `bti c; b` stub after the PLT.
- A `CLASS` whose members spill between far-apart `MEMORY` regions gets its
  thunks and erratum stubs after the spills settle. Room for the stubs can
  spill more members; the stubs are then planned again on that layout. Each
  spill made is repeated on every later binning. An output's flags include
  those of all its classes' members, as in lld, so code that spills behind
  read-only data is executable. lld pads some thunk sections to 4 KiB and can
  reject a region that bald fills.
- **PAuth.** LLD 23 rejects mixed signed and unsigned references to one
  symbol (bald keeps separate slots), lacks relocation 598 and authenticated
  IFUNCs, uses a base-relative record for fixed absolute targets, signs
  unsigned weak addends, truncates identities above 32 bits, and compares
  notes and attributes unnormalized.

## RISC-V ELF

**riscv64**:

- GNU ld's rewrites for targets beyond `auipc`'s reach, in both modes: `lui`
  for an undefined weak's 0 in position-dependent images (LLD refuses it), and
  `jalr ra, 0(zero)` for a call to one that nothing can bind, in every output.
  GNU mode uses `lui` for any low address out of reach, as GNU ld does.
- An `lla` of a hidden undefined weak in a PIE or a library is `lui` too: 0.
  GNU ld and LLD give the image's load address.
- An `R_RISCV_32_PCREL` word naming an undefined weak more than 2 GiB from 0
  fails the link (GNU ld truncates it to a wrong non-zero address).
- Code padding is zeros.
- An unrepresentable SET_ULEB128/SUB_ULEB128 difference is refused.
  ADD/SUB/SET fields naming an import are refused ("unresolvable", as GNU
  ld), as is one naming a shared library's preemptible IFUNC (LLD 23 writes a
  meaningless value), and a pointer word naming such an IFUNC with a non-zero
  addend. An unpaired R_RISCV_SET_ULEB128 is refused, as is an allocated
  RV64 R_RISCV_32 whose value fits neither 32-bit form (GNU ld and LLD
  truncate it; debug data still truncates). R_RISCV_SET32 writes the low
  32 bits (no LLD 23 signed check). In
  PIC output R_RISCV_32 refuses an undefined weak and HI20 any global (GNU
  mode), or any loader-bound symbol (LLD mode). GNU mode applies
  `R_RISCV_TLS_DTPREL32`/`64` in allocated sections (lld refuses them).
- **Relaxation** is planned once on the unrelaxed layout, as in mold, so
  targets brought into range only by other relaxations stay unrelaxed and
  `.text` can be slightly longer than ld.lld's fixed point. Absolute and
  linker-defined targets are not relaxed, nor are targets in another output
  section of a script unless it puts the two in one memory region (or uses
  none), one after the other, with nothing but alignments and constants
  between them.
- TLS descriptors relax to IE or LE in executables (GNU ld 2.44 keeps them).
- A TLS addend (`la.tls.ie a0, tls+4`) is kept in an initial-exec slot of
  its own, in both personalities (GNU ld drops it, LLD adds it to the
  slot's address). A general-dynamic `tls_index` or a library's TLS
  descriptor cannot hold one, so a non-zero addend there is refused.
- An executable does not export definitions it reaches through the GOT
  (GNU ld's RISC-V backend does, PR 31398).
- `-r` pads an aligned input placed after relaxable code with an
  `R_RISCV_ALIGN` of NOPs (as ld.lld does, also on LoongArch), so a later
  relaxing link keeps it aligned (GNU ld PR 34175). Code whose only marker
  is an `R_RISCV_ALIGN` shrinks too and counts as relaxable (GNU ld and LLD
  18 skip it, and the final link misaligns the input or fails).
- <a id="relaxation-labels"></a>Deliberate choice, also on LoongArch: `.symtab` leaves out the assembler's
  temporary labels (`.L*`, `L0^A`) in both modes, as GNU ld does by default.
  Assemblers keep them in objects only so that the linker can relax.
  ld.lld keeps most by default, and `L0^A` even with `-X`, which Clang
  passes on both machines and GCC on RISC-V. LLVM's symbolizer then names
  addresses inside a function `L0`. `--discard-none` keeps them. With
  `--emit-relocs`, relocations keep their targets without them.
- Under any `SUBALIGN`, what `R_RISCV_ALIGN` keeps is measured again on each
  layout until it settles, as the input may sit below its own alignment.
- A PC-relative address of an IFUNC in a library or PIE is its local stub,
  which data words and the exported symbol share, in both personalities.
  A shared library's preemptible IFUNC is refused there, as in LLD (GNU ld
  gives the PLT entry and the loader's IFUNC result, PRs 34252, 34256).
- In a position-dependent GNU-mode executable, an undefined weak whose
  address code takes is zero in its GOT slot too, with no dynamic
  relocation (GNU ld PR 32983).
- An output that keeps a Zicfilp landing-pad property has the psABI's landing
  pad PLT and IFUNC stubs, as in LLD and newer GNU ld. LLD and GNU ld write it
  for the unlabeled scheme only; bald does for function signatures too (its
  `lpad 0` accepts any label). Like them, bald leaves lazy binding, which the
  psABI rules out with this PLT, to `-z now` and the loader.
- RELA dynamic relocation places are left zero, as GNU ld and mold do;
  `--apply-dynamic-relocs` writes link-time values.
- Static images carry module ID 1 in a GD `tls_index` instead of `DTPMOD`.

**riscv32** (`-m elf32lriscv`, `elf32lriscv_ilp32f`, `elf32lriscv_ilp32`)
supports everything riscv64 does, with mold's RV32 differences:

- `R_RISCV_32` is the pointer relocation. A position-independent image refuses
  `R_RISCV_64` in allocated sections against an address that moves, as LLD
  does. GNU mode gives it an `R_RISCV_RELATIVE` for the low half, as GNU ld
  does and glibc's configure expects, unless the loader binds the symbol.
- Calls and tail calls within 2 KiB become `c.jal` (RV32 only) and `c.j`, as
  in GNU ld and LLD. GNU ld's relaxation to `c.lui` is not done on either; it
  only affects size.

## 32-bit ARM ELF

EABI5 little-endian only (`-m armelf_linux_eabi` or `armelf`).

- `--be8` and `--be32` are refused here (see [Big-endian
  forms](#big-endian-forms-of-the-little-endian-targets)).
- **Relocations** (mold's set plus `THM_ALU_ABS_G0_NC`–`G3_NC` and
  `ABS16`/`ABS8`); others are refused by name. Refused in PIC output:
  absolute MOVW/MOVT, address bytes and narrow data words against movable
  symbols, and `TLS_LE32` in shared libraries. `TLS_LDO32` against another
  module's thread-local is refused. `R_ARM_TLS_DESCSEQ`-style relaxation hints
  and pre-EABI relocations are refused.
- **Static base / RWPI.** The origin for `SBREL32`, MOVW/MOVT BREL and SB
  groups is the word-aligned start of the symbol's load segment.
- **Bare metal or Linux.** In GNU mode the emulation decides what
  `R_ARM_TARGET2` means, and so whether C++ exceptions work. Without `-m` it
  comes from the linker's name or directory (`arm-none-eabi/bin/ld.bfd`), else
  from GCC's `COLLECT_GCC` (`arm-none-eabi-g++`), else it is Linux.
- **Unwind tables.** Equal neighbouring rows are merged as in GNU ld, also
  across the output sections of a script. Code without unwind information more than 1 GiB from
  `.ARM.exidx` gets no `EXIDX_CANTUNWIND` entry, in both modes: a PREL31 field
  cannot name it. A row up to a table's length out of reach of code it only
  marks names the lowest address it can. Described code out of reach of its
  sorted row is an error.
- A conditional Thumb B.W to an import uses the PLT entry's Thumb stub and
  must be within ±1 MiB.
- **TLS**: an executable's GD/LD `tls_index` for its own TLS gets a dynamic
  `R_ARM_TLS_DTPMOD32` where GNU ld and lld write module 1 (the loader writes
  the same 1).
- **Attributes.** Inputs must be EABI5. `.ARM.attributes` are merged as GNU ld
  does (LLD copies the first input's, which can understate the architecture);
  architectures or profiles GNU ld cannot combine are refused, as is mixing
  VFP and core-register argument passing.
- **Layout.** Non-PIE base 0x10000; 64 KiB segment alignment (mold's), or
  4 KiB for bare metal in GNU mode (GNU ld's). Code
  padding is zeros.
- **Erratum veneers** (off by default): `--vfp11-denorm-fix=scalar|vector`,
  `--fix-stm32l4xx-629360[=default|all]`. A long `vldmdb` veneer loads its
  highest registers first (GNU ld's loads the wrong words). A stub out of
  branch range is an error.

## LoongArch ELF

**loongarch64** (LP64D/LP64F/LP64S, `-m elf64loongarch`):

- **Relocations**: mold's set plus the extreme code model's
  `TLS_DESC64_PC_LO20`/`HI12`. Refused by name: pre-2.40 `R_LARCH_SOP_*`,
  absolute TLS descriptor forms, 24-bit ADD/SUB. An ADD/SUB field naming a
  shared library's symbol is refused ("unresolvable"; GNU ld 2.44 and LLD 23
  write a meaningless value).
- Deliberate choice: `R_LARCH_GOT_PCADD_HI20`, `TLS_GD_PCADD_HI20` and
  `TLS_LD_PCADD_HI20` add the addend to the slot address, as LLD 23 does,
  though the psABI omits it. `TLS_IE_PCADD_HI20` must have a zero addend
  (LLD 23 adds it, pointing past the slot).
- Absolute forms and `R_LARCH_32` against a movable symbol are refused in PIC
  output. A `pcalau12i` high part out of ±2 GiB, or an ABS_HI20 beyond 32
  bits, fails the link unless the extreme-model companion follows (GNU ld and
  lld truncate). That includes `la.pcrel` of an undefined weak at the default
  base 0x120000000, where GNU ld's code yields 0x100000000 and a null check
  passes; compilers reach weak symbols through the GOT.
- **TLS**: LD code is GD code. Descriptors always relax in executables, even
  with `--no-relax`. The initial-exec rewrite must reach its GOT slot with
  a signed 20-bit page displacement, even for extreme-model input. The
  local-exec rewrite uses `addi.w`, so its TP offset must fit a signed
  32-bit word. Bald rejects either overflow. LE in a shared object is refused.
- **Relaxation** (mold's), planned once as on RISC-V. `R_LARCH_ALIGN`
  padding is always trimmed; `--no-relax` disables the rest. With
  `--emit-relocs` only padding is trimmed. The `add.d` of a local-exec
  sequence goes only when the nearest `TLS_LE_HI20_R`/`LO12_R` either side is
  marked `R_LARCH_RELAX` too: GNU as 2.42 marks the `add.d` alone under
  `-mno-relax`, after resolving the branches over it. GNU ld and LLD 23
  delete it regardless, and branches land one instruction too far.
- **Layout**: non-PIE base 0x120000000; 64 KiB max page size (mold's; GNU ld
  uses 16 KiB).
- `.symtab` has [no relaxation labels](#relaxation-labels), also in LLD mode.
- No range-extension thunks (as in mold): compilers emit CALL36.

**loongarch32** (`-m elf32loongarch`, text at 0x10000) shares the above at
word width, as in mold; `R_LARCH_64` in allocated sections is refused and
`pcalau12i` pairs are not relaxed.

## SuperH SH-4 ELF

`sh4-linux-gnu` (`-m shlelf_linux` or `shlelf`), following mold's
`arch-sh4.cc`.

- Relocations are RELA in form only: addends live in the word and `r_addend`
  is zero, so `--no-apply-dynamic-relocs` is refused.
- **Relocations**: `R_SH_DIR32`, `REL32`, `PLT32`, `GOT32`, `GOTOFF`,
  `GOTPC`, `TLS_GD_32`, `TLS_LD_32`, `TLS_LDO_32`, `TLS_IE_32`, `TLS_LE_32`,
  `NONE`, and the branches and literal loads `-mrelax` objects mark
  (`R_SH_IND12W`, whose addend already omits the CPU's four-byte PC bias,
  and `DIR8W*`). `R_SH_GOTPLT32` names the address slot, as `GOT32` does.
  Others are refused, as is `TLS_LE_32` in shared libraries. Nothing is
  relaxed.
- **Import addresses.** Non-PIE executables use canonical PLT entries and
  copies in both modes (musl's loader does not relocate a program's text). A
  shared library's `REL32` word naming a symbol that the loader may bind
  elsewhere is a dynamic `R_SH_REL32`, as in GNU ld. In a PIE, import
  addresses are symbolic text relocations, which the toolchain's own
  `Scrt1.o` needs, so SH-4 defaults to `-z notext` in both ELF drivers; an
  explicit `-z text` refuses them.
- `_GLOBAL_OFFSET_TABLE_[0]` holds `_DYNAMIC` without a PLT too, on SH-4 and
  m68k: uClibc-ng's own loader reads it.
- **TLS**: No descriptors; executables keep GD/LD sequences (GNU ld relaxes
  them).
- **Not supported**: IFUNC, FDPIC objects.

## ppc64le ELF

ELFv2 (`-m elf64lppc`). A little-endian ELFv1 object is refused.

- **PLT.** Imports get no canonical PLT entry: address references take
  symbolic `R_PPC64_ADDR64` (a text relocation under `-z notext`) where GNU ld
  copies or makes a canonical PLT entry. Data a non-PIC access names directly
  is copy-relocated (GNU ld leaves a dynamic REL64).
- **TLS**: executables relax GD, LD and IE only where `R_PPC64_TLSGD`/`TLSLD`/
  `TLS` markers say so; sections whose calls lack markers are left as
  compiled.
- **IFUNC** addresses are position-independent stubs (GNU ld uses IRELATIVE
  per pointer).
- **Range thunks** for `bl` beyond ±32 MiB. Thunks beyond 32-bit TOC reach
  build the 64-bit offset inline (GNU ld and lld use `.branch_lt`); a `pla`
  beyond ±8 GiB is refused.
- **Relocations** outside the ELFv2 set are refused by name. LE forms in
  shared libraries are refused as by lld, and TP- and DTP-relative forms
  against a shared library's variable are refused (GNU ld writes dynamic
  TPREL16 text relocations for both), as are absolute forms against a shared
  library's function. Fields are range-checked as lld checks them; `_HIGH*`
  forms are unchecked. LLD mode refuses a `DTPREL64` word naming another
  module's thread-local (LLD 23 writes a stand-in value).
- **Options.** GNU ld's tuning options (`--[no-]tls-get-addr-optimize`,
  `--[no-]toc-optimize`, `--[no-]plt-align`,
  `--emit-stub-syms`, ...) are accepted and do nothing (a `--plt-align=N`
  outside GNU ld's -8..=8 is still refused); `--plt-static-chain`,
  `--plt-thread-safe`, `--tls-get-addr-regsave` and
  `--no-save-restore-funcs` are refused.
- **TOC placement.** GNU mode keeps `.toc` as its own output section, right
  after a 256-aligned `.got` and inside `PT_GNU_RELRO`, also under an
  `INSERT` script, where GNU ld's default `.got : ALIGN(256) { *(.got .toc) }`
  still applies (GNU ld merges the two). `.TOC.` is `.got` + 0x8000.
  A script expression reads it too, except in GNU mode when a `.toc` output
  section could start the TOC.
- **Several TOCs.** In GNU mode, `-mcmodel=small` objects whose TOC entries
  exceed 64 KiB in total are linked as by GNU ld, big-endian too: runs of
  files get a TOC pointer each (`DT_PPC64_OPT` gets its bit 1), a later TOC
  starts with copies of the GOT slots its files use, and a call between two of
  them goes through a stub that moves r2. Such a call needs its `nop`, unless
  the callee uses no TOC pointer. The link is laid out with one TOC first and
  again when 16-bit offsets do not reach (`bald-ppc64-toc-plan`); others pay
  nothing. Where several TOCs may be needed (over 32 KiB of `.toc`),
  `--icf` folds code that has relocations only within one file: another
  file's calls have no `nop`, and its ELFv1 descriptors another TOC pointer.
  nothing. LLD 23 only sorts small-model `.toc` sections first and refuses
  what still does not fit, and so does LLD mode.
  Refused as out of range in GNU mode: one object needing more than 64 KiB
  (GNU ld refuses it too), `--no-multi-toc`, a `.TOC.` the link assigns,
  ELFv1 with `--power10-stubs`, a script that places `.toc` before `.got`, a
  script's link where files without a `.toc` need a later TOC, addresses
  from 512 GiB up, and a `@got` offset to an IFUNC from a later TOC.
- **Not done:** GNU ld's `.toc` optimizations, lld's `pld`→`pla` relaxation,
  and the `__tls_get_addr_opt` fast path.

## ppc64 ELF (big-endian, ELFv2)

Big-endian ELFCLASS64 with e_flags ABI 2, used by musl. ELFv1 `.opd` objects
and explicit ABI mismatches are rejected; `-m elf64ppc` accepts both
big-endian ABIs. Everything follows the ppc64le rules, including their
limitations.

## ppc64 ELF (big-endian, ELFv1)

Big-endian ELFCLASS64 with e_flags ABI 1 or 0 (`-m elf64ppc`). Select GNU
compatibility with `--flavor ld.bfd` or an `ld.bfd` alias. Shares
ppc64le's relocation, TLS and thunk rules, plus ELFv1 specifics following
mold's `arch-ppc64v1.cc` and GNU ld.

- **Function descriptors.** `DT_PPC64_OPD`/`DT_PPC64_OPDSZ` are not
  written.
- **References to `.opd+N`.** Splitting `.opd` moves these to a local
  function symbol or an added section symbol, never to the global function
  at that descriptor. GCC's virtual thunks jump with `b .opd+N` and no
  `nop`; bound to a preemptible global in a shared library, the jump went
  through a PLT stub that overwrote the TOC pointer the thunk's caller had
  saved. An object whose other tables number symbols (`SHT_REL`, address
  significance, call graph profile) keeps its `.opd` whole instead.
- **CREL.** Tables of an object with `.opd`, and those with a symbol-less
  `R_PPC64_TOC` (ppc64le too), are expanded to RELA first, so they get the
  same rewrites. Such a table without explicit addends is refused. SH-4
  objects with CREL are refused: their fields hold part of the addend.
- **IFUNC.** Addresses are `.igot` descriptor slots filled via
  `R_PPC64_JMP_IREL`. An IFUNC a library exports and calls is bound locally
  (GNU ld leaves it preemptible).
- **Discarded COMDAT copies.** Each `.opd` descriptor is its own input
  section, so a losing copy's descriptor goes with its group, also under
  `-r`. When `.opd` cannot be split (a PC-relative data reference into it),
  the descriptor stays, zeroed, with an `R_PPC64_NONE` relocation under
  `-r`; GNU ld deletes it, and reports such a `-r` output's `.opd` as "not
  a regular array of opd entries" when it links it.
- **Not done:** pre-binutils-2.20 dot-symbol (`.foo`) calls; GNU ld's
  `.toc`/`.opd` optimizations.

### Cross-target relocation policies

- GNU mode accepts full negative bitfield magnitudes for s390x 8/16/32-bit,
  SPARC 8/16/UA16/32/UA32 and m68k 8/16-bit absolute fields (an n-bit field
  accepts `-2^n .. 2^n-1`); LLD mode keeps its narrower ranges and rejects
  loader-bound weak and preemptible absolute symbols there.
- PowerPC32 GNU `TPREL32` words can be loader-filled; LLD mode diagnoses
  imported DTP offsets instead of writing a stand-in value. m68k and SH-4
  local-dynamic offsets to another module's TLS are diagnosed.
- A non-PIE SPARC executable uses a canonical PLT for an imported IFUNC even
  from writable data, so an addend applies to the function, not its resolver.
- For words that need the load address in an unusual form, PowerPC and SPARC
  shared libraries name `.bald.load_bias`, a symbol of value 0, in `.dynsym`,
  where GNU ld names its sections' local symbols. It is hidden, so no other
  module binds to it and `dlsym` does not find it. It is no local symbol, as
  those come first in the table and would renumber the others.

## s390x ELF (big-endian)

`-m elf64_s390`, following mold's `arch-s390x.cc`.

- **Relocations**: every `R_390_*` mold applies, with `GOTPLT*` (as GOT),
  `TLS_IE32/64` (LLD mode also allows PIC) and `TLS_LE32/64` (executables).
  Narrow absolute fields against movable targets are refused in PIC output,
  as are PC-relative references to preemptible symbols from shared
  libraries. Bald range-checks narrow absolute values at link time.
  `lgrl` via GOTENT of a local symbol becomes `larl`.
  `R_390_GOTPLTENT` (which mold lacks) loads the address slot (GNU ld uses
  the `.got.plt` slot). In a fixed-position executable `larl f` or
  `larl f@PLT` publishes a canonical PLT entry, as GNU ld does. An explicit
  `larl f@PLT` for a protected import uses an ordinary PLT entry.
- **Undefined weak addresses.** GNU-mode LARL rewrites keep the addend (LAY,
  LGFI or LLILF); GNU ld writes zero regardless of addend. `larl f@PLT` and
  `brasl f@PLT` are rewritten too when `f` has no PLT entry: the distance to
  zero wraps in an image above 4 GiB, and a static PIE moves.
- **`-msmall-exec`.** Its calls reach 64 KiB. Bald reports one that is too far
  (`R_390_PLT16DBL ... out of range`) in both modes. GNU ld 2.44 links it and the
  program jumps to a wrong address; a static glibc program is too large already.
- **PLT/GOT.** mold's 48-byte PLT0 and 16-byte entries. `.got` has three
  reserved words with `_DYNAMIC` first; a PIE's `.got[0]` gets a RELATIVE
  record as in GNU ld (lld leaves it link-time).
- **TLS**: variant 2. Executables relax GD and LD as lld does; shared
  libraries keep them.

## m68k ELF (big-endian, 32-bit)

`m68k-linux-gnu` (`-m m68kelf`), following mold's `arch-m68k.cc`.

- **Relocations**: `R_68K_32/16/8`, `PC32/16/8`, `GOT32/16/8` (as GNU ld:
  against `_GLOBAL_OFFSET_TABLE_` the GOT address, else the slot),
  `GOT32O/16O/8O`, `PLT32/16/8`, `PLT32O/16O/8O` (mold refuses these), TLS
  (`TLS_LE*` not in shared libraries). Narrow fields are range-checked as GNU
  ld does. Narrow absolute fields against movable targets are refused in PIC
  output, as are PC-relative references to preemptible symbols from shared
  libraries. No relaxation.
- **GOT/PLT.** `%a5` holds the GOT. mold's 18-byte PLT0 and 14-byte entries
  (GNU ld uses 20-byte ones, so `objdump` mislabels PLT entries).
- One GOT, addressed from its start: `--got=negative` and `--got=multigot` are
  refused.
- **TLS**: no descriptors. Executables keep GD/LD sequences (GNU ld relaxes
  them); static executables keep GD with module 1.
- **Not supported**: IFUNC, `R_68K_GNU_VTINHERIT`/`VTENTRY`.
- `e_flags` merge as in GNU ld: ColdFire variants one CPU could run take the
  larger instruction set and every unit used, and CPU32 with Fido is Fido.
  Other different CPU variants are refused.

## 32-bit PowerPC ELF (big-endian)

`powerpc-linux-gnu` secure-PLT ABI only (`-m elf32ppclinux` or `elf32ppc`),
following mold's `arch-ppc32.cc`. `--secure-plt` is accepted; `--bss-plt` is
refused.

- **Relocations**: every `R_PPC_*` mold applies plus `ADDR24`, `ADDR14*`,
  `ADDR30`, `LOCAL24PC`, `PLTREL32`, inline-PLT forms (`-mlongcall`,
  `-fno-plt`) and TLS markers; `TPREL16*` not in shared libraries. `ADDR16`
  is range-checked as GNU ld checks it. Narrow absolute fields against
  movable targets are refused in PIC output, as are PC-relative references
  to preemptible symbols from shared libraries.
- **PLT/GOT.** mold's secure PLT (64-byte header, 36-byte self-locating
  entries). IFUNC stubs are 36 bytes with `R_PPC_IRELATIVE` in `.rela.dyn`;
  a PIC word naming an IFUNC points at its stub (GNU ld puts the IRELATIVE on
  the word).
- **TLS**: GNU mode rewrites no sequences (as mold; GNU ld relaxes GD/LD in
  executables). LLD mode rewrites GD and IE accesses to local variables in
  executables, but not `-fno-plt` GD calls, which it refuses. Like LLD, it
  breaks GD calls that lack an `R_PPC_TLSGD` marker. Static `tls_index`
  names module 1.
- **Not supported** (nor in mold): BSS PLT (`-mbss-plt`), small data
  (`R_PPC_SDAREL16`, `-msdata`), `SECTOFF*`, `GOT_DTPREL16*`, `R_PPC_EMB_*`.
  C++ and static PIE are untested.

## SPARC V9 ELF (sparc64, big-endian)

`sparc64-linux-gnu` (`-m elf64_sparc`), following mold's `arch-sparc64.cc`.

- **Relocations**: every `R_SPARC_*` mold applies, including `OLO10`,
  `GOTDATA_*`, `SIZE32`/`SIZE64` and TLS. Narrow absolute fields against
  movable targets are refused in PIC output, as are PC-relative references
  to preemptible symbols from shared libraries. Differences from mold:
  `WDISP16` uses bits 21:20 and 13:0 (GNU ld and the ISA; mold is wrong),
  narrow absolute fields accept signed or unsigned values, and
  `GOTDATA_OP` loads relax only where `%hix`/`%lox` reach (mold truncates).
  Every GOTDATA_OP target therefore gets a GOT slot, as GNU ld allocates one.
  `SIZE32`/`SIZE64` give the definition's size, a shared library's included
  (GNU ld 2.42 writes the address). An `R_SPARC_32`/`UA32` value that
  overflows in a `.stab*` section (code above 4 GiB) is truncated with a
  warning, as GNU ld ignores it (PR 12152); elsewhere it is an error.
- A `DISP`, `WDISP` or `PC` field that cannot reach 0 for an undefined weak
  fails the link (GNU ld ignores the overflow and writes a wrong target).
- **PLT.** `.plt` is writable code; beyond 32764 entries mold's large form.
  Canonical PLT entries and COPY for non-PIE imports.
- **Dynamic relocations** leave places zero (glibc adds the contents to the
  addend): `--no-apply-dynamic-relocs` is the default and
  `--apply-dynamic-relocs` is refused.
- **IFUNC.** A PIC word naming an IFUNC points at its 16-byte canonical
  `.iplt` stub (GNU ld puts the IRELATIVE on the word).
- **TLS**: variant 2; executables relax GD and LD with mold's rewrites.
- **Layout.** 8 KiB alignment (GNU ld uses 1 MiB: `-z max-page-size=0x100000`).
  Mixing UltraSPARC and HAL is refused.
- **Unaligned words**: a misaligned `R_SPARC_64` in PIC output gets
  `R_SPARC_UA64` in both modes, as GNU ld writes it. glibc stores `R_SPARC_64`
  and `R_SPARC_RELATIVE` with one aligned store, which traps (SIGBUS) on an odd
  address; LLD refuses such a word instead.
- **Not done**: static PIE (no sparc64 `rcrt1.o`).

## Big-endian forms of the little-endian targets

aarch64_be, armeb, big-endian RV64/RV32 and sh4eb support everything their
little-endian sections list (IFUNC excepted on SH-4). Emulations:
`aarch64linuxb`/`aarch64elfb`, `armelfb_linux_eabi`/`armelfb`,
`elf64briscv`/`elf32briscv` (plus `_lp64`/`_ilp32` spellings),
`shelf_linux`/`shelf`.

- **BE8.** Big-endian ARM objects are BE32. Final links produce BE8, as mold
  does, and require `--be8`; BE32 images (`--be32` or neither) are refused.
  `-r` output stays BE32 without the flag.

## WebAssembly

Bald detects the WebAssembly object format automatically. Use `-m wasm64`
for final wasm64 links, as with `wasm-ld`. The standalone `bald-wasm` command
and `bald -m wasm32` also select WebAssembly explicitly. See [the WebAssembly
backend documentation](../crates/bald-wasm/README.md).

Bald follows wasm-ld 23; older releases are not a target. Notable behaviour:

- PIC output imports `env.__stack_pointer` only when code uses it.
- A shared library's default entry is `__wasm_call_ctors`.
- `__wasm_apply_data_relocs` exists only when it applies a relocation.
- `--cooperative-threading` (Clang 23's `wasm32-wasip3`) works, also in
  wasm64 (where wasm-ld 23's output is invalid).
- `-r --shared` and `-r --unresolved-symbols=import-dynamic` write
  relocatable output with `dylink.0`.
- The stack comes first in memory unless `--no-stack-first`.
- A link is incremental unless `-O2` and above, `--lto-O1` and above,
  `--strip-debug` or `--strip-all` is given, or `--no-incremental`, and
  otherwise only if its objects have debug information (clang passes wasm-ld
  no `-O`); an incremental link keeps [a cache](#incremental-layout). Emscripten
  asks for `--strip-debug` unless its own link command has `-g`, also for
  objects compiled with it.
- `--export` naming no definition is an error unless undefined symbols are
  allowed. `--export-all` exports what wasm-ld defines; a PIC `__tls_base` is
  set at startup where wasm-ld 23 miscomputes it (see the [parity
  notes](../crates/bald-wasm/PARITY.md)).
- Exports follow wasm-ld's order: memory, early linker symbols, inputs in
  first-seen order, then optional and writer-generated symbols.
- A direct call to a function defined with another signature always warns
  and goes to a trap stub, also when the call extracts the definition from an
  archive or `--start-lib` group, where wasm-ld 23 checks nothing and writes
  a call that does not validate (see the [parity
  notes](../crates/bald-wasm/PARITY.md)).
