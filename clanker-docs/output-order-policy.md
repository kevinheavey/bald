# Output order policy

Exact byte identity with LLD (or GNU ld) is not a requirement for bald's ELF
output. Behaviour compatibility and determinism are. The same holds for PE/COFF
output in the `lld-link` driver; see [PE/COFF](#pecoff) for how the rules
carry over.

The lists below are the cases examined so far, not a complete list. Judge any
other order by the same two tests: can a program or its user observe it, and
is it deterministic? An order that passes both may change in any driver, GNU
mode included; nothing here needs to grant it first (see
[how to read these documents](README.md)).

## Requirements

1. **Behaviour is unchanged.** Which archive members load, which definition each
   symbol binds to (weak, common, COMDAT, `--wrap`, versions, shared libraries),
   visibility, relocation results and diagnostics follow the documented LLD and
   GNU ld rules ([compatibility](compatibility.md)), in both ELF drivers.

   This includes winners that depend only on archive member load order. Of
   several weak definitions the linker keeps the first that it reads, and C
   libraries may give one name different weak defaults on purpose. Until
   2026-12-23 the `ld.lld` driver could keep another one. For the copies of a
   COMDAT group without such a name, any deterministic order will do: they
   differ only if the program violates the one definition rule.
2. **Runtime-visible orders keep their defined rules.** These are semantics, not
   layout:
   - `DT_NEEDED` order and shared-library search order;
   - `.init_array`, `.fini_array`, `.preinit_array`, `.ctors` and `.dtors` order.
     Exception (decided 2026-11-10): where Bald extracts archive members
     without LLD's order, the order between sections of *different archive
     members* follows Bald's member load order (the time lld would take up
     the member's first extracting reference, then input position), not
     LLD's depth-first extraction order. Command-line objects keep their
     order, and order within one input is unchanged. C++ leaves dynamic
     initialization order across translation units unspecified, and GNU ld,
     LLD and mold already differ here;
   - IRELATIVE (ifunc resolver) order. Resolvers can call back into the
     program, so one must find what it calls already bound. Resolvers the
     output defines follow LLD's symbol insertion order, since one may call
     another. Imported IFUNCs bind after every other import. A record that
     binds a preemptible IFUNC the output itself defines (an absolute word or
     a `GLOB_DAT` slot) runs its resolver at once, so these follow every
     other symbolic record and precede IRELATIVE, in both modes and after an
     incremental patch. GNU ld does the same. LLD sorts them by symbol, and
     its library can then call the wrong function: here a program that works
     comes before LLD's order (decided 2026-12-23, [dyn-order](dyn-order.md));
   - symbol interposition and lookup order;
   - section placement order within output sections. It sets code locality, and
     `--symbol-ordering-file`, `--call-graph-ordering-file`, linker scripts and
     `SHF_LINK_ORDER` refine it.
3. **Output is deterministic.** The same inputs and options give the same bytes
   whatever the thread count, scheduling or machine. Any parallel algorithm
   places its results by a key that is a pure function of the inputs, never by
   completion order.
   A relink over an earlier output (`--incremental`, or a default link that
   finds its cache) is the exception: a patched output behaves as a full link's
   but has other bytes, so they depend on the edits before. Whether a link is
   patched can also depend on measured times, once attempts have cost at least
   some 50 ms (5 ms for refusals in short links). `--cache=0` gives the bytes
   that depend on inputs and options alone.
4. **Exact LLD byte layout is a non-goal.** Orders with no observable effect may
   use any deterministic rule that is cheaper to compute. Examples so far:
   - `.symtab` and `.dynsym` symbol order (subject to `.gnu.hash` constraints),
     including the order of same-address, same-sized function aliases, so
     symbolizers may print a different (equally correct) alias than with LLD;
   - GOT, PLT, `.got.plt` and IPLT slot numbering;
   - dynamic-relocation order, except IRELATIVE and records that bind the
     output's own IFUNCs, and except the relative
     relocations of an image made with a linker script, which ascend by
     address (`bald-output-dyn`'s `ordered`): Linux's `sorttable` edits an
     arm64 kernel's `.rela.dyn` on that assumption;
   - the placement order of extracted archive members, as long as requirement 1
     decides which members load and requirement 2 decides section order where a
     rule exists;
   - merged-string pool order;
   - section sizes LLD would shrink that bald leaves padded, such as unused
     trailing `.eh_frame_hdr` rows, or merge strings `--gc-sections` keeps in
     a link without memory regions ([below](#strings-that-only-dropped-code-used)).

## Strings that only dropped code used

`--gc-sections` keeps or drops an input section whole. An object's strings
share one `.rodata.str1.1`, so one string in use keeps them all. GNU ld does
the same. LLD drops each entry of a mergeable section that no live relocation
names. Bald does that in LLD mode if a linker script replaces the default one
and has a `MEMORY` command with a region.

That is the condition because it says what the size is worth. A script gives
the sizes of a device's memories, and 1 to 5 KB of unused strings can be what
does not fit. To find the strings in use, Bald reads the relocations of the
live sections once more. That adds 2 % to the instructions of a Zephyr shell's
link (140 million). A large hosted link has far more relocations to read, and
there the strings do not matter. Such links keep them and never run this code
(`bald-layout-string-gc`). A kernel's script, which has no `MEMORY`, counts as
hosted.

Where Bald keeps more than LLD:

- A section that `KEEP`, SHF_GNU_RETAIN or a C identifier as its name keeps
  stays whole. LLD keeps only its first entry, and those that relocations name.
- A symbol keeps its entry unless it is a `.L` temporary or a mapping symbol
  (`$d`), as a script, `--defsym` or a debugger may use it.
- `--incremental`, `--emit-relocs` and `--discard-none` keep all strings: a
  later edit, a kept relocation or a kept temporary could name one.

## Current choices

- Global numbering. Globals are grouped by name shard, and each shard numbers
  its names by first occurrence (file, then symbol). Executables whose
  occurrences nearly all come with archive-name table keys once numbered by
  key instead. A link that takes over its retained archive closure
  (`bald-elf-archive-reuse`) builds no such table, so in GNU mode a full
  relink ordered `.symtab` differently from a link from scratch, which also
  changed the build ID. `bald-elf-finish` therefore no longer asks for
  numbering by key. On a 100 MB GHC program the difference was below the
  noise with four threads, and about 2 ms of 340 with one.
- LTO output placement. Generated objects take the slot of the first
  claimed (non-probe) IR file in whichever order the retained inputs are
  kept: command-line position, or, when the ld.lld driver keeps them in
  archive load order, the claim's load rank. They must never precede
  `crt1.o` and `crtbeginT.o`: a static program registers `.eh_frame` from
  `crtbeginT.o`'s `__EH_FRAME_BEGIN__`, so FDEs placed before it are not
  found and throws reach `std::terminate`
  (`elf_lto_links::binding_across_lto::lld_static_cxx_throw_from_a_gcc_ir_archive_member_is_caught`).
- Archive member load order. In the ld.lld driver, links the one-pass
  selection decides (`bald-resolve-extract-onepass`: no script expressions,
  LTO, `--wrap`, versioned archive names or shared-library references to
  archive names) load members by the time lld would take up each member's
  first extracting reference, then input position, as the order-free
  planner already did for large links. If members that load at one time define
  the same weak name, those follow lld's depth-first walk instead. Members that
  need each other always load at one time. If the parallel search ends without
  a plan, a serial one runs: which order a link gets must not depend on how
  threads interleave. Other links keep lld's depth-first
  order where the ordered drain decides them.
- `.symtab` globals follow global numbering under both personalities, except
  in links whose IFUNC plan keeps LLD's insertion ranks.

## PE/COFF

The requirements above apply to the `lld-link` driver with these readings
(2026-12-08). Since 105f2c47de (2026-12-09) Bald loads lld-link 23's members
in lld-link's own order anyway, so the freedom below is unused today; it
remains available where a faster order needs it, with the same members.

- **Which members load is unchanged (requirement 1).** In COFF this is a
  stronger claim than in ELF: an extracted member's `/DEFAULTLIB` directives
  add libraries to the search, and weak externals that search libraries and
  `/ALTERNATENAME` fallbacks resolve in passes. Member load order may differ
  from lld-link's only where the set of loaded members, and the definition
  each symbol binds to apart from the cases below, stay lld-link's.
- **Load order may differ.** Bald may take up references in its own
  deterministic order; for instance it resolves the entry point and the CRT
  startup code it needs early, where lld-link reaches `mainCRTStartup`'s
  members after the inputs' other references. As in ELF this changes only
  the first copy of a `SELECT_ANY` COMDAT that differs between members (an
  ODR violation: against the MSVC static runtime, a 27-byte rather than
  30-byte copy of the same template destructor) and the order between
  sections of different archive members.
- **Runtime-visible orders (requirement 2).** `.CRT$XC*`/`.CRT$XI*`
  initializer and `.CRT$XL*` TLS callback order keeps the `$` suffix
  grouping and, within a group, command-line objects' order and the order
  within one input; between sections of different archive members it
  follows Bald's member load order. C++ leaves dynamic initialization order
  across translation units unspecified.

## Verification

- The [Lean comparison](system-link.md#comparing-other-linkers) accepts LLD's order of archive members or the one under
  [Current choices](#current-choices), and rejects any other order of constructors. A change to that rule has to change
  [its copy](../verification/SystemLinkCompareOrder.lean) too.
- Determinism tests link the same inputs at several thread counts and compare
  bytes (`output_order_policy.rs`).
- `bald-elf-equiv` compares outputs with LLD's without regard to the orders of
  requirement 4, and compares the runtime-visible orders of requirement 2
  exactly.
- Tests that assert one of LLD's cosmetic orders should assert the underlying
  behaviour instead.
- `scripts/bench-scorecard-dev.py --equivalent` accepts a candidate whose
  output `bald-elf-equiv` finds equivalent to the control's, for changes to
  the orders of requirement 4; failing that, one equivalent when both are
  relinked with `--emit-relocs` (member placement moves code); failing
  that, one that loads the same members (`--why-extract`), for changes to
  member load order under requirement 1.
- PE: `target/ci-test/examples/fuzz-unwind-semantic-pe --native` (weekly on Windows,
  `deep-pe-native.yml`) links against the real MSVC static runtime and compares
  only the case's own functions; `fuzz-tls-semantic-pe` takes the
  reference's order of archive members' TLS callbacks. Checked 2026-12-08
  against lld-link with `/map`: on a C++ exception program, the same 250
  runtime members loaded, in a different order.
