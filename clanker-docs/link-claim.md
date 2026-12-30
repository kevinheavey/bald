# The claim about a whole link

[EquivalenceFor](../verification/LinkReferenceSystemEquivalence.lean) says that a linker makes the same program as
the Lean linker out of the same command, for every kind of x86-64 output: static programs with or without a C library, static
PIEs, PIEs, programs at a fixed address and shared objects. This is a guide to reading it. It is proved for the Lean linker. Nobody has
proved it for Bald yet: [streams 120 to 128](lean-linker-roadmap.md#stream-120-stages-for-all-kinds) work on it, one stage of Bald each.

**Which rules apply?** Give `EquivalenceFor` the invocation `.driver program`, with the actual name in argv[0]. The linker takes the remaining
arguments as given, including response files. [Invocation.select](../verification/LinkReferenceInvocation.lean) consumes a leading pair
`--flavor NAME` or `-flavor NAME` before expanding them. The name `gnu` here selects the ELF driver of LLD.

| Invocation | Archive search | Default response quoting |
| --- | --- | --- |
| `bald`, `bald-elf`, `ld` | lazy | GNU |
| `ld.lld`, `bald --flavor ld.lld` | lazy | LLVM |
| `ld.bfd`, `bald --flavor ld.bfd` | in order | GNU |

For example, only the lazy search can go back to an archive for a name first used by an object after it.
In single quotes GNU keeps a backslash where LLVM takes the next character literally.
This models ordinary Unix ELF commands with default response parsing. Environment defaults, Windows quoting and isolated handoff are outside this model.
The mapping from the Rust driver to these rules is tested. Proving it for Bald remains work for the driver and argument stages.
The original `Equivalence` takes GNU arguments after driver selection (`.gnu`). Its reference is unchanged by definition (`referenceFor_gnu`).

[The differences between the modes](#where-gnu-ld-and-lld-differ) are listed below, with links that show them.

[A much shorter description](short-program.md) of what a program means in memory is being written. Once it is proved that `Means` implies it, start there.

The claim (`SystemEquivalentIfFor`) says three things. Bald **accepts** what the Lean linker links, with a list of exceptions. It **refuses** inputs that contradict each
other. The files of both **agree** with the command: each is what the command asks for, at addresses of the linker's own choice (`Means` in
[SystemLinkMeaning](../verification/SystemLinkMeaning.lean), with [one more condition](#what-a-file-has-to-mean)).

[Equivalent](link-reference.md#equivalence-with-bald) is an older claim, only about freestanding static programs, in other and longer words. [Streams 79 to 90](lean-linker-roadmap.md#stages-of-a-fresh-link) prove
it for Bald, so it stays as an intermediate form of these proofs. It compares Bald with the freestanding stages of the Lean linker (`linkFreestanding`), which are now only used
for scripts, relocatable output and other processors. Nobody needs to read it to know what is claimed.

## What to read, in this order

1. `EquivalenceFor`, `SystemEquivalentIfFor`, `Excused`, `ClashesFor`, `AsksSystemFor` and `HandsFor` in
   [LinkReferenceSystemEquivalence](../verification/LinkReferenceSystemEquivalence.lean).
2. `System.beyond` in [LinkReferenceSystemLimits](../verification/LinkReferenceSystemLimits.lean): the links that are left out, with the reason
   for each.
3. [SystemLinkMeaning](../verification/SystemLinkMeaning.lean), from the end. `Means` asks for places at which every
   condition in `Case.conditions` holds. Each condition is a short definition above it, with a sentence about its purpose.
4. `View` in [SystemLinkAudit](../verification/SystemLinkAudit.lean): how a loader reads a file. `Means` reads the file only through it.
5. `System.program` in [LinkReferenceSystem](../verification/LinkReferenceSystem.lean) and what it calls: what a command selects. That is the
   largest part: options, scripts, reading of objects, archives and libraries, choice of definitions, garbage collection. `Selection` holds the result.

The stages after that, which place sections, build tables and write bytes, do not matter for what a right file is. The statement names the
reference as a program only to say "if it succeeds".

[ClaimSize](../verification/ClaimSize.lean) counts the lines that statements reach through their definitions, without proofs, comments and blank
lines. On 2026-12-24:

| Statement | Lines |
| --- | --- |
| `Equivalent`, the claim before stream 118 | 26,976 |
| `Equivalence`, both claims together | 27,045 |
| The reference linker, which both include | 26,308 |
| The conditions of the older claim, without the reference linker as a program (`Asks`, `Demand`, `Meets`) | 23,370 |
| The same for the claim (`AsksSystem`, `Clashes`, `Shows`, `Excused`) | 9,911 |
| `Means` alone | 2,354 |
| `Meets` alone | 6,761 |

So the claim says more than the older one and takes less than half as much reading. Almost all of the rest of the reference counts for
one word, "succeeds". The older claim needs more because `Asks` names the finished plan of the reference, layout included.

## What a file has to mean

With `--gc-sections`, a file can also contain unused sections of the inputs, and these are right, too (`Selection.allows`, `Selection.grown`). They are only sections that the option took away: no constructors, notes
or tables that somebody walks over, and nothing between a `__start_x` and `__stop_x` that the program uses. A file has to name such a section only if something in it is needed, for example a function that the loader calls.
Code that nothing reaches is not checked.

`Means` lists 26 conditions with a name for each, and the [checker](#checking-a-file) prints the names of those that fail. In short:

- **Contents.** Each section that is in the file has one address, its alignment, its access and its bytes. Constants can be writable if a section of the same name is, since linkers join the two. No two overlap. Each relocated
  field leads to the definition that the command selects, directly or through a GOT word, PLT entry or copied variable. Changed
  instructions (GOT and thread-local accesses) must be one of the known forms. All references to one string or constant lead to the same copy, and
  all that see the address of an indirect function get the same one. No variable of the program is also a word of the GOT.
  In a file that the loader can put anywhere, a distance never leads to a number or a null pointer, and no instruction holds an address as a number.
  A program can settle that nothing defines an optional (weak) name and store a null pointer, but then nothing else in it asks the loader for that name.
- **Which sections.** Everything that a needed section refers to is needed. So are the entry point, exports, constructors, startup code, notes
  and `SHF_GNU_RETAIN` sections. A linker can keep more than that, so the statement needs no exact set of live sections.
- **Tables that code walks.** Constructors in order, `.init` and `.fini`, `__start_x` to `__stop_x`, and the tables of GCC's startup files.
- **The kernel.** No two segments share a page, none is both writable and executable, and the other headers lie where they say. A program has its
  headers in memory, where startup code can find them from `__ehdr_start`.
- **The loader.** Interpreter (and then a dynamic section), needed libraries in order, soname, search paths, flags, exported symbols with versions, sizes and
  visibility, requested symbols, hash tables, relocations and RELRO.
  The loader or startup code can write each word that it fills in. A static program at a fixed address only has relocations for resolvers.
  The tables of versions end where a loader stops, each number of a version has a record, symbol 0 is local, the first DT_RELACOUNT relocations are relative ones, and there is no tag that neither the claim nor the
  command knows. glibc 2.39 crashes or stops at files that break one of these rules, except perhaps for a number without a record.
- **Limits of the image that a file exports.** `_end`, `_edata`, `__start_x` and the like have the right address in the dynamic symbol table. If the command exports such a name, for example because a library of the
  link refers to it, this follows from the conditions `exports` and `names of the linker`. A file can also export one that the command does not ask for, and a library that the program loads later can use it. `Means` accepts
  any address there, so the claim asks for more than `Means`: `Tells` in [SystemLinkMeaningLimits](../verification/SystemLinkMeaningLimits.lean) has the condition `Case.bounded` too, at the same places. The checker calls it
  `exported limits`. This is not checked for links with a script, which can put `_end` anywhere.
- **Unwinding.** A search of `.eh_frame_hdr` finds for each function its own record from the input, with its personality routine and
  exception table. The list of records that the startup code of a static program registers is right too, since the unwinder looks there first.
  Every other row of the table leads to a record for the code that it names.

## Where GNU ld and LLD differ

Bald follows LLD by default, so these decide what the claim says about most of its links. `Selection` holds the result of all of them, and `Means` then has the same words for both modes.
[The test](../verification/link_mode_differences.py) links each case with GNU ld 2.42, LLD 23.1.5, and Bald and the Lean linker in both modes. The outcomes below are those of all three linkers of a mode, except where a note says otherwise.

| | GNU ld | LLD |
| --- | --- | --- |
| An archive in front of the object that needs it | not searched again: refused. Bald goes back to it, which `System.beyond` leaves out | its member is loaded |
| A name in two archives | from the one searched when the name is missing | from the first archive that has it |
| Tentative storage, and a member with a definition | the member is loaded | the member is not loaded |
| `--start-group` inside a group | allowed | refused |
| `--defsym y=f`, with `f` only in an archive before | refused | loads `f` |
| `--as-needed` library in front of its use | not needed: refused | needed |
| `--as-needed` library that only removed code uses | needed | not needed |
| Weak reference, and `--as-needed` leaves out the first library that has the name | taken from a later library | null |
| Program's definition that only a library uses that `--as-needed` leaves out | not exported | exported |
| Weak definition, then a unique one (`STB_GNU_UNIQUE`) | the unique one | the weak one. The Lean linker refuses the link |
| Definition in a section with `SHF_EXCLUDE` | ignored | counts, and using it is an error. The Lean linker refuses the link |
| Undefined name that only debug information uses | refused | allowed |
| No entry point | first code | address 0. The claim allows both |
| `__dso_handle` | undefined | defined |
| `__GNU_EH_FRAME_HDR` | defined | undefined |
| Object that defines `_end` | the linker's value wins | the object's wins. The claim allows both |
| Version script that names something missing | allowed | refused |
| `local: f` in one version, `f@@V` in the object | exported | hidden |
| `extern "C++"` in a version script | the text of GNU ld | LLD's own text. The Lean linker refuses it, and in GNU mode `System.beyond` leaves it out |
| Writable section to merge, or a string without an end | allowed | refused (`Excused.mergeable`) |
| Two unwind records for one function, with `--eh-frame-hdr` | refused | the table has one. The Lean linker refuses the link |
| `.eh_frame.extra` | unwind records | data |
| `PT_GNU_STACK` if an object says nothing about the stack | missing | not executable |
| PIE without `--dynamic-linker` | the usual loader | no loader |
| Address in read-only data of a PIE | `DT_TEXTREL` | refused |
| `--defsym g=f` for a hidden `f` in a library | not exported | exported |
| `-Bsymbolic` with `--dynamic-list` or `--export-dynamic-symbol` | the loader looks for names in the usual order | the library is marked, so the loader looks there first, also for the names in the list. Both leave the same names open |

Bald differs from LLD on purpose in three of these cases. It keeps a section for its `__start_x`, as with `-z nostart-stop-gc`, drops a section with `SHF_LINK_ORDER` whose owner lost its group, and
orders the members that one file brings in [by their place in the command](output-order-policy.md#requirements). The claim allows either order.

**Is the claim true in LLD mode?** About 1,100 generated links look for a counterexample: each kind of section with a `__start_x`, each name of a linker, each pair of definitions of one name, in several kinds of output,
and definitions that leave with a lost COMDAT group.
On 2026-12-29 the first run found six kinds in LLD mode, where Bald did what LLD does and the claim asked for something else. Now there is none:

- The Lean linker defined `__GNU_EH_FRAME_HDR`, `__rel_iplt_start` (which only machines with `REL` relocations have) and the limits of removed `SHF_LINK_ORDER` sections.
- It chose a unique definition over an earlier weak one, and ignored definitions in excluded sections. It refuses both now (`Lazy.strange`), and also limits of sections that are not loaded. No compiler makes such files.
- `ClashesFor.lazyTwice` asked Bald to refuse two absolute definitions with one value (`v=5` in both files), which LLD accepts unless the value is zero (`SystemLink.agree`).
- The claim said that a library with `-Bsymbolic` and a dynamic list isn't marked with DF_SYMBOLIC, as in GNU ld (found on 2026-12-30, `Options.selfFirst`).
- The limits of a removed section in a shared object, or beside one, are left out if code that stays uses them: the Lean linker refuses that (`Fate.forsaken`). AddressSanitizer can lead to such a link if `--gc-sections` removes all variables.

The test also found a fault of Bald in both modes: an optional `__start_x` of an excluded section was the load address in a PIE or library, not null.

The first run found contradictions in GNU mode, too. Now there is none:

- Two absolute definitions with one value (`v=5` in both files), zero included, are no clash (`ClashesFor.twice`). The Lean linker links them in both modes, with the first one: if the strict choice of files fails,
  `resolve` allows several definitions of a name, provided that all of them are the same number (`Choosing.harmless`). LLD and Bald in its mode refuse the value zero.
- A program can need `__start_x` or `__stop_x` of a section that is not loaded. GNU ld, LLD and Bald give it the offset in the section, which no program can use. The claim leaves exactly this out: such a name lacks no
  definition (`Plan.idle`), so a linker may refuse the link, as the Lean linker does, or not.
- GNU ld exports a plain number (`v=5`, without a type and a size) with the type and size that the name has in another file: tentative storage, an earlier weak definition or a library. The Lean linker does the same.
  Bald does so only for tentative storage, and sometimes takes the size alone from a library. Nothing uses them for a number, so the claim allows both. LLD and Bald in its mode export the number as it is.
  The claim allows the same for every definition without a type or a size, and for the type of a weak one. None gets the type of an indirect function, since the loader would call it.
- A program and a library define the same name, one as a function and the other as data. The claim lets the file export the program's definition or not, if every library that has the name has it as the other kind and nothing else asks
  for the export: no `-E`, dynamic list or library that refers to the name (`exported` and `exportable` in [SystemLinkScan](../verification/SystemLinkScan.lean)). A symbol without a type is of neither kind. The reason: without the export the library keeps
  using its own function instead of landing in a variable of the program, and GNU ld decides by the order of the files. It does not export if the program's definition comes first or is tentative (COMMON), or if the library's has a version. Otherwise it does.
  That is from all 576 pairs of kinds, bindings and orders of one program and one library, linked with GNU ld 2.42. Bald does the same there. With three files it differs in two orders:
  function in a library, then COMMON, then a definition; and definition, then the name with a version in a library as a function and in another as data. There GNU ld leaves out an export that the claim asks for. LLD always exports, so for LLD the claim asks for it. The Lean linker leaves the export out in GNU mode.
- The Lean linker now drops a section with `SHF_LINK_ORDER` in spite of its `__start_x`, has no `__rel_iplt_start` on x86-64, and refuses names that GNU ld gives a useless
  value (`Fate.stray`): limits of a section that is not loaded or went away, and definitions in excluded sections.
- The Lean linker linked a second strong definition in a section that left with the one it describes (`SHF_LINK_ORDER`, 2026-12-30), and gave zero to a weak use of a name that only a dropped section defines.
  GNU ld, LLD and Bald refuse both. Bald missed the second definition if that section was in a COMDAT group of its own.

The short form of the claim refuses two definitions of a name even if they are the same number, so `Short.links` is about other links (`SystemLink.single`).

## What it does not say

- The rules in unwind records for PLT code, section headers and debug information. The last two have [a checker](link-debug-check.md) of their own.
- That a linker merges equal strings, or how much it relaxes.
- Links with `--icf`, a placement script or another machine. The system stages take them, and the comparison checks them.
  For scripts there is [a statement of its own](#with-a-linker-script), which no stage of Bald has to meet yet.
- **Too strict:** a 16-bit distance (`R_X86_64_PC16`) from 32768 to 65535, which GNU ld stores and code can read without a sign. The claim refuses the file, and the Lean linker the link
  ([what a repair takes](claim-stages.md#contents)).
- What stands in `System.beyond`, five kinds of links. Real commands hardly have four of them, which [the roadmap](lean-linker-roadmap.md#stream-129-the-limits-of-the-reference)
  explains. The others are links with a version script or dynamic list that has patterns in [`extern "C++"`](link-options.md#patterns-for-c-names). Some libraries have one.

**Archive boundary (Stream 119, `eacf22de2d`).** Suppose an archive has strong, weak and COMMON definitions of `f`, and other names pull in
the weak and COMMON members. With those members in that order, GNU ld 2.44 skips the strong one, while Bald in GNU mode and the GNU reference load it.
With the weak member first, then strong, then COMMON, only the GNU reference loads it. In the separate LLD controls all three skip the strong member.
The tests repeat both orders inside a group. `System.beyond` reports `overtaken` in both modes, so these examples are outside `AsksSystemFor`.
The duplicate refusal theorem concerns two strong definitions in the selected files. It does not prove the Rust archive search agrees with the reference.

## With a linker script

`Follows` in [SystemLinkMeaningScript](../verification/SystemLinkMeaningScript.lean) says what a link with `-T` has to do in GNU mode. The file is a run of the script: we go through the
statements with a location counter, as the manual of GNU ld describes it. `Course` has what the script leaves open: how large the linker's own tables and joined constants are, and where a
section goes that the script doesn't name. Then

- each output section starts at the address that the counter or the script gives, with the alignment of its contents, and the input sections that a description takes follow each other without gaps, in the
  order of the inputs as far as the command decides it, or sorted if the script asks for that. There can be a gap where the file has a table of the linker, or as long as the constants
  that the linker joined;
- each name that the program or the loader reads has the value of its expression, where names, sections and sizes have the values of the finished file;
- the data begins on another page than what comes before `DATA_SEGMENT_ALIGN`;
- each ASSERT holds, the file has the bytes of each data statement, and no input section is lost.

All conditions of `Means` hold too, except for what a script decides instead:

| Condition | With a script |
|---|---|
| names of the linker, section ranges | Only for names that the script doesn't assign, such as `_DYNAMIC`. A script can put `_end` anywhere |
| protection | What the program writes stays writable. Without `DATA_SEGMENT_RELRO_END`, GNU ld and Bald make no `PT_GNU_RELRO`, even with `-z relro` |
| pages | Two segments can share a page if it is the same one of the file and the second has all rights of the first, as with code right behind the headers |
| constructors | The loader finds all of them. The script decides the order |
| sections | GNU ld and Bald start a new segment for variables, but not if these begin on a page with something else, and not for constants behind them. So constants can be writable behind the first variable of a segment, or in all of it if there is something else on that variable's page |
| entry point | Without ENTRY, the program starts at `start` or the first code |
| program headers | A program can have nothing to load |
| unwinding | With `--gc-sections`, the records of the program can be missing if the script doesn't keep `.eh_frame` |
| startup relocations | A static PIE at a fixed address still applies its relocations itself, by the dynamic table |

Tentative definitions are where their description is, in any order. Constants that the linker joined are somewhere in the output section that takes them.

Beyond the original `Plain` fragment, the same replay checks the following.

- **MEMORY.** Each named region starts at its origin. An implicit address uses its aligned cursor, selected by name or the first matching attributes.
  An explicit address must still be at or after the cursor. The entire output, including holes, fits before or at the region limit.
  ORIGIN and LENGTH read the declarations even after the cursors have moved.
- **Load addresses.** AT(expr) supplies the physical address. AT>region takes that region's cursor and charges it for initialized bytes.
  The rules of [Script.Load](../verification/DynScriptLoad.lean) carry a previous load displacement or load region forward.
  LOADADDR and forward references see the resulting addresses in the finished run. Initialized load ranges cannot overlap once a load address is requested.
  For a region or load request the whole section must fit in a LOAD at precisely that displacement from its physical base.
- **PHDRS.** Rows match in order and number. Every nonempty output belongs to one named PT_LOAD, inheriting a missing tag.
  Its memory extent ends at the last member and its file extent at the last initialized member. The first member starts the segment unless
  FILEHDR or PHDRS requests leading headers (we check the form with both mapped from offset zero). FLAGS sets the permissions, otherwise members supply them.
  Segment AT fixes the physical base. Any separately checked section load coordinate must agree. PT_PHDR describes the mapped table and PT_GNU_STACK the stack.
- **Fills.** A trailer sets the initial pattern and FILL changes it. Each forward movement of dot inside the section and each input alignment restarts it.
  Hexadecimal literals keep their byte width, other expressions give four big-endian bytes. Every byte of such a gap must be in the file and match.
  NOBITS has no file padding. A fill with ambiguous payload boundaries, such as a merged input or a gap for a linker table, can fail the check.

`Supported` leaves out INSERT, NOLOAD, OVERLAY and other PHDRS kinds. The extended replay requires real fixed inputs for orphan sections and
does not handle zero-filled TLS in a bank. PHDRS requires distinct nonempty output names.
[The kernel example](../verification/SystemLinkMeaningScriptExample.lean) checks a complete ELF file and changes a region bound, permissions, physical address and fill byte one at a time.
`memory_scripts` in [the functional test](../verification/system_link_meaning.py) uses GNU ld with both kinds of AT and edits its files at the original input places.

The statement doesn't say where the linker's own tables are: they can
stand elsewhere than in the description that names them, such as `*(.got)`, since the loader finds them by the dynamic table. It says nothing about where a section goes that the script doesn't name: that can be anywhere, also in front of
the first statement. With `--orphan-handling=error` the linker has to refuse such a link, which this statement doesn't say either.

`system_link_meaning_random.py` has random scripts from seed 5,000,000 on, and from 6,000,000 on also with data statements, `DATA_SEGMENT_ALIGN` and constants behind the
data. It checks the files of GNU ld, Bald and the Lean linker. It also checks that a script with another address, order or gap refuses Bald's file, and that the script refuses files with a
gap inside of `.data`, with data on the page of the constants, with only writable segments, and with another number in a data statement.

The search finds one run and goes by section headers, so it refuses more than the statement. `--runs` of the checker therefore tries all runs of a small script. `other_runs` in
`system_link_meaning.py` shows with it that the statement itself refuses a file with a tentative definition or a joined constant in another section than the script says, or for which
only an invented empty section would meet an ASSERT.

## What is assumed

- `Snapshot` describes the file system: a link reads files that do not change meanwhile.
- `View` describes the loader and `Dynamic` its search for symbols. They follow glibc. The tests run the programs that are linked, but nothing proves
  anything about glibc or the kernel.
- The axioms of Lean (`propext`, `Classical.choice`, `Quot.sound`) and its compiler, for the programs.
- About Bald's Rust: [the list of stream 10](lean-linker-roadmap.md#stream-10-rust-equivalence).

## Why the reference meets it

In the older claim, the reference meets `Realizes` by its first case, "it is the file that the reference
makes". That proof is one step, and it says nothing about the quality of the other case. `audited` does: a file that passes `--audit` meets the second.

The claim has no such case. The reference checks its own file with `failures`, the program that decides the
conditions of `Means`, and returns an error if one fails (`emit`). So `reference_shows` holds without a proof about the writer, and
the tests show that the check passes. If it fails, that is a fault of the reference ("the output does not mean what the command says"), except
for inputs that no file can mean, such as two relocations for one instruction.

`reference_system_for` proves the three parts for every invocation. For refusal, `Plan.Scanned` rules out a use that nothing defines.
`Request.choose_single` rules out two strong definitions with GNU search. For lazy archives,
[`Lazy.run_single`](../verification/SystemLinkLazyTwice.lean) rules them out in either pass.
`ClashesFor.lazyTwice` tests for two definitions by permitting duplicates in the pass being inspected.
For a retry it requires the real, strict first pass to succeed and the library filter to shorten the input.
This keeps the first pass's choices when computing which libraries are needed.

With a script, `ran` in [SystemLinkMeaningOwn](../verification/SystemLinkMeaningOwn.lean) runs the same kind of check on our own file, and `ran_follows` says that `Follows` holds if it succeeds. The linker
does not refuse a link for it, since the statement leaves out some scripts.

## Which real links it is about

[The survey](../verification/link_reference_covered.py) links with real compilers and asks about each link whether it meets the conditions of `Asks` or `AsksSystemFor`,
and if not, which ones fail. [LinkReferenceCovered](../verification/LinkReferenceCovered.lean) proves that the answers about `Comparable` are those of the
statement, apart from `Passed`. [The program](../verification/LinkReferenceCoveredMain.lean) says at the top how it decides each condition.

The following counts predate the driver parameter. The survey now passes the recorded linker name to the checker.

| Links, on 2026-12-25 with GNU ld 2.42 | Covered | What the others have |
|---|--:|---|
| `gcc`, `clang` and `rustc`, small, all kinds of output, also with archives at the end | 760 of 760 | |
| `--larger`: programs that use much of the libraries of C, C++, Rust and Go | 127 of 127 | |
| `--dynamic`: programs and shared libraries with the options of six distributions, CMake, Meson, libtool and Cargo, and one option at a time | 674 of 720 | 23 C++ names in a version script, 4 LLD's rules, 19 an option or a combination that the claim leaves out |
| x86-64 products of 36 packages of Ubuntu 24.04, built from source by hand | 1,850 of 1,882 | 24 `--sort-section` (busybox), 4 C++ names in a version script (lua5.4), 4 `-r` (busybox) |
| Their configure checks | 5,211 of 5,211 | |

The packages were built with a stand-in for the linker that asked about each link and then ran GNU ld:
- **As a whole, with LTO as Ubuntu has it:** `bzip2`, `busybox`, `coreutils`, `expat`, `file`, `fmtlib`, `hello`, `lua5.4`, `sqlite3`, `xz-utils`, `zlib`.
- **As a whole, without LTO:** `bash`, `capnproto`, `curl`, `git`, `gmp`, `googletest`, `htop`, `jq`, `less`, `leveldb`, `libjsoncpp`, `libpng1.6`, `libxml2`, `ncurses`,
  `ninja-build`, `openssl`, `pcre2`, `perl`, `re2`, `readline`, `snappy`, `tinyxml2`, `tmux`.
- **In part, without LTO:** `binutils` and `python3.12`, which took too long.

Another 215 links are for 32-bit programs, which the claim isn't about. `busybox` and `lua5.4` were also built with the Lean linker in the place of GNU ld, without LTO. `busybox` runs, and
Debian's check of the symbols of `lua5.4` passes.

The checks run the first and the third. They fail for a link that is outside for a new reason, and if fewer than all, or than 90%, are covered. `KNOWN` in the script lists the reasons
that we know, in the order in which removing them would help:

1. **Patterns for C++ names** in a version script. The reference [links them](link-options.md#patterns-for-c-names), but nothing is proved about the text for a C++ name.
2. **Options**: `--sort-section`, `--package-metadata`, `-z common-page-size`, `-z cet-report`, `-z noseparate-code`, `--copy-dt-needed-entries`, `--retain-symbols-file` and `-Ttext`.
   No package above used any of them but the first.
3. `-flto` without machine code beside it, and `--no-dynamic-linker` with a shared library, which the reference refuses.

No link was outside because of its contents, that is the other conditions of `System.beyond`, or those of `Comparable`.

## Checking a file

```sh
cd verification
python3 ../scripts/compile-lean.py --deps --exe SystemLinkMeaningMain --exe LinkReferenceLinker --exe LinkReferenceCoveredMain LinkReferenceSystemEquivalence
"$LEAN_PATH/SystemLinkMeaningMain" FILE... -- LINKER-ARGUMENTS
"$LEAN_PATH/LinkReferenceCoveredMain" --driver bald LINKER-ARGUMENTS
"$LEAN_PATH/SystemLinkMeaningMain" FILE... -- --driver ld.lld LINKER-ARGUMENTS
python3 system_link_meaning.py "$LEAN_PATH/SystemLinkMeaningMain" --bald ../target/debug/bald-elf
python3 system_link_meaning_random.py "$LEAN_PATH/SystemLinkMeaningMain" --linker "$LEAN_PATH/LinkReferenceLinker" --bald ../target/debug/bald-elf
python3 link_reference_covered.py "$LEAN_PATH/LinkReferenceCoveredMain" # also with --dynamic or --larger
```

Omit `--driver NAME` for the original GNU interface. [The mode tests](../verification/system_link_modes.py)
check the archive of `LinkArchiveFiles` and a shared object against the stages and `Means`. They change a call displacement and require the checker to notice.

The checker prints `means`, `differs` with the conditions that fail, or `unknown` if it finds no places for the sections. The search for places is
[SystemLinkCompare](system-link.md#comparing-other-linkers). It need not be trusted, since `Means` only asks whether places exist
(`means_of_failures`). It can be stricter than the statement. If it finds no places at which the file is right, the checker takes those of the linker's own map from `FILE.parts`, if there is one
([SystemLinkMeaningMap](../verification/SystemLinkMeaningMap.lean), `parts` in [the test](../verification/system_link_meaning.py)).
`differs` with `unusual` means that the file is right, but breaks a [condition](../verification/ShortConditions.lean) of the proof about the
[short description](short-program.md#the-output-file). No file here does. `outside`, with exit status 3, means that `System.beyond` leaves the link out.

Results on 2026-12-24:

- **Eight programs in every kind of output**, and three more in some kinds, one of them in the large code model, with GNU ld 2.42, LLD, Bald in both modes and the reference, from `gcc` and `clang` commands: 474 files, all right
  except for the last fault of GNU ld below.
  All linkers refuse the only case without a file, `.preinit_array` in a shared object.
- **Named damage** to each of these files, up to 28 kinds, such as a changed entry point, constructor count, symbol version, hash table,
  record in `.eh_frame_hdr`, relocation, RELRO segment, another copy of a string, or a variable in place of a GOT word. The statement refuses all of them at
  the places of the good file, so not only the search does. For these, no other condition refuses the file: writable constants, a relocation that writes to
  read-only memory, a relocation that the startup code doesn't know, a PLT entry that ends in data or jumps through a variable of the program, program headers
  that aren't where startup code looks for them, no end of the registered unwind records or one outside of memory, and a row of `.eh_frame_hdr` that leads from
  PLT code to a wrong place. All but the first and the last crash when they run, and the last only matters to code that unwinds from a PLT entry. The same
  holds for these, which were not all run: a variable that the program can write under RELRO, a copied variable with less alignment than in its library,
  a LOAD segment whose stated alignment glibc refuses, a library with fixed thread offsets that doesn't say so, and an addend for a jump slot,
  which musl adds and glibc ignores.
- **Random flips**: 200 single bits in each of 15 files, compared with the older [comparison](system-link.md#comparing-other-linkers). Where they
  differ, the statement refuses a relocation without a symbol that names one, and accepts damage to the rules in unwind records of PLT code and to section headers.
- **Random links** of objects, archives and libraries with a few names, in all kinds, half of them with less common options such as `--wrap`, `--defsym`,
  `--dynamic-list`, `--gc-keep-exported` and linker scripts like that of glibc. Each file of the reference and of Bald is right. A tenth of the
  links that the reference accepts are outside. The others were refused by all or by the reference, almost always for an undefined or repeated name.
- **GNU ld 2.42 is wrong in six cases**, which the test knows. In each one the files of Bald and the reference are right:
  - With `-static-pie --export-dynamic`, it leaves thread offsets for a loader that does not run. A small C program linked that way crashes.
  - `--defsym g=v+8` in a shared object exports `g` with SHN_ABS, so the loader doesn't add the load address, and a data word
    that names `g` has no relocation. Programs that use `g` crash.
  - With `--gc-sections`, it doesn't export a tentative definition if a library before it has the name too.
  - It can keep a PLT entry for `__tls_get_addr` that nothing uses, and the program then needs a definition.
  - With late binding, it can leave an empty relocation in the table for the PLT. glibc doesn't start the program ("unexpected PLT reloc type 0x00"). Seeds 73 and 614 have one.
  - In a PIE, an indirect function of the program has one address in data and another in code. A program that compares the two sees a difference.

Checking its own file takes a third of the reference's time for a static C program, and about a sixth for a static C++ program or a Rust `dylib` with the
whole standard library. Compiled as in CI (`--opt 1`), and with this check, the reference needs 0.1 seconds of processor time for a small dynamic C
program, 0.6 for a static one, and 1.8 for a static C++ program.
