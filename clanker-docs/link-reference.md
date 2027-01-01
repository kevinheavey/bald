# A linker in Lean

The reference linker turns ELF objects, archives, shared libraries and
linker scripts into an executable or shared object. It builds the file
from scratch. No other linker, output file or placement witness
participates.

This document covers the command and static x86-64 output. For the rest, see

* [system links](system-link.md) for dynamic executables, shared objects,
  static PIEs and static programs with a C library, including ordinary
  `gcc`, `g++` and `rustc` programs, on x86-64, AArch64, RV64, LoongArch64
  and PowerPC64 ELFv2
* [x86-64 PIC](link-pic.md) for GOTPCREL and relaxation in static output
* [dynamic ELF output](link-dynamic.md), [thread-local storage](link-tls.md) and [unwinding](link-unwind.md)
  for the details of glibc and of other linkers, with their tests
* [instruction relocations and audits](link-arch.md) for freestanding static AArch64, RV64,
  LoongArch64 and PowerPC64 ELFv2
* [debug information, symbol tables and output options](link-output.md)
* [what a correct program is, in short](short-program.md)
* [the roadmap](lean-linker-roadmap.md) for what is missing

## The command

[LinkReferenceLinker](../verification/LinkReferenceLinker.lean) takes the
arguments GNU ld takes, so a compiler driver can run it.

```sh
export LEAN_PATH=$(mktemp -d)
(cd verification && python3 ../scripts/compile-lean.py --deps --exe LinkReferenceLinker)
mkdir -p tools
printf '#!/bin/sh\nexec "%s" "$@"\n' "$LEAN_PATH/LinkReferenceLinker" > tools/ld
chmod +x tools/ld
gcc -B$PWD/tools main.c functions.c -o program
```

Ordinary dynamic, static PIE and static programs work.

`-static`, `-static-pie`, `-pie` and `-shared` select the output kind,
as does a PIE with `--no-dynamic-linker`. Without one, `--dynamic-linker`
makes a dynamic executable at a fixed address, and otherwise the output is a
static executable. `-static` ignores `--dynamic-linker`, which some drivers
always pass. The output file is replaced when the link succeeds, so
a failed link or a running program keeps the old one.

[LinkReferenceOptions](../verification/LinkReferenceOptions.lean) has the
only option parser. Each option belongs to one of these groups:

* Applied. It changes the job, and the link respects it.
* Refused for some output kinds. The parser records every option
  it saw. A producer that would have to ignore one stops with
  "`--relax-gp` is not supported for a dynamic PIE".
* Inert. It affects speed, diagnostics or something this linker always
  does. Examples are `--threads`, `-O1`, `--sort-common`, `-z noexecstack`
  and `-plugin`. Compilers pass the LTO plugin on every link, but slim LTO
  objects and LLVM bitcode are rejected when read.

Any other option is an error, printed with the usage line. The
[option list](link-options.md) has the group of every option Bald knows, and
[output options](link-output.md) describes debug information, symbol tables,
build IDs, `-r` and `--icf`.
[The driver test](../verification/link_reference_driver.py) builds ordinary
C, C++ and Rust programs through `gcc`, `g++`, `clang` and `rustc`, and compares
their behavior with GNU ld's. It also links freestanding programs of every kind
and compares them with GNU ld, LLD and Bald.

```sh
python3 verification/link_reference_driver.py "$LEAN_PATH/LinkReferenceLinker" --bald target/debug/bald-elf
```

`LinkReferenceMain` is an older front end with the same parser and the same
static stages. It refuses to overwrite a file, and adds the modes that check
images from other linkers. New tests should use
`LinkReferenceLinker` and [`LinkReferenceCompare`](system-link.md#comparing-other-linkers). If a test needs
an audit, it can take the path of `LinkReferenceMain` and link with `static_link` from
[the helpers](../verification/link_reference_tools.py).

## From inputs to output

A link is one [Job](../verification/LinkReferenceJob.lean): output kind,
machine, ordered inputs and options. It passes through six stages.

| Stage | What happens | Freestanding static executable | Other output |
| --- | --- | --- | --- |
| Read | Expand response files, find `-l` names, open scripts, groups and archives | [Reader](../verification/LinkReferenceReader.lean) | [System](../verification/LinkReferenceSystem.lean) |
| Select | Extract archive members, choose COMDAT groups and needed libraries, bind names | `Sequence.lower` | [Resolve](../verification/SystemLinkResolve.lean) |
| Collect | Keep what the roots reach with `--gc-sections` | `LinkObjects.reachable` | [Live](../verification/SystemLinkLive.lean) |
| Place | Pack sections and generated tables, assign addresses | [Script](../verification/LinkReferenceScript.lean), with or without a user script | [Scan](../verification/SystemLinkScan.lean), [Layout](../verification/SystemLinkLayout.lean), [Image](../verification/SystemLinkImage.lean) |
| Relocate | Compute each field at its final address | [Entities](../verification/LinkReferenceEntityLink.lean), [PIC](link-pic.md) | [Reloc](../verification/SystemLinkReloc.lean) |
| Write | Emit the file and reopen it to check the planned contents | [LinkDelta](link-history.md#incremental-elf-writes-in-lean) | [Write](../verification/SystemLinkWrite.lean), [Audit](../verification/SystemLinkAudit.lean) |

[StaticLink](../verification/LinkReferenceStaticLink.lean) and
[System](../verification/LinkReferenceSystem.lean) run these stages. Checks of an existing
file live in [StaticAudit](../verification/LinkReferenceStaticAudit.lean) and
the [comparison](system-link.md#comparing-other-linkers). They import the
producers and not the other way round. A placement script can depend on
sizes another linker chose, so the static stages take a `View` of the sizes
to measure. The default measures the link itself.

A last [output stage](link-output.md) adds the symbol table, debug information and
other parts of the file that no loader reads.

[Command](../verification/LinkReferenceCommand.lean) puts the stages together.
Only the read stage touches files, through the
[Disk](../verification/CoreLinkDisk.lean) interface. The command runs it
in `IO`. In a `Snapshot` of files the same code is a pure function from
arguments to output bytes. Only `--build-id=uuid` also needs random bytes.

## Equivalence with Bald

[Equivalent](../verification/LinkReferenceEquivalence.lean) is the claim
that Bald and the reference make the same program out of the same command.
It runs from the arguments and input files to the output file. For every
static x86-64 link with the default layout it says three things about Bald
in GNU mode (run as `ld` or with a leading `--flavor ld.bfd`):

* `accepts`: Bald links what the reference links.
* `refuses`: Bald refuses [inputs that contradict each other](../verification/LinkReferenceBroken.lean),
  such as two definitions of a name or a live use of a name without one.
  Links in which a section with `SHF_LINK_ORDER` describes a dropped one are left out of the second part.
* `agrees`: each output *realizes* the request. At some placement, a loader
  finds every live section in memory with its relocations resolved to the
  prescribed definitions, zeros in BSS, the right permissions and the
  requested entry point. [Links with thread-local storage or unwind records](../verification/LinkReferenceFramePool.lean)
  also supply the TLS block and, with `--eh-frame-hdr`, one index entry for each function.

This covers freestanding static programs only. [The claim about a whole link](link-claim.md) covers these and all
other kinds of output, in shorter words. This one stays as an intermediate form of the finished proofs.

The first version asked for more, and Bald, GNU ld and LLD all broke it:

* Acceptance cannot be equal. The reference refuses some working programs, for
  example without an entry point. Bald can also refuse where the reference
  succeeds, if a 16-bit field reaches its target only in the reference's order of
  sections, or if a program with an unwind index or unwind records may take 2 GiB or more with padding (`Wide`, a case of `Crowded`).
  It also refuses uses past the end of a mergeable section and
  merged strings next to gigabytes of other data. LLD refuses writable ones and
  strings without a terminator, too (`Unmergeable`).
* The reference ignores faults in tables that it does not need, and Bald refuses them
  ([Damaged](../verification/LinkReferenceEquivalence.lean), with one reason for each case in
  [Malformed](../verification/LinkReferenceMalformed.lean)). Examples are a table of names that does not
  start and end with a zero byte, two relocation tables for one section, or a slim LTO object of GCC.
* With `--gc-sections`, GNU ld and Bald also keep what the relocations of an unloaded
  note or `SHF_GNU_RETAIN` section refer to, `_init` and `_fini`, and the names under `KEEP` in GNU ld's script,
  such as `.jcr`. The reference drops these unless something else needs them, so it links a
  program where such a section uses an undefined name, and the others refuse it
  ([Strands](../verification/LinkReferenceSpared.lean),
  [test](../verification/link_reference_spared.py)).
* Linkers disagree about the exact value of `_end`, `__bss_start` and similar
  names. [Named](../verification/LinkReferenceNamed.lean) says what each name
  is for, and any value that serves the purpose will do. For example,
  `__bss_start` lies between the initialized and the zero-filled data.
* Only GNU ld and the reference define `__etext`, so `Asks` leaves out its users.
  It also leaves out `--icf`, where each linker picks its own folds, and options
  that only one of the two knows (`unshared`).
* GNU ld and Bald pool a mergeable section `x` also between `__start_x` and `__stop_x`,
  so the range is shorter than in the reference. `Asks` leaves such names out (`Unpooled`).
* Without `--eh-frame-hdr`, no program header leads to the unwind records. The
  other linkers still join equal headers of the records, so already two ordinary
  C files broke the claim. A layout can now leave the records out
  (`Named.unframed`) if no code or data refers to them (`Unread`).
* Unused strings of a mergeable section can move, too. The reference divides
  a section only if every entry is used.
* Bald and LLD store zero-filled sections in the file if an output section
  also has initialized data (`Named.store`).
* Bald's LLD mode is a different command language. An archive supplies
  later files too, so `a.a main.o b.a` can take a name from `a.a` where GNU ld
  and the reference take it from `b.a`. The members of one search also compete
  in archive order there, not in the order of loading. The claim is therefore
  about GNU mode. On 2026-12-23, 809 random links with archives, groups, weak
  definitions, COMMON and COMDAT groups selected the same files and
  definitions in GNU mode as in the reference.
* In GNU mode Bald goes back to an archive that GNU ld has already searched
  (`x.a main.o`, where `main.o` needs a name from `x.a`). That is
  [deliberate](compatibility.md), but the reference leaves the name undefined. `Asks` leaves
  out commands in which a selected file strongly needs a name that only an
  unselected file or member defines (`Passed`). On 2026-12-23, 1,600 random
  links with weak and COMDAT copies of six names, archives and groups gave the same winners
  in Bald and GNU ld, or were refused by GNU ld for this reason alone.
* A strong definition of `f` in an archive can come behind a weak one and before a COMMON one, in members that other
  names load. GNU ld skips the strong one, because `f` was defined when it passed, and so does Bald. The reference
  keeps no such record and loads it. It also searches an archive again where GNU ld does not
  ([stream 115](lean-linker-roadmap.md)). `Asks` leaves out links that select all three kinds (`Overtaken`). Whether to
  follow GNU ld in both is deferred until after the main proof. On 2026-12-24, 30 of about 8,700 random links with many such names
  loaded different members in the reference, Bald and GNU ld, and all 30 were of this kind.
* Nested groups are left out (`Flat`). Bald joins a group to the one around it, both
  on the command line and in a library script.
* Sections of one [output section](../verification/LinkReferenceNamed.lean), such as
  `.gcc_except_table.a` and `.gcc_except_table.b`, share its permissions, so read-only data can
  become writable (`Named.join`). The first version joined only equal names, and the audit still does:
  it rejects such files from GNU ld and Bald with "load permissions".
* Sections of one name can also have different output sections (`Named.together`). From read-only notes, code and
  writable zero-filled data, all called `foo`, GNU ld 2.44 and Bald in GNU mode make three output sections with
  their own permissions. LLD and Bald in LLD mode make one that is writable and executable. Only
  the sections that GNU ld's script lists, such as `.data`, take inputs of any type. Zeros can be stored
  in the file only there (`Mixes`), which stage 83 has to prove for its choice.
* `Asks` leaves out inputs of one output section that do not agree (`Separate`): writable with
  executable, thread-local with other data, and data in `.init`. Thread-local data in `.bss` is left out too: COMMON symbols
  go there, and only GNU ld accepts both together. It also leaves out two inputs that the
  reference links in another way. An empty section can add a flag, so an empty writable `.foo`
  makes other data in `.foo` writable. With `--gc-sections` GNU ld and Bald also keep some sections that the reference
  drops, for example what `.jcr` refers to. A writable `.foo` among them does the same. So with that option, inputs of one output
  section must have the same permissions. The reference aligns constructor sections to 8 bytes, the
  others only as far as the input asks.
* GNU ld and Bald break ties between constructor priorities by section name, so
  `.init_array.00101` from GCC comes before `.init_array.101` from Clang in any input order.
  With a suffix that is no number, such as `.init_array.1a`, the comparison has
  cycles, and `.init_array.10` can come before `.init_array.2`. `Order.Arrays` says nothing
  about either case.

It also asked for too little: any [order](../verification/LinkReferenceOrder.lean)
of constructors and `.init` fragments met it. Now the files that the
command names itself keep their order. Linkers place the members that they
load from archives differently, so those are free. The audit checks the order while
it locates the sections, but no theorem says so yet.

The file may also hold what the output stage adds, as long as the loaded part
only changes in the build ID and the place of the section directory (`Extends`).
A static link names its input sections with extra local symbols for that
stage, so the request in the statement includes them.

Layouts can differ, so equal bytes are not required. The statement is not
proved for Bald. [Stream 10](lean-linker-roadmap.md#stream-10-rust-equivalence)
does that. `reference_equivalent` proves it for the reference itself, which
shows that the statement can be satisfied. That proof is one step, because `Realizes` accepts the file
that the reference makes. `audited` proves that a file which
passes `--audit` realizes its request, given that order, so the tests against
other linkers check the same property on each input.

### The stages of Bald

[BaldStages.lean](../verification/aeneas/BaldStages.lean) splits `Equivalent`
into one claim for each stage of a static x86-64 link. `Stages` has a function for
each stage and `Stages.link` runs them in order. [join](../verification/aeneas/BaldJoin.lean)
proves that the link is `Equivalent` if every claim holds and no two names in
its inputs share a length and a hash (`Clear`, which also asks that every object is `Unmarked` and smaller than 4 GiB, and that the files and the command have a size that Linux and the memory allow, `Sized`). Bald compares the 64-bit hash of a name, with
random keys for each link, and never the name itself. Streams
[79 to 90](lean-linker-roadmap.md#stages-of-a-fresh-link) prove the claims.

This is the older claim, for freestanding links. Today's is [the one claim](link-claim.md), whose join (`driver_system`) uses none of the theorems here that
are marked "no example yet": nothing shows that their hypotheses hold together.

[driver_equivalent](../verification/aeneas/BaldDriver.lean) (no example yet) replaces `Stages.link` by Bald's own driver, which
mixes the stages. [The driver](aeneas.md#the-elf-driver) gives the same result on every route.

| Stream | Claim | What it says |
| --- | --- | --- |
| 79 | `ParseClaim` | `Reads`: both parsers see the same sections, symbols, names and relocations. The origin of the file is kept |
| 80 | `ExtractClaim` | `SameFiles`: both load the same objects. `Moved`: the numbers of sections and symbols in the reference's copy, and what stays the same. `Ranked`: the load ranks are right where they can decide a winner |
| 81 | `BindClaim` | `Bound`: each name has the same definition and the same COMDAT groups lose, except for definitions that the program cannot contain. Two definitions of a name are refused |
| 82 | `LiveClaim` | `Live`: Bald keeps what the reference keeps, and otherwise only what GNU ld keeps too |
| 83 | `ArrangeClaim.whole` | `Arranged`: each part has room of its own in an output section, in the right order |
| 84 | `ArrangeClaim.entries` | `Merged`: each entry of a divided section has its bytes in a pool |
| 85 | `AssignClaim` | `Addressed`: segments that a loader accepts, and symbols at their definitions |
| 86 | `ScanClaim` | A missing definition is refused, and the scan accepts what the reference links |
| 87 | `ApplyClaim` | `Applied`: each field has its final value |
| 88 | `UnwindClaim` | `Unwound`: the index leads from each function to its record |
| 89 | `HeaderClaim` | `Headed`: the headers describe the layout, and the last stage only `Extends` it |
| 90 | `ArgumentsClaim` | `Arguments`: the same files and options |

[Part of 90](aeneas.md#command-lines-of-an-ordinary-elf-link) is proved: `CommandComplete.arguments_claim` is the claim for the parser, and for a driver
whose search for libraries and reader of scripts keep `CommandClaim.Driver`, which nobody has proved about Bald's.
89 [is proved](aeneas.md#headers-of-an-ordinary-elf-file) from facts about the layout.
Of 79, [object_file_relocations](../verification/aeneas/ReaderFile.lean) proves `Reads` for Bald's parser,
with [an assumption about converted images](#reading-objects).
For 86, the scan of one section's relocations [is proved](aeneas.md#small-crates-from-one-catalog).

Most claims have a `sound` half and a `complete` half, which says that the stage succeeds if
the reference links the command. 83 and 84 share the function `arrange`, so they share `complete`.

* The elements are the translated Rust types of the catalog entry
  `output-apply-types`. To add a proof, let its entry `use` that one,
  so that both speak about the same types. `Resolution` and `SectionLayout` do not
  translate, so `Binding` and `Sections` hold only the fields that a claim mentions.
* Rust passes on more than these records, for example the write plan for merged strings. A stage
  can compute the rest again from the inputs, so each claim also assumes that its inputs are
  the results of the earlier stages.
* Later stages also need `Scanned`: each live field has a target, and thread-local fields lie inside
  their parts. This is no claim about Bald, since the reference checks it while it selects the program.
  [LinkReferenceTargets.lean](../verification/LinkReferenceTargets.lean) proves it for every program that
  the reference can select, whatever values the linker gives to names such as `_end`.
* The reference chooses names such as `_end` several times, with different
  options. Claims 81 and 82 hold for every choice in `Offers`.
* The writers fill separate zones of one buffer. A claim about contents holds for
  every later buffer with the same bytes in the zone, so 87 to 89 do not depend on each other.
* `Plan` names the choices of a layout: joined permissions, stored zeros,
  entries and shared bytes. Bald does not compute it. The proofs of 83 and 84 have to find it.

The claims were compared with the Rust code by hand and are not tested on links. Some first
versions were wrong, and the same cases can come up in the proofs:

* The reference accepts undefined names in dead code. If Bald keeps such code, it refuses the
  link. The first claim 82 said that this cannot happen, and claim 86 now allows it (`Strands`).
* The parser of neither program requires locals to come first. The reference checks it later.
* The reference defines `__start_x` as zero if no section `x` is live, while Bald leaves the
  name undefined or gives it an address. Claims about values are only about names that live fields use.
* Bald reserves GOT entries that no field of the reference uses, for relocations in sections that only Bald keeps.
* Three facts about an object were too strong. Bald replaces a section alignment that is not a power
  of two with its lowest set bit, and turns large COMMON symbols into ordinary ones. It also reads CREL
  tables, which the reference first expands into RELA records, so `Reads` compares the rows after that.
* GNU ld's default script assigns `_end`, `_edata` and `__bss_start` even if an input defines them, and so does Bald
  in GNU mode. LLD keeps the input's definition. The system stages follow the linkers, and take the freestanding
  links in which an input defines one of them. `Asks` leaves such links out (`Unassigned`).
* An archive member can define a name only in a section that the program does not get, for example in a COMDAT group that lost. If
  it is one of the linker's own names, GNU ld, LLD and Bald have loaded the member by then, define the name themselves and accept the link. The reference
  never loads the member if it has the name already, so it refuses the link. `Asks` leaves such links out
  (`Lasting`, [example](claim-stages.md#freestanding-links)).
* The last of several `--defsym` for one name counts in both linkers and in Bald. So it does in the reference
  (`StaticLink.lasting`), and `Asks.once` says that a static request has one value for each name.
* Bald defines `.startof.X` and `.sizeof.X` itself, as GNU ld does. `Broken.Reserved` did not allow these names.
* Equal weak definitions and COMDAT groups go to the file that was loaded first. The set of
  loaded files does not decide that, so extraction also has to give their order.
* Bald ignores a definition in an `SHF_EXCLUDE` section, and drops an associated section
  (`SHF_LINK_ORDER`) with its owner. The reference counts both as definitions and refuses the link if live
  code needs one (`Unplaced`). Bald can then take a weak definition from another file, so claim 81 says which
  (`Passes`).
* Until this was proved, Bald kept an associated section that comes before its owner in the file if the owner was itself
  associated with a section of a group that lost. GNU ld drops both, and LLD refuses such a link. Bald now drops both.
* `Spared.Lost` left out an associated section whose owner is no part of the reference's program, such as an empty note.
  The reference refuses to keep one, so these count as lost.
* An edit of the reference could make an associated section independent if its owner is a table of relocations. It now refuses that.
* Bald accepts two absolute definitions of a name with the same value, as GNU ld does. The
  reference refuses them.
* GNU ld leaves the `.ctors` of a file named `crtbegin.o` or `crtend.o` out of `.init_array`, and so does Bald.
  The claim does not see file names, so it is still wrong for such a file.
* `Reads` compared section names even for a file without a table of them. The reference then takes the
  null section for the table, so the names could be any bytes of a file with 0xff00 sections or more.
* Every writer can write behind the loaded part, for example debug information.
* `Merged` allowed a plan without entries, for which 83 cannot give a place to a merged section.
  It now says that every section with a table is divided (`tabled`).
* `Scanned` left out the fields of thread-local data. `Crowded` and 84 need them.
* `Addressed` said nothing about the output sections for unwind records and their index, so nothing placed them in
  loads (`Framed`). `UnwindClaim.complete` promised to write distances of 32 bits in a program of any size (`Wide`).
  It did so for a link without an index, too. The reference then leaves the records out, while Bald and GNU ld keep them and
  refuse a program where one cannot reach its code.
* `HeaderClaim` said nothing about the old contents of the note for a build ID. Bald writes only the header of
  the note, so the ID is zero at first because the file is new (`Blank`).
* 89 compares the note with the one that the reference links, but no claim said what is in that object.
  `SameFiles.identity` says it now, for 80. `Merged.fresh` says that no new entry has the number of the note.
  [Asks.note](../verification/LinkReferenceNoted.lean) proves that the note is the last file of the request and
  that the reference selects it. For that the reference checks its request again after the planning stages
  (`Target.noted`), and it refuses `--build-id` if the command has no object.
* The claims gave a section the same number in Bald's file and in the reference's. The reference first edits objects with
  `.comment` or debug information, and writes their relocation tables last. In a small GCC object `.rodata.str1.1`
  moves from 6 to 5. `Match.place` is the new number now. `Bound.groups` speaks only about sections with a part, since
  relocation tables have no number of their own.
* A symbol had the same number or one more. But each part with debug information gets a marker behind the local symbols, so the global ones move
  further. `Match.symbol` is the new number.
* [Moved](../verification/LinkMoved.lean) says what an edit keeps. Its `kept` leaves out the contents of groups, which list section numbers (see `Regrouped`),
  of `.eh_frame`, whose repeated CIEs are merged, and of code with relocations, where TLS accesses get shorter. Each edit of the
  reference checks this on its own result, so [prepared_moved](../verification/LinkReferenceMoved.lean) proves it for all of them. A test there runs the check on a
  GCC object, and it passed for 2,240 objects of glibc and of C++ programs. A link takes 1% longer, and about 3% more with `Followed` below.
  With `--wrap` a reference gets another name, and if the file has an entry with that name already, one entry stands for both. `Moved.symbols` has a case for these names
  only, and [LinkMovedNames](../verification/LinkMovedNames.lean) finds the new numbers by name. For all other links `Moved` says that the global symbols
  stay the same ones, in the same order and with their names, but a name without a version can get one, and a version can become the default (`Renames`). COMDAT groups keep their signatures and members too.
  [Followed](../verification/LinkFollowed.lean) adds, for links without `--wrap`, what section GC follows: loaded sections use the same symbols as before,
  apart from those that a shorter TLS access does not need, and `SHF_LINK_ORDER` leads to the same section.
* `Moved` does not say that a table keeps its single relocations. [Rows](../verification/LinkMovedRows.lean) does, for loaded sections other than `.eh_frame`:
  each has the same relocations in the same order, with their places, types and addends, and code has the same bytes. The finishing stage without `--wrap`, the
  expansion of packed tables and the renaming of versioned symbols check it, and [lower_rows](../verification/LinkTlsRows.lean) says what the TLS stage does. None of 14,613
  objects of glibc, musl, GCC, LLVM, Rust and Bald failed the check, which took a tenth of the time to prepare them.
* `Live.kept` asked Bald to keep a section with `SHF_LINK_ORDER` that the reference keeps although it dropped the section that this one describes. No linker does.
  It now holds for sections whose owner is in the output (`Owned`), which the layout of the reference demands anyway:
  [owned_of_select](../verification/aeneas/LiveTables.lean).
* `Broken.Missing` asked Bald to refuse a link if only such a section uses a name that nothing defines. GNU ld and Bald link it, since the section goes
  with the one that it describes ([test](../crates/bald/tests/elf_gc_icf_merging/link_order_owner_selection.rs)). It now asks for `Owned`, too.
* `Broken.Missing` also asked Bald to refuse a link that only uses a weak thread-local variable without a definition (`mov %fs:w@tpoff,%eax`). The reference refuses it, but
  GNU ld, LLD and Bald take zero. And it covered local symbols of dropped sections, which GNU ld and Bald leave alone in `.gcc_except_table`.
  Now some object must need the name, or the object that uses it has a strong definition of it in a dropped section.
* `Live.extra` allowed Bald to keep more than the reference only for unwind records, markers and debug information. A shorter TLS access no longer calls `__tls_get_addr`,
  and the reference, which edits the accesses first, then drops this function if nothing else calls it. Bald and GNU ld decide on the
  relocations as written and keep it. `Spared.Next` allows this now. It also follows the files' own sections, so it sees empty sections, which are no part of the program.
* `Broken.Contradicts` let the linker define names that the inputs define, such as `_start`. With `--gc-sections` no code was live then, so `refuses` left out
  links with a live use of a name that nothing defines. Now the linker only defines names without a definition in the program (`Broken.Free`).
  A lost section does not count: Bald drops one with `SHF_LINK_ORDER` if the group of its owner lost, and can then define the name itself.
  [LinkRefused](../verification/LinkRefused.lean) shows it for one object file whose `_start` calls a missing function.
  GNU ld and Bald also assign `_end`, `_edata` and `__bss_start` over a definition of an input, but `Asks` leaves such links out.
* `Named.Resolves` let `__start_x` stand for any sections, and the names of the first round could change which files take part. Both are now conditions. The
  reference checks the second, and `Placed` demands the first.
* An input can have a table for stack traces, `.sframe`. The system stages now join these tables, as GNU ld and Bald do, and leave out functions that section GC drops.
  Freestanding static programs with such a table take the system stages, too. With section GC, GNU ld 2.42 and 2.44 drop the whole table, which the claim allows.
  The stages for other processors copy the tables like data, so the claims about these are not about links with such a table (`Separate.traces`), and not
  about sections such as `.eh_frame.x`, which Bald also reads as unwind records.
* The reference refuses a section in two groups, unwind records in a group or with a follower, and symbols, `SHF_LINK_ORDER` or sections
  read by section GC that lead to a table of relocations, symbols or names. No object of glibc or libstdc++ has any.
* `ArrangeClaim.entries` asked for `Merged` even if a field uses an address outside of a merged section, such as `.quad .rodata.str1.1+100` with
  8 bytes of strings. No plan with divided sections gives it a meaning. The reference and GNU ld link this, GNU ld with a message. Bald
  refuses it, but only when it applies relocations. These links are now a case of their own (`Strays`, `ArrangeClaim.strays`).
* The reference kept the first of two entries that `--wrap` joins. If that was a weak reference and the other a strong one, it put 0 in place of a missing
  function, where GNU ld, LLD and Bald report an error. It also ignored the stricter visibility. Now a strong reference wins and the stricter visibility holds, except that in LLD
  a renamed reference has no visibility of its own.
* The reference padded the note for an ID such as `0xabcd` to a multiple of four bytes, so 83 could not give it
  room in Bald's section. Bald, GNU ld and LLD do not pad it, and now the reference does not either. A static
  link with such an ID uses the stages of `SystemLink`, so the claims are not about it.
* An input can have a loaded section `.note.bald.build-id`, the name under which the reference links its own note.
  The ID went over the input's note. The reference's note now has a longer name than any of these, and in Bald's
  file only `.note.gnu.build-id` counts. If a script joins notes, the last one with an ID of zeros is the linker's.

[merged_of_tables](../verification/aeneas/BaldStageEntries.lean) (no example yet) proves `Merged` for every target
from one assumption. `MergeTables` says what Bald's tables contain: rows that cut each merged section
into its strings or constants, equal places only for equal bytes, and room in the output section.
Strings that share an output section with writable data become writable, as with GNU ld.
[merged_of_computed](../verification/aeneas/MergeStage.lean) gets it from [the proofs about the code](aeneas.md#merged-strings-and-constants)
and a list of what the callers of that code have to do, which is still assumed.
[sited](../verification/aeneas/BaldStageSited.lean) proves that the parts of a target keep the form in which the
reference reads them, for ordinary links and for those with a runtime.
[part_bytes](../verification/aeneas/BaldStageBytes.lean) (no example yet) proves that a part without relocations has the bytes, flags
and entry size of the section that Bald reads, if both read the same file and the section is not compressed.

### Live sections

Claim 82 is not proved yet. [live_sound](../verification/aeneas/LiveJoin.lean) (no example yet) derives it from facts
about the tables of section GC (`Marking`): which roots and edges they hold at least and at most, and what the sweep drops. It holds
whatever names the reference defines itself, but leaves out some links (`Aside`). The parts of the proof are:

* [Resolves.reasons](../verification/LinkReferenceNamedLive.lean): each section where the reference starts has a reason. For the sections that
  `__start_x` stands for, live code uses the name, or `-u` asks for it.
* [Linking.followed](../verification/aeneas/LiveGraph.lean) and [Linking.rooted, Linking.bounded](../verification/aeneas/LiveRoots.lean):
  Bald starts at the same sections, and each edge of the reference is a path in Bald's tables.
* [Linking.extra](../verification/aeneas/LiveExtra.lean): whatever Bald marks, GNU ld keeps as well (`Spared.Keeps`).

These functions of Bald have a theorem, for any input:

| Function | Theorem | What it says |
| --- | --- | --- |
| `is_pinned`, `pin_is_root` | [noted, root_exact](../verification/aeneas/SectionPins.lean) | As GNU ld with its own script, Bald keeps a section for its flags, its type or its name. That covers the names that the reference keeps |
| `symbol_edge` | [edge_exact](../verification/aeneas/SymbolEdge.lean) | A relocation gives an edge to its symbol if that is global, else to the section that defines it |
| `definition_section` | [definition_exact](../verification/aeneas/SymbolEdge.lean) | A global symbol leads to the section that its definition names, in the file of the definition |
| `scan_rows` | [rows_exact](../verification/aeneas/ScanRows.lean) | The scan of a relocation table notes the edge of each relocation, and no other |
| `start_section` | [start_exact](../verification/aeneas/ScanRows.lean) | The scan notes a pin and whether GC can collect the section, from what `section_facts` says about its name |
| `scan_records` | [records_exact](../verification/aeneas/FrameRecord.lean) | Each `.eh_frame` record gets the relocations inside it. For an FDE the scan notes its function, its other symbols and those of the CIE that it names. This assumes that the reader goes forward |
| `terminator_edges` | [terminator_exact](../verification/aeneas/FrameEdges.lean) | A zero terminator pins its section if a relocation in it has an edge, and gives those edges |
| `scan_section` | [section_exact](../verification/aeneas/ScanSection.lean) | The whole scan of a section adds what the parts above say, from the section's own table and data, and nothing else. `.eh_frame` gets its relocations in the order of their offsets. Each global that an edge names is noted as referenced, so it has a slot. The lookups of table and data and the sort are assumptions, in `Under`. Which personalities LLD mode keeps is left open |
| `scan_sections` | [sections_exact](../verification/aeneas/FileScan.lean) | The scan of a file's sections gives each section a row with its edges and adds the rest to tables of the file, for a sink that keeps what it is told (`Files`) |
| `rank_and_renumber_inner` and the drain, for a file | [edges_lead, ordinary_row](../verification/aeneas/GraphEdges.lean) | The drain follows exactly the edges that the scan noted, if `prepare_gc` hands on the tables. Those of an ordinary section are the edges of its relocations |
| `file_pre`, for a file that isn't in the cache | [prepared](../verification/aeneas/PreparedScan.lean) and [file_made](../verification/aeneas/PreparedFile.lean) | It scans every section once into empty tables, writes the last offset and renumbers the globals, which gives the edges that `edges_lead` needs. A large file is scanned in chunks by several threads, whose tables are put together in order. The file's bits of globals, pinned sections and unwind records are those of the scan. By reading: that a file's tables from the cache are those that an earlier link made this way |
| `precompute` and `assemble` | [precomputed](../verification/aeneas/AssembledTables.lean) | They scan each file once, in parallel, and keep the tables in the order of the files. The list of pinned sections and the groups of unwind records have the number of their file. It assumes that the cache has nothing about the files |
| `precompute_pipelined` | [pipelined](../verification/aeneas/PipelinedTables.lean) | It keeps the same as `precompute`, but takes the tables that a thread already made while it read the file. By reading: that `GcPipeline::fill` leaves the result of `file_pre` in the cell of its file |
| What either leaves, for the marking | [handed](../verification/aeneas/HandedTables.lean) | A section is on the list of pinned ones if the scan of its file pinned it, and each unwind record is in a group with the number of its file. This is `Held`, which [armed_groups](../verification/aeneas/DrainedGroups.lean) asks for, once the file has a table of targets |
| `file_targets`, for the table of a file | [table_exact](../verification/aeneas/TargetRows.lean), [GcTargeted.goes](../verification/aeneas/GcTargets.lean) | The slot of a symbol that an edge refers to has the section where the binding of names says that the symbol leads. By reading: how the driver finds the global of a symbol and its definition (`Finds`, `SameSections`), and that the shared cache only returns what a lookup of the same global stored (`Honest`) |
| `scan_chunk` | [chunk_exact](../verification/aeneas/ChunkTables.lean), [sections_sim](../verification/aeneas/SinkSimulation.lean) | The chunk of a parallel scan holds what `sections_exact` says of its sections. Two sinks that stay related under every call stay related under the scan |
| `Writers` | [file_exact](../verification/aeneas/WriterTables.lean) | A serial scan that starts with empty tables fills them with what `sections_exact` says |
| `replay` | [replay_exact](../verification/aeneas/ReplayTables.lean), [parallel_exact](../verification/aeneas/ReplayScan.lean) | `replay` appends what a chunk holds to the tables. So chunks of ranges that follow each other leave the same tables as a serial scan of all sections |
| `rank_and_renumber_inner` | [renumber_exact](../verification/aeneas/DenseRank.lean) | Each symbol that an edge uses has its own slot in the table of targets |
| `group_ring` | [ring_exact](../verification/aeneas/GroupRing.lean) | The ring leads from each member of a COMDAT group to all others, if no section is in two groups |
| `link_order_group` | [group_exact](../verification/aeneas/OwnedSections.lean) | Each section with `SHF_LINK_ORDER` hangs off the one that it describes |
| `file_targets` | [targets_exact](../verification/aeneas/TargetTable.lean) | The table of targets has a row for each symbol that an edge refers to, with the section that its definition names. The shared cache is assumed to return only what a lookup of the same global stored |
| `arm_records` | [records_armed, keeps_exact](../verification/aeneas/ArmedRecords.lean), [arm_exact](../verification/aeneas/RecordTarget.lean) | The section of a function keeps the sections of the symbols that its unwind record names, and nothing else does. The records lie inside the group, as the fixpoint needs. The cast of words to symbols is assumed to keep them |
| `record_groups` | [cut_exact](../verification/aeneas/RecordGroups.lean), [read_back](../verification/aeneas/RecordWords.lean) | The groups that `assemble` cuts hold all records of a file. Read back, the words that the scan notes for `.eh_frame` give for each FDE its function, its other symbols and those of its CIE |
| `record_target` | [leads_exact](../verification/aeneas/RecordTarget.lean) | A local symbol of a record leads to the section that defines it, and a global one to what its slot in the table of targets holds |
| `arm`, with `arm_fdes` and `append_link_order_edges` | [armed_groups](../verification/aeneas/DrainedGroups.lean) | The groups that the fixpoint follows, for any order of the threads: one for each group of unwind records, where a function keeps what its records name, then what `link_order_group` gives for each file, and no other |
| `arm`, for `.eh_frame` as the reference accepts it | [silent](../verification/aeneas/SilentFrames.lean) | The groups of unwind records keep no section. In an accepted `.eh_frame` the CIE has no relocation and each FDE has one, that of its function, so the scan notes no other name ([names_none](../verification/aeneas/SilentFrames.lean)). The end mark of crtend.o has no record. This assumes that `section_bytes` and `relas_for` return the section's bytes and relocations |
| `gc_drain` | [drained](../verification/aeneas/DrainedGroups.lean) | It hands `drain_pre` the worklist, and `fde_fixpoint` the groups of `arm`, both with the graph of all files. This holds whatever these two calls do. Marks are atomics, and the translation doesn't show that they change, so what the marks are afterwards comes from `marking_exact` |
| `marked_ranks`, `referring_sections` | [marked_exact, referring_exact](../verification/aeneas/MarkerRefs.lean) | For each edge to a marker such as `__start_x`, the search reports the section that has the edge and the number of the marker's name. This assumes that the markers are sorted, without duplicates. [uses_exact](../verification/aeneas/MarkerUses.lean): so it finds each section of a file with a relocation for a symbol that stands for a marker, and no other |
| `marker_section`, for each global in `defined_markers` | [marker_exact](../verification/aeneas/DefinedMarker.lean) | A global is a marker for a section name exactly if the link defined it itself, its name is `__start_` or `__stop_` with that name, and no `--defsym` gives its value. Under `--start-stop` a marker for sections with another spelling is no root |
| `defined_markers`, and the lookup of a name's number | [markers_exact, number_exact](../verification/aeneas/MarkerTable.lean) | The list has each of these markers with the number of the name that it selects, and nothing else. A name has the same number everywhere, and the lookup finds it. This assumes fewer than 2^32 markers |
| `Selection` | [chosen](../verification/aeneas/SelectedSections.lean) | A marker selects the loaded sections of a file with its name, without those with `SHF_LINK_ORDER` if asked. This assumes that the file's tables of name lengths and classes are right |
| `expand_batch` | [batch_exact](../verification/aeneas/GcExpand.lean) | The drain follows every edge and ring of the sections it is given |
| `expand_live_dependents` | [one_pass](../verification/aeneas/UnwindPass.lean) | A pass over the conditional edges reports each change |
| `fixpoint`, the whole of `fde_fixpoint` | [fixpoint_exact](../verification/aeneas/ConditionalEdges.lean), with [settle_exact and chase_exact](../verification/aeneas/ChaseWaiting.lean) | From marks whose ordinary edges are all followed, it marks exactly what the marked sections reach along ordinary and conditional edges. The parallel parts are assumptions, in `Together` |
| `follow_group`, `follow_shared`, `waiting_records` | [follow_group_exact, follow_shared_exact, waiting_exact, finish_exact](../verification/aeneas/ChaseSteps.lean) | One step over the records of a group marks what its live functions keep alive. The table of the chase has each record whose function is not live, so the end of `fixpoint` follows every edge |
| `mark_late`, the end of `finish_marks` | [mark_late_exact, least_reached](../verification/aeneas/LateMarks.lean) | The last marking gives the least set that holds the marked sections and the late roots, is closed under the edges, and holds what kept metadata names. That is what they reach, if each kept metadata section names its targets like edges |
| `mark_roots` | [mark_roots_exact](../verification/aeneas/RootMarks.lean) | The pinned sections that `Pins::is_root` accepts and the late roots are marked, no others, and each new one is on the worklist |
| `metadata_targets`, for each section in `kept_metadata_targets` | [metadata_exact](../verification/aeneas/MetadataTargets.lean) | Kept metadata names the section of each symbol that its relocations use, unless the link drops that section, and nothing else. That `mark_named` marks these, and which sections count as metadata, is by reading |
| `Threads::follow_groups`, `drain_pre` | [groups_went, drain_went](../verification/aeneas/GroupThreads.lean) | A model of the threads, not the shipped code: in any interleaving they give what `Together` assumes, also if a load misses new marks |
| `Activation` | [answers_live, answers_mark, answers_expand](../verification/aeneas/SharedMarks.lean) | The atomic marks answer as the fixpoint's theorems assume, in a memory that holds exactly the marks so far |
| `finish_marks`, the marking in `gc_finish`, after that of `gc_early` and `gc_drain` | [marking_exact](../verification/aeneas/MarkOrder.lean) | The marks at the end are the least set that holds the early and the late roots, is closed under the edges, and holds what kept metadata names. The calls before `finish_marks` are written out by hand in `marking`: three lists of roots, a drain and the fixpoint. [GcCalls](aeneas.md#calls-found-by-name) checks that Bald makes these calls in this order, also where the driver starts early |
| `undefined_functions`, for each file in `gnu_frame_roots` | [undefined_exact](../verification/aeneas/UndefinedFunctions.lean) | In GNU mode an unwind record roots its function if the file itself leaves the function's symbol undefined, and no other record does |
| `exported_section`, for each global that a link exports | [exported_exact](../verification/aeneas/ExportedSection.lean) | A definition with default or protected visibility gives its section. Which globals the dynamic list and the version script name is by reading |
| `named_roots` | [names_exact](../verification/aeneas/NamedRoots.lean) | The names of the entry, of `-u` and of `DT_INIT` and `DT_FINI` add the section that defines each and what a marker of this name selects, and nothing else. That `NamedSections` looks these up is by reading |
| `marker_group` | [marker_exact, armed_exact](../verification/aeneas/MarkerGroup.lean) | A section keeps another one for a marker exactly if it refers to the marker and the marker selects the other. With the groups of the unwind records this meets what the fixpoint assumes (`Armed`) |
| `sweep_file` | [sweep_exact](../verification/aeneas/SweepFile.lean) | The sweep drops exactly the candidates without a mark |
| `sweeps`, for each global in `dead_globals` and `recorded_dead_globals` | [sweeps_exact](../verification/aeneas/SweepFile.lean) | A global counts as swept exactly if the section of its definition is a candidate without a mark. That the two loops ask this for the global's own section is by reading |
| `drop_followers`, for each file in `sweep_link_order` | [drop_followers_exact](../verification/aeneas/LinkOrderSweep.lean) | A section with `SHF_LINK_ORDER` is dropped exactly if its chain of owners reaches a dropped section |
| `sweep_pre` | [swept_exact](../verification/aeneas/SweptFiles.lean) | The pass over all files, for any order of the threads: each file's mask gets the candidates of this file without a mark, and nothing else |
| `sweep_link_order` | [followed_exact](../verification/aeneas/SweptFiles.lean) | The same for the second pass, which drops what describes a dropped section, directly or through others. A file whose `may_have_link_order` is off must have no such section |

Layout gives no value to a swept global. [Linking.unswept_uses](../verification/aeneas/LiveGlobals.lean) (no example yet) shows that no name in a field of the
program is one, if claim 82 holds and GC sweeps only globals of dropped sections (`SweepsGlobals`).
[SweepsGlobals.stays](../verification/aeneas/LiveGlobals.lean) (no example yet) says the same of any symbol whose section stays, for every kind of output.

[The drain itself](aeneas.md#parallel-code) reaches the closure of these edges in any interleaving. Still missing:

* That `prepare_gc` hands on the tables of each file. [GcCalls](aeneas.md#calls-found-by-name) checks
  `prepare_gc` in the compiled code. `Under` in `section_exact`: that the reader of `.eh_frame` goes forward.
* That `follow_groups` and `drain_pre` start threads that take the steps of these models, that an atomic operation keeps the
  mark that it sets, and that the parallel sort of the waiting records sorts them. Aeneas does not show them, so they are
  [listed](lean-linker-roadmap.md#stream-10-rust-equivalence) as assumptions.
* That `LateMarks::mark_named` marks what `metadata_targets` finds in each kept section that is neither loaded, a note nor debug information,
  and that `Pins::is_root` asks what its theorem assumes.
* `marking` leaves out scripts whose aliases redirect edges (`alias_edges`). [A harness](dyn-gc.md) compares their marks with
  the reference on 20 links.
* The driver can start marking before all names are bound (`Faithful.overlap` in
  [LinkRoutes](../verification/LinkRoutes.lean)). [tables_agree](../verification/aeneas/SameTargets.lean) shows that both
  markings see the same edges if later steps change neither the global of a symbol nor the section of a global, and
  [resumed_exact](../verification/aeneas/LiveTables.lean) that the late roots can then be added afterwards. Still to show is
  that the later steps change neither. The driver does not mark early where it knows that they would: see
  `overlap_gc`, `versions_bind_no_sections` and `defined_in_section` in `bald-elf-finish-resolution`.
  For a link without shared libraries, scripts and versions, [sections_stay](../verification/aeneas/BindEarly.lean) proves it for the globals:
  each keeps its number and the symbol that defines it in a section, if no section defines a name of `--defsym` or one of GNU ld's bounds.
  By reading: the driver never marks early with `--defsym`, and otherwise asks this of the bounds (`defines_no_bounds`). Two steps can give
  a file's symbol another global. `fold_versions` needs a versioned name, and `redirect_wrapped_definitions` needs `--wrap` in LLD mode, for which the
  driver never marks early.
* What the driver does between these functions. [GcDrives.sound](../verification/aeneas/GcDriven.lean) proves claim 82 for the links that `Aside`
  doesn't leave out, if the driver does what `GcDriven` lists. This is one list for a whole link: which files, tables, groups and roots the
  functions get, and that the marks are the least set that `marking_exact` describes. [driven](../verification/aeneas/GcDrivenWitness.lean) proves
  the whole list for one object of 696 bytes with three loaded sections, so its parts fit together. The Lean linker reads this object, and Bald's tables agree with it
  (`Linking`), so `GcDriven.marking` (`marked`) and `Graphed.uses` (`follows`) apply to it. The example has no marker, group, unwind record or kept
  metadata, and no command: that a command links the object isn't proved. So `live_sound`, `GcDrives.marks` and `GcDrives.sound` have no example yet.
  `GcDriven` leaves out some odd links: those where a marker selects a section with `SHF_EXCLUDE`, where a loaded section
  with `SHF_LINK_ORDER` describes one that isn't loaded (the reference refuses this only for a section with contents), or where a symbol
  has `SHN_XINDEX` and 0 as its extended number. The theorems that `GcDriven.marking` joins:
  * `Graphed`: the graph has the rows that the scan left for each file, the parsed files say what the bytes say (`Agrees`; for the
    relocations of loaded sections [Reads.uses](../verification/aeneas/GcRows.lean) has it from stage 79, and for the sections that GC reads and
    those named `.eh_frame` or `.sframe` [Classed.readable and Classed.facts](../verification/aeneas/ClassStage.lean), if the parser notes each
    class with `SectionClass::of` and then the name, as `classify_range` does), and a symbol leads
    where [the binding of names](link-resolve.md#connection-to-bald-and-limits) says. For the last one, [Twins.found and
    Twins.leads](../verification/aeneas/GcObject.lean) show it if both translations hold the same parsed files (`Twin`) and if the table of targets
    has the section of each global's definition (`GoesTo`, from
    [GcTargeted.goes](../verification/aeneas/GcTargets.lean)). The edges come from `file_pre` ([prepared](../verification/aeneas/PreparedScan.lean)
    and [file_made](../verification/aeneas/PreparedFile.lean)); the example runs the scan and `file_targets`. The rings are done, if each file has the one that `group_ring`
    gives and the parsed groups are those of the file: [Ringed.rings and Ringed.sibling](../verification/aeneas/GcRings.lean).
  * `Waits`: [waits_exact](../verification/aeneas/GcRings.lean) gives it if the list of groups holds those of the unwind records, then the
    one that `link_order_group` gives for each file, then the one of the markers. [Referrers.referred](../verification/aeneas/GcMarkers.lean)
    says which sections refer to `__start_x`, if the list holds what `referring_sections` finds in each file. What `__start_x` selects comes
    from [Selected.picks and Selected.picked](../verification/aeneas/GcSelected.lean), if `selected_by_name` joins the walks over all files and
    `may_select` skips only files without such a section. [numbered_answers and Started.called](../verification/aeneas/GcCalled.lean) give the
    numbers of names and symbols from what `defined_markers` returns. They assume that the driver sorts this list, that a global has the name of
    its symbols, and that the link defines `__start_x` if nothing else does and there is a section `x` (`Started`).
  * The roots of a program: `Pins::is_root` asks what its theorem assumes (`Pinned`; that the scan lists each section that `is_pinned` accepts,
    and no other, is proved by [scanned_pins and Classed.pinned](../verification/aeneas/GcPins.lean)). `Resolution::lookup_idx` finds for a name
    of the command the global that the files' symbols of this name are bound to, and a defined global is the one of the symbol that defines it. From this,
    `GcDriven.marking` derives where the name leads and what a marker of this name selects (`Worded`). No unwind record adds a root.
  * That `gc_finish` hands the masks of `sweep_pre` to `sweep_link_order`, with only `sweep_gnu` before them, which leaves loaded sections alone. From these two, [Masked.dead](../verification/aeneas/GcSwept.lean) gives
    what the sweep drops of the loaded sections: what has no mark, what lost its group, and what describes one of these (`Dead`).
  * No relocation changes a table of relocations, symbols or names (`Fixed`). [Linking.fixed](../verification/aeneas/LiveExtra.lean) proves it, since the
    reference refuses such an object.
* What `Aside` lists. `-u` names no `__start_x`, since stage 81 says nothing about names of the
  command. And there is no `--wrap`, for which `Moved` says less.

`Marking` can hold: [Linking.marking](../verification/aeneas/LiveWitness.lean) shows that every link which the reference reads has such tables, if no
file has more global numbers than symbols (`Short`). The first attempt failed. A symbol without a definition leads to section 0, for which `Follows`
asked for an edge and `Edge` allowed none, so `live_sound` said nothing about objects with such a local symbol in a relocation. `Follows`, `Starts`,
`Graphed` and `Worded` now leave section 0 out. The other gaps were symbols, loaded sections and `SHF_LINK_ORDER` that lead to a table of relocations,
symbols or names. The reference refuses these now (`Edited.steady`). None of 28,079 objects from Ubuntu's libraries and Rust's has any.
A comparison with Bald's functions found two more. `Agrees` wanted an unloaded section named `.eh_frame` to be read like a loaded one, but Bald
follows its relocations if it has `SHF_GNU_RETAIN`, which GNU ld does not do. The reference refuses such an object (`tablesLoaded`). And `Starts`
wanted both `foo@V1` and `foo@@V2` as roots for `-e foo`. It is now about names that an edit can turn into the word (`Edited.Renames`). `Waits` had the same gap: a weak `__start_x@V1` without a
definition had to keep the sections `x`, though GNU ld and Bald define only `__start_x`.
[marks_met](../verification/aeneas/LiveWitness.lean) shows the same for `Marks`, which asks this of the stage: under all of its conditions there is such an answer.
`Marks` used to ask for it with `--wrap` too, where nothing says that Bald's file is as tidy as the copy that the reference checks. `live_sound` never
covered these links, but one of them could have made its assumption false.

`marking_exact` said nothing about Bald at first. `Together` promised right rows of waiting records for any number of groups and records, but a row has
32 bits for each number, as [waiting_exact](../verification/aeneas/ChaseSteps.lean) says. So no program could keep the promise. It is now about fewer than 2^32.

The assumptions of two theorems about Bald's functions hold together. [MarkWitness](../verification/aeneas/MarkWitness.lean) proves them all for
a small link with a pinned section, an unwind record, metadata and a late root, for any marks and groups. Its marking returns what `marking_exact` says.
[ReplayWitness](../verification/aeneas/ReplayWitness.lean) does the same for `parallel_exact` and an object with two loaded sections, without `.eh_frame`.
Such a small link shows that the assumptions fit together, not that Bald meets them. `Graphed`, `Waits`, `Worded` and `Bound` have been compared
with the code of Bald by reading, and with the theorems about its functions where there are any. `live_sound` needs `Bound`
for all options that `Offers` lists. Stage 81 proves it for those of the command, and it is open for `supplied`.
For `chosen` it is false for some links: GNU ld and Bald store 0 for a weak `__dso_handle` that nothing defines, and the reference stores an address.
`live_sound` says nothing about these until `chosen` leaves such choices out. No example proves them all yet, nor
that the reader of `.eh_frame` goes forward, as `Under` assumes.

If the program cannot contain the winner of a name, for example because its section has `SHF_EXCLUDE`, Bald takes another definition of
the name. `Spared.Means` lets the name lead there, so Bald can keep that section although the reference does not.

### Reading objects

What is proved about the parser is [in a table](aeneas.md#small-crates-from-one-catalog). The rest of `ParseClaim`:

* `relocations`: [object_file_relocations](../verification/aeneas/ReaderFile.lean) proves all of `Reads` for every object that both
  programs read, in GNU mode, and `object_file_relocations_any` [nearly so in LLD mode](claim-stages.md#objects-in-lld-mode). For a loaded section, `relas_for` returns the rows of the one table that names it, in the
  order of the file. [ReaderSlots](../verification/aeneas/ReaderSlots.lean) follows the reader over the headers: no second table takes a slot,
  and only tables of sections that are not loaded are left for later. [ReaderRows](../verification/aeneas/ReaderRows.lean) compares the
  rows with those of the file's own tables. The reference expands CREL only in its edited copy of the file.
  The CREL decoders are part of the parser's translation. [CrelTables](../verification/aeneas/CrelTables.lean): the parser keeps the
  records that the reference decodes, and their largest symbol, as [compact](../verification/aeneas/CrelCompact.lean) or
  [full](../verification/aeneas/CrelRows.lean) rows. [CrelAddends](../verification/aeneas/CrelAddends.lean): if a table has no addends, it
  reads them from the section as `implicitWord` does.
* `indexed`: the rows of the global names [are proved](../verification/aeneas/ObjectNames.lean). The hash of a name is part of the parser's
  translation. It exists for [a name of any length](../verification/aeneas/NameTotal.lean) and depends on nothing but its bytes and the keys of the link
  ([names_hold](../verification/aeneas/ParseIndexed.lean)). So are the section groups: [object_file_groups](../verification/aeneas/GroupTables.lean) says that
  Bald keeps the groups that the reference reads, in their order, with their members, flag and signature hash, for a file under
  4 GiB in GNU mode, and `object_file_groups_any` says it for LLD mode. The order [in each shard](../verification/aeneas/GroupShards.lean) is proved too. A relink cache or an archive scan can supply the rows instead.
  * For a cache, [CacheJoin](../verification/aeneas/CacheJoin.lean) proves that the rows are right (`cache_holds`): what a link records for an object is right for the
    bytes that it read, also if it took the rows from the cache of the link before it. Two things are assumed.
    `CacheAnswers` is about Bald's code: rows come from the record of a file with this path, size, modification time and stamp (inode and change time), with the hash keys of
    this link. Its steps are proved one by one, but not joined. [`lookup_exact`](../verification/aeneas/CacheAnswer.lean): `lookup` gives the tables of the entry that the
    index has for the path, and only if size, times, counts and hash agree, the names fit and the checksum of the tables does, too. A key of a file that could still change
    gets nothing. [A cache file reads back](../verification/aeneas/CacheClaims.lean) as it was written, or is refused,
    and [the file is written](../verification/aeneas/ImageWritten.lean) from the notes and records that `try_persist` gives to `Image::write`. Not translated is how
    `try_persist` makes these from what the link recorded.
    A relink that patches an object renews the times of its entry. It compares hashes of the section headers and the string table first.
    `OneFile` is about files and can't be proved: if all of these agree, the bytes are the same. The cache also compares a hash of the symbols and section names, but not of
    the string table.
    A rewrite within the clock tick of the last change would keep the times, so Bald doesn't trust a file that changed that recently (`changed_recently` in
    bald-input-name). In trials on a file system with whole seconds, every relink after such a rewrite saw the new name; without the check, some kept the old one.
    `OneFile` excludes two cases. Linux doesn't move the times for a write through a shared mapping whose page is already dirty: if a program holds an object mapped, a
    link reads it, and the program then writes on, later links keep the old rows (tried). And the check uses the local clock, so on a file server whose clock is
    behind, a rewrite with the same size within one tick of the server can go unnoticed (not tried).
    A link without a relink cache needs neither (`CacheHolds.keyless`).
  * For an archive scan, `Brought`: the rows that a member brings come from the scan of
  the same bytes (`scan_member_impl` in `bald-input-scan`), and only flags were changed afterwards. The member isn't an LTO object, or the scan was asked for the
  ordinary symbols, as for one that the plugin declined. That these rows have the length and hash of each global's name is proved (`member_supplies`), which gives
  `ScanHolds`: [the walk over the headers](../verification/aeneas/WalkScan.lean) keeps the first symbol table of the member, and
  [the reader](../verification/aeneas/NativeScan.lean) takes the names that the parser takes. The code that hands the rows to the parser is not translated.
* `origin` holds by the definition of the stage. The parser returns an empty origin, and its callers store the
  rank and the order of loading that `extract` gives.
* `complete` allows a file to be malformed. [object_accepts](../verification/aeneas/ObjectParses.lean): in GNU mode, `object_file`
  returns a result, not an error, for every file that the reference reads and that is not in the list. [LLD mode](claim-stages.md#objects-in-lld-mode) has a longer list (`object_accepts_any`). It joins two theorems.
  [object_refuses](../verification/aeneas/ObjectErrors.lean): an error means that the object is in the list. This covers the
  header, the walk over the sections, the symbols, the relocations, the compressed sections, the groups, slim LTO objects and `classify_object`.
  [ReaderErrors](../verification/aeneas/ReaderErrors.lean) collects the reasons of the relocation reader, and
  [ReaderRefuses](../verification/aeneas/ReaderRefuses.lean) finds each in the list. `Blames` has what it
  assumes. A cast to records fails only if the number of bytes is wrong. If a CREL table without addends applies to a compressed
  section, the decoder returns as many bytes as the header says. The decoder fails for no stream that the reference expands. The
  rest is proved: the CREL decoders refuse only [tables](../verification/aeneas/CrelReturns.lean) and
  [addends](../verification/aeneas/CrelWords.lean) that the reference refuses, and [the check of the rows](../verification/aeneas/RowCheck.lean)
  fails only for a row behind the section or with a symbol that does not exist. If it succeeds, there is no such row (`checked_rows`).
  The end of a name is the first zero byte: a model of `nul_len` says so, and [SimdScan](../verification/aeneas/SimdScan.lean) proves it for both versions of that function.
  [ContentsRefuse](../verification/aeneas/ContentsRefuse.lean) proves it for `parse_for_link`, which decompresses sections. It assumes
  only (`Decodes`) that the zlib decoder fails for no stream that the reference expands to at most 4 GiB. Decoders are libraries. Which
  streams are kept for later, and that they come from sections of this object, is proved. The parallel path for large files is proved, for every way to divide its work (`groups_refuse`).
  Bald also refuses a size that a stream cannot reach. That the reference reaches no such size [is proved](../verification/LinkZlibBound.lean). [ClassRefuses](../verification/aeneas/ClassRefuses.lean): `classify_object` fails only for a link order past the
  table, also for objects with 8192 sections or more, which several workers classify ([ClassChunks](../verification/aeneas/ClassChunks.lean)).
  [object_returns](../verification/aeneas/ReturnsObject.lean): for a file under 4 GiB without the marks of a converted file, the parser does not panic and its loops end.
  Functions that are not translated are assumed to return too. `Quiet` lists what is needed of them, for all arguments or for a name
  inside the table; this was checked by reading them. The settings of the link and of the cache (`gc_names_enabled`, `is_enabled` and others) are translated since
  2026-12-25: they are atomic flags, which a model reads as plain values. That is right for a flag that nobody writes while files are parsed. `configure_parse` in
  bald-elf-driver sets the flags of the link before it expands an input, `materialize_partial` allows slim LTO before it parses in parallel, and
  bald-relink-strategy narrows the cache before the link opens its inputs (read, not proved). Only the flag for indirect functions is written during the parallel part. The parser
  reads it twice, and [nothing that it returns depends on the value](../verification/aeneas/ReturnsSmall.lean) (`noted_any`, `ifuncs_any`). Every link meets these: reading the hash keys of the link, the byte search
  for `@`, the size of the thread pool, sizes of types, casts and the address of a slice. Others are only for some links: the relink cache,
  the classifier of a version script, one decoder of compressed sections and one error message. The parallel searches in objects with over
  4 MiB of names or 65,536 relocations are proved. Slices have no address in the
  translation, so `cast` also assumes that the parser has aligned the bytes, which `aligned_copy` does. The conversion from
  ELF32, the search for PowerPC TOC relocations and the checks for files of 4 GiB are not called for these files.
  [ReturnsRelocations](../verification/aeneas/ReturnsRelocations.lean) proves it for the relocation reader. `QuietTables` has what
  it needs besides: the constructor of a slot.
  [ClassReturns](../verification/aeneas/ClassReturns.lean) proves it for `classify_object`. `QuietClasses` assumes it
  of the function that guesses the output section, and that Rayon has at most 65,535 threads.
  [ContentsReturns](../verification/aeneas/ContentsReturns.lean) proves it for `parse_for_link`. `QuietContents` assumes it of the decoder
  for divided streams, the list of streams that are kept for later, the text of an error and the arena. In the translation `with_context` keeps no message, so the code that
  writes messages is not covered. [ReturnsMembers](../verification/aeneas/ReturnsMembers.lean) proves it for the size
  estimate of section groups and the test for an object with a single function.
  [SectionSizes](../verification/aeneas/SectionSizes.lean) proves that the table of short sizes, which later steps read in place
  of the headers, has the size of each section, or 65535 for a longer one (`sizes_yields`).
  Which of these can go was settled on 2026-12-25. These stay: the decoders for zlib and zstd, XXH3 behind `probe_hash` and `memchr` are libraries; `advise_heap` and the
  numbers of threads come from the system; four values are set once from outside (see below); the
  translation knows no addresses, sizes of types or casts. The cache's `lookup` could get an entry of its own. Little would be gained for the text of an error,
  `deferred_sections`, `Overrides::retain` and how the sharded decoders divide a stream, since they rest on the others.
  Of the values that are set once, this much is assumed:
  * The hash keys (`NameHashContext::keys`): each call returns, with the same keys for the whole link. The first call makes them, unless a relink cache has installed its own.
  * The classifier of a version script (`name_classifier`, `class_of`): asking for it returns, and it gives some number for each name. Which number isn't said, so nothing here
    speaks about the codes that the parser keeps for the version script.
  * The section hinter (`section_hinter`): it gives some number for each section. What the number means is the concern of the proofs about sections.
  * The native names (`has_native_name`): the question returns yes or no. The answer goes into the origin of the object, about which `origin` above speaks.
  The last assumption is that a relink cache has a row for each global. A link without one does not need it (`keyless_rows`).
  These assumptions hold together: [ObjectModel](../verification/aeneas/ObjectModel.lean) proves them all for made-up versions of the functions
  that are not translated, and there `object_file` accepts [an object of 744 bytes](../verification/aeneas/ObjectWitness.lean) that GNU as wrote. Until 2026-12-25 two of
  them could not hold, so `object_accepts` said nothing. The example takes three things for granted, about which Lean and Aeneas say
  nothing: addresses have 64 bits, `Ehdr`, `Shdr`, `Sym`, `Rela` and `u32` are different types (`Different`), and some pointer to a section header has an address (`Addressed`).
  [The list of reasons](../verification/LinkReferenceMalformed.lean) agrees with
  Bald on objects with one damaged field ([test](../verification/link_reference_malformed.py), in both modes). Only `huge` is untested, since it
  needs a file of 4 GiB. On 2026-12-23, 24,467 such files were also given to GNU ld and LLD. Both accept some that Bald refuses,
  such as a RELA table that is not a whole number of records, a group member that is no section, or section names that do not start with a zero byte.
* The first list missed a table of section names with another type than `SHT_STRTAB`, native files with Bald's marks, compressed
  sections in objects that `LinkEdit.decode` refuses, and implicit CREL addends behind the expanded contents of a compressed section.
  The reference read those addends from the compressed bytes. Now it expands the section first. It also accepted zlib
  streams with incomplete Huffman codes or a window above 32 KiB, which no other decoder takes, and now refuses them.
* The comparison also found two faults in Bald. It expanded a loaded section named `.zdebug_*`, which both linkers
  leave alone. In GNU mode it accepted `SHF_LINK_ORDER` with a section number past the table, which both linkers refuse.
  The proof about contents found a third: beside a compressed section, a null section named `.stab` had to lie in the file.
* `Unmarked`: Bald marks the images that it converts from ELF32 or big-endian input in two padding bytes of
  `e_ident`. It would misread the tables of a native file with these bytes set, but no reader requires them
  to be zero. `Stages.Clear` excludes such files.
* `indexed` is only claimed for an object below 4 GiB, because Bald counts the bytes of a name and the members of a group with
  32 bits. `Stages.Clear` asks this of each object that the link reads, members of archives included.

### Relocated contents

[ApplyClaims.claim](../verification/aeneas/ApplyClaims.lean) (no example yet) proves claim 87 from `Supplied`, which lists
[what is assumed](lean-linker-roadmap.md#stream-10-rust-equivalence). `sound` holds because the loop refuses every value that
does not fit, and `complete` because it refuses no other. [applied](../verification/aeneas/BaldStageFields.lean) (no example yet) derives `Applied` from what
the writer does. `Fillings` says that each section was copied and then took the reference's step for each of its
relocations, that every value fits, and that the fields of a section lie inside it, apart from each other. `Padded` says that no-ops
fill the gaps in `.init` and `.fini`. `Touches` says that nothing else changed. Its assumption `Sited` is proved above.

These functions of Bald have a theorem, with both settings of overflow checks:

| Function | Theorem | What it says |
| --- | --- | --- |
| `x86_64::run`, the loop over the relocations of a section | [section_planned](../verification/aeneas/ApplySection.lean) | If all values fit, it writes the fields that the reference plans for the section. This is `run` of `Relocated` |
| The same | [section_decided](../verification/aeneas/ApplyDecide.lean) | It returns without an error if and only if every value fits. The proof goes through every type of relocation (`refused`) |
| `Cache::resolve`, the address of a merged symbol | [resolve_exact](../verification/aeneas/MergeLookup.lean) | It looks the offset up in the fragment map of the symbol's own section, whatever it remembers from earlier lookups |
| `PreparedFragments::map_offset` | [offset_placed](../verification/aeneas/MergePlaces.lean) | An offset inside a fragment goes to the same offset inside the copy, for any table and any bucket index |
| `code_fill_for` | [decodes](../verification/aeneas/CodeFill.lean) | GNU ld's padding for x86-64 is whole no-ops, for a gap of any length |
| `validate_jobs` | [jobs_apart](../verification/aeneas/ContentRanges.lean) | The copy jobs that it accepts go up in the file, do not overlap and end inside it. By `one_job`, no byte has two jobs |
| `validate_spans` | [jobs_placed](../verification/aeneas/ContentRanges.lean) | Each job that it accepts lies in the output section of its span |
| `placed_job` | [placed](../verification/aeneas/ContentPlaced.lean) | A link without a plan for ordered writing makes one job for each input section. The job covers the bytes that the section's place says, inside its output section |

The two before it assume that `start + len` of a job fits in a `usize`, which the only constructor, `OutputRange::within`, checks.
They check the planned jobs together. `run_fresh`, which writes without a plan, makes each job alone and cannot see an overlap. There
the layout keeps the jobs apart: [places_apart](../verification/aeneas/BaldStageFields.lean) proves that the bytes of two input
sections never meet, from what stages 83 and 85 say about the places. It covers loaded sections, not debug sections, which these stages leave out.

The first theorem covers every relocation type that the claim needs. The claim's reference reads objects only in its
`.reference` and `.runtime` modes, and [site_codes](../verification/LinkReferencePartSites.lean) proves that both reject every type that
goes through the GOT and all TLS code that a linker rewrites. What is left are plain values and offsets from the
thread pointer (codes 18 and 23). The symbol can be an ordinary one, a merged one, or a weak one that no input defines. The loop
passes over `R_X86_64_NONE`. For rewritten code, such as a GOT load that becomes a `lea`,
[the loop's theorem](aeneas.md#small-crates-from-one-catalog) compares with the system reference.

Bald takes some values that the reference refuses, like the linkers that it follows (compared with GNU ld 2.42 and LLD 18):

* In GNU mode, 8-bit and 16-bit absolute fields and `R_X86_64_PC16` take one bit more: `-0x10000` to `0xffff` for
  16 bits.
* In LLD mode, `R_X86_64_SIZE32` takes a negative sum of size and addend, and refuses one of 2 GiB or more, which the
  reference takes.

`Supplied` excludes these fields (`Strict`, and `Finds` for a sum of 2 GiB or more). `ApplyClaim` itself does not, so it is false for a link that has one.

What stays outside of the theorem:

* `JobWriter::run` in `bald-output-content` copies a section into a shared buffer through raw pointers, which Aeneas cannot
  translate. So `Touches`, `Relocated.copied` and `Relocated.stored` are assumptions about it.
* The tables that the loop reads. For a static executable, `Section::new` takes
  [those of the section's own file](../verification/aeneas/ApplyImage.lean) (`new_settled`), and in GNU mode an ordinary symbol gets its address from
  them (`static_known`). That they hold what the earlier stages decided is an assumption. A merged symbol gets the address of
  the copy of its fragment, by [resolve_exact](../verification/aeneas/MergeLookup.lean): the caches in
  `bald-output-apply-merge` never change an answer. This is not joined to the loop's theorem, which takes what `Lookups` returns
  as an assumption: `MergeState` holds its cache by `&mut`, which Aeneas cannot translate. Also assumed are the slow path for a
  merged global symbol (`global_section_value`) and what discarded symbols get.

Two parts of the crate do not matter for the claim, since they are only for debug sections: the shares of one huge
section (`parts.rs`), and tombstones.

## Static links and audits

With Lean 4.36.0, Python 3.11+, GNU binutils and GCC on Linux x86-64,
start at the repository root.

```sh
export LEAN_PATH=$(mktemp -d)
(cd verification && python3 ../scripts/compile-lean.py --deps --exe LinkReferenceMain --exe LinkCfaReplay LinkReferenceProofs)
ref="$LEAN_PATH/LinkReferenceMain"
python3 verification/link_reference.py "$ref"
# Include production Bald when built.
cargo build --locked -p bald-elf --no-default-features
python3 verification/link_reference.py "$ref" --bald target/debug/bald-elf
python3 verification/link_reference_layout.py "$ref" --bald target/debug/bald-elf
python3 verification/link_pic.py "$ref" --bald target/debug/bald-elf
```

For a direct link, supply a new output filename. Options may appear
among the input files. The linker refuses words after `--`, because GNU ld ignores them. Write `./-x` for a
file called `-x`. You may mix
objects, regular and thin GNU archives, [BSD archives](#bsd-archives) and explicit groups. By default a consecutive
run of lazy archives forms one search group. Use `--start-group` and
`--end-group` to set boundaries explicitly. [A mixed group](#mixed-archive-groups)
can contain ordinary objects, whole archives and lazy libraries. It can
rescan an earlier archive when a later input introduces a dependency.
The search closes at the end of the group. Repeat an
archive to search it again for newly required names. This differs from
linkers that keep lazy definitions for later backward references.

* `-e NAME` or `--entry=NAME` overrides the script entry point.
  With neither option nor script entry, the reference uses `_start`.
* Each `-u NAME` or `--undefined=NAME` requires a definition. The entry
  and all required names participate in archive extraction and survive GC.
* `-T FILE`, `-TFILE`, `--script FILE` or `--script=FILE` supplies a
  [placement script](#script-placement). Multiple files can contribute
  `SECTIONS` blocks to a link.
* `-L DIR` and `--library-path=DIR` add search directories for script
  and library inputs. `-lname` searches for `libname.a`, and `-l:file`
  uses the given filename. Only the explicit directories are searched
  for libraries. The reference does not use the system library path.
* Each `--defsym=NAME=VALUE` defines an absolute symbol. Values are unsigned
  ELF64 integers in decimal (no leading zeros) or hexadecimal with a `0x`
  prefix, without spaces. A name that would need quotes is an error, as in GNU ld. Duplicate strong definitions fail.
* `--whole-archive` loads every member of subsequent archives at
  that point in the object list. `--no-whole-archive` restores lazy
  extraction. Both switches keep their effect across group boundaries.
  Regular objects are unaffected by these switches. Section GC still applies.
* `--fortran-common` lets later archive members override COMMON with
  strong definitions. `--archive-mode=gnu` considers earlier archive
  members in the same group too, and excludes function providers for
  these upgrades. In this mode each ungrouped archive is a separate
  search, so circular dependencies may require an explicit group.
  `--no-fortran-common` restores ordinary lazy extraction, the default.
  The last extraction option takes effect.
* `--gc-sections` enables collection. `--no-gc-sections` disables it.
  The last such option takes effect. The default retains all sections.

```sh
"$ref" -o fresh start.o functions.o
"$ref" -o cycle start.o --start-group left.a right.a --end-group
"$ref" -o again --archive-mode=gnu start.o left.a right.a left.a
"$ref" -o ordered start.o helpers.a extra.o --start-group left.a right.a --end-group
"$ref" -o full start.o --whole-archive plugin.a --no-whole-archive helpers.a
"$ref" -o custom -e boot -u hook --gc-sections --defsym=limit=0x80 start.o libhelpers.a
"$ref" --check fresh start.o functions.o
ld.bfd -static -o other start.o functions.o
"$ref" --audit other start.o functions.o
strip --strip-all -o stripped other
"$ref" --audit-stripped stripped start.o functions.o
```

After editing the inputs, use `--repair PREVIOUS -o NEW` to run
[the incremental writer](link-history.md#incremental-elf-writes-in-lean).
For example, the following commands update the first file above.

```sh
"$ref" --repair fresh -o updated --gc-sections start.o functions.o
"$ref" --check updated --gc-sections start.o functions.o
python3 verification/link_static_repair.py "$ref"
```

The CLI reads the previous file and executes a sparse queue in memory.
It counts stores before writing the complete result to a new path.
A failed link leaves the previous file alone. The same option works
with the runtime profile, AArch64, RISC-V and explicit program headers.

Ordinary static x86-64 links automatically [pool eligible strings and
constants](#mergeable-strings-and-constants) marked `SHF_MERGE`.
`--check` derives the same layout from the inputs and checks the reference
directory and live bytes. It ignores unused padding.

`--audit` recovers addresses from an unstripped
executable, then checks the actual load map, entry point, relocations
and ordinary bytes. A surviving label can anchor several
contributions. The audit follows address-bearing relocations from
known bases to locate anonymous targets. It then checks every repeated
local name at its expected offset. A SIZE field gives no address.
An absolute byte or halfword can represent a negative or unsigned value.
The audit checks these fields once both ends are known. It follows
signed PC8 and PC16 references to recover anonymous contributions.
For an unlabeled contribution, [the section audit](../verification/LinkSectionAudit.lean)
can also recover an address from a unique, complete output section.
Other sections of the same input can have symbols. The output must
match the name, type, flags, alignment, extent and mapping. Two
allocated sections with that name remain ambiguous, even if one has
the expected size. All load, relocation and byte checks still run.
This handles a SIZE-only use or an isolated cycle when the directory
survives. A stripped file or part of a packed section can still lack
an anchor. The constructor can link such inputs. The lower
level [verifyAt](../verification/LinkReferenceSpec.lean) accepts an
explicit placement witness, independently of symbol table recovery.

Two objects can each have a local function named `dummy` and give it
a different weak alias. If one alias loses, the [local symbol
audit](../verification/LinkLocalAudit.lean) can eliminate a row
already accounted for by the other input. It requires a unique remaining
local function or object with matching name, type and nonzero size.
The entire contribution must fit in the indicated output section with
matching permissions. [Tests](../verification/link_reference_local_rows.py)
include two unaccounted rows and changed sizes and section indices.

GNU ld can omit an empty writable section and its local object labels,
as with GCC's `.tm_clone_table`. In x86-64 static executables the
[empty section audit](../verification/LinkEmptyLocal.lean) requires
the section name and all of those labels to be absent. One other
empty input with the same section name and alignment must define
a surviving global object at the aligned end of a mapped writable
section. The audit checks references against that address.
[Tests](../verification/link_reference_empty_local.py) cover GCC and
custom names, including damage to the surviving symbol and section.

Use [`--audit-stripped`](../verification/LinkReferenceStripped.lean)
when checking just the load image. It needs neither output symbols
nor section headers. The input entry symbol's offset and the executable's
entry address give the first section base. From there the audit follows
address-bearing fields, then checks the same load map and all the same
live bytes as `--audit`. A placement script can supply addresses for
otherwise unreachable contributions, including anonymous data addressed
through script symbols. The stripped audit cannot check published names.
The regular audit never switches to stripped mode on missing or damaged
metadata.

Long archive chains can reveal just one new address per round.
[Address recovery](../verification/LinkHints.lean) shares the live
relocations and resolved symbols across rounds and indexes the addresses
known at each step. The proof preserves the order of inferred addresses
even if two uses disagree. The audit still checks every field, including
a [call back into an already located member](../verification/link_reference_lazy.py).

## Compact relocations and implicit addends

For x86-64 static links, the [input reader](../verification/LinkStaticRelocations.lean)
accepts ELF64 RELA, REL and LLVM's experimental SHT_CREL (0x40000014).
An object selects its encoding through the section header. Archive
lookup still uses the original member and symbol indices. Only selected
members have their relocation payloads decoded. This happens before
GOT and runtime detection.

The [compact decoder](../verification/LinkCrel.lean) checks the record
count, offset scale, signed deltas and exact end of the stream. When
the header omits addends, the reader uses the signed field in the
original target section, as for REL. For example a PC-relative load
normally has an addend of -4. Treating it as zero would read four
bytes past the requested address.

The reader appends ordinary RELA rows to a private copy and keeps each
section number, target and symbol index. The [proofs](../verification/LinkCrelProofs.lean)
cover the record trace, sign extension and readback of every expanded
row. The usual field and layout checks then apply. Other readers
reject selected compact tables they cannot expand.

The [tests](../verification/link_reference_crel.py) compare equivalent
objects, exercise long deltas, GOT addressing, regular and thin archives,
and reject damaged streams and changed load displacements.

## Objects without symbols

GNU `as` can produce a data-only relocatable with no symbol table.
[The reader](../verification/RelrObjects.lean) accepts this for ELF64
when no section needs the missing table. The object must have no
relocation tables, section groups, dynamic symbols, extended symbol
indices or nonzero section links. A present symbol table still needs
its null entry and a valid local/nonlocal partition.

[The proof](../verification/LinkReferenceAnonymous.lean) shows that
such an input declares no definitions or references and cannot answer a
lazy archive request. A regular input or a whole-archive member can
still contribute bytes. A reference to a named section range can retain
those bytes during GC. The full audit can locate anonymous data in a
unique complete output section with matching name, flags, type and size.
It checks the file mapping, alignment, permissions and actual bytes.
The stripped audit still needs a reachable address.
[Tests](../verification/link_reference_anonymous.py) cover stripped
objects, GNU archives and thin archives.

## Mixed archive groups

A regular input in a group can introduce new references and supply
definitions. Each member under `--whole-archive` acts as a regular input.
A lazy library retains its unused members until the group closes.
A build system can emit an empty group when it has no libraries for
a target. The delimiters then add no inputs and do not interrupt a
run of ordinary archives. A `--whole-archive` inside still affects the
following libraries.

```sh
"$ref" -o app --start-group first.a caller.o second.a --end-group
```

Suppose `caller.o` calls `answer`, and both libraries define it.
The default demand order can extract it from `first.a` when the object
arrives. With `--archive-mode=gnu`, the initial scan reaches `second.a`
before rescanning `first.a`. Within one archive GNU ld goes on after the
member that it loaded, so a later member can load before an earlier one and
its weak definitions win. [The reader](../verification/LinkReferenceMixedGroup.lean)
keeps the original file slots through these searches, including for
COMMON upgrades. File and archive-member patterns in a script still
select the original inputs.

A group can contain another group. In demand order every earlier
library is already settled when the next input arrives, so nesting has no
effect. In GNU mode a pass over a group reads each library in turn, and
settles it before the next one. Passes repeat until one adds nothing. An
inner group closes on every pass over the outer one, so the nesting can
decide between two definitions. LLD rejects a nested `--start-group`. In GNU mode Bald
flattens it, and also a `GROUP` script inside a group, so it can load members in another
order than GNU ld and pick another definition.

Like LLD, the reference refuses `--start-lib` inside a group. It ignores a list without objects.

A text file among the inputs is a library script, such as glibc's
`libm.a`. [The reader](../verification/LinkReferenceScriptSource.lean)
replaces it by the inputs that it names with `INPUT`, `GROUP` and
`AS_NEEDED`. It follows `INCLUDE` and `SEARCH_DIR`, and refuses a script for another
machine. Like GNU ld, it first reads the whole script with the files that it includes. The directories of
`SEARCH_DIR` come after all others, count for later inputs too, and are ignored with `-nostdlib`. GNU ld reads the words of these scripts with rules of their own, so
[the grammar](../verification/LinkReferenceLibraryScript.lean) takes only
those that mean the same everywhere. Its `GROUP` becomes a nested group if the script is in one.
The literal reader checks decimal `ASSERT` conditions. Any other command is an error.

For a library script such as one found through `-l`, the ELF validators
`LinkReferenceCompare` and `SystemLinkMeaningMain` also check
[constant assertions](../verification/LinkReferenceAssertionWords.lean), including in
`INCLUDE` files. The reference linker and the translated library reader keep their original grammar.
The validators first try that grammar unchanged. For an expression they accept decimal
and `0x` integers, parentheses, `+ - * / %`, comparisons, `&&` and `||`.
Both operands must have values, even for logical operators. Every intermediate
must be in `[0, 2^63)`. A zero result fails with the script's message.
Names, layout queries, ambiguous leading zeros, division by zero, comments within
expressions and conditions longer than 512 bytes are outside this extension.

[`command_machine`](../verification/LinkReferenceAssertionProofs.lean) relates the
decoded assertion to the parsed tokens and GNU-mode 64-bit operations, preserving the
message and following commands. [The controls](../verification/library_assertions.py)
compare GNU ld and Bald and check damaged outputs too.

[The proofs](../verification/LinkReferenceMixedProofs.lean) show that
mandatory inputs stay in order and that the live rows and unused archive
rows together contain each original occurrence exactly once. At closure
no remaining member can satisfy a pending demand under the chosen rules.
[The fixtures](../verification/link_reference_mixed.py) exercise both
search orders, thin libraries, index-free whole archives, script
`GROUP` directives, duplicate definitions and stripped image audits.

## Lazy archive payloads

The x86-64 static linker reads the ELF headers and symbol declarations
of every member of an ordinary or thin archive. It checks the entire
index, including entries for members that no input requests. It then
decodes sections and relocations for regular objects and extracted
members. A whole archive selects every member.

This lets a freestanding program use a division helper from `libgcc.a`
even if another member has relocations outside the static profile.
Requesting that other member still triggers the relocation error.
The [tests](../verification/link_reference_lazy.py) compile 128-bit
division with GCC, link against the installed archive and run the
result from Lean, GNU ld and Bald. They also check group rescans,
an unsupported relocation in a dormant member and damage to an
unused index entry.

For ordinary extraction, [the queue](../verification/LinkArchiveQueue.lean)
keeps strong references in demand order and finds the first file
defining each name as needed. Once a member is selected, each name it defines
is supplied. This includes names whose first archive provider is
a different file. The [selection proof](../verification/LinkResolve.lean)
shows that the queue gives the same ordered list as removing each
member and restarting the search. The two COMMON upgrade policies
still search in archive order. They filter out satisfied requests
using the live definitions for each key.

[Loading](../verification/LinkReferenceLoading.lean) proves that
selection sees the same objects before and after decoding. Every selected
file slot uses the full reader. An unselected slot contributes no parts.
[Origin](../verification/LinkReferenceOrigin.lean) follows each selected
slot back to its input bytes.

The [archive scan](../verification/LinkReferenceSequence.lean) uses
declarations to decide which files participate in GOT, TLS and unwind detection.
A dormant member containing TLS, a GNU IFUNC definition or an executable
stack request cannot change the profile of the executable. Its symbols
still have to match the archive index. A selected TLS file activates
the existing runtime reader. A selected resolver uses the
[static library planner](#static-c-library-programs). A selected
executable stack request still fails the static checks.

[`indexed_selection`](../verification/LinkReferenceLoading.lean) relates
the preliminary declaration list to the selected files.
[`inspected_inputs`](../verification/LinkReferenceInput.lean) covers every
regular object and selected member. [The tests](../verification/link_reference_catalogue.py)
exercise mixed archives in both ordinary and thin form. A separate
freestanding check linked `getpid` from the system glibc `libc.a` and used
`--eh-frame-hdr` to audit the resulting frame records with and without
symbols. That example supplies its own entry point and exit syscall.

A freestanding Rust `.rlib` can contain ELF metadata objects alongside
the compiled code. The metadata objects occupy physical slots even when
they export no symbols. [The Rust cases](../verification/link_reference_rust_archive.py)
link an actual `no_std` library both lazily and as a whole archive, check
the result with and without symbols and verify that excluded metadata
and embedded LLVM bitcode stay out of the image. GNU ld 2.42 treats
the missing `.note.GNU-stack` in the metadata members as a request for
an executable stack when every member is included. That GNU whole-archive
fixture requests `-z noexecstack`. Both audits reject a copy with the
execute bit set on `PT_GNU_STACK`.

## BSD archives

The [reader](../verification/LinkReferenceBsd.lean) accepts 16-byte
header names with trailing spaces and the `#1/` names that LLVM writes
inline in BSD and Darwin archives. The member size includes the inline
name and any name padding. A whole archive can omit the map.

Little-endian `__.SYMDEF` and `__.SYMDEF_64` indexes list symbols in
member order. Their `SORTED` variants list them in bytewise name order.
The [sorted reader](../verification/LinkReferenceBsdOrder.lean) checks
the string offsets independently because the names can still be stored
in member order. Both formats check every provider against the physical
member headers, even for members left in the archive.

[The header proofs](../verification/LinkReferenceBsdProofs.lean) follow
the chain of members through the end of the file and locate each ELF
payload. [The order proofs](../verification/LinkReferenceBsdOrderProofs.lean)
recover the ranlib records and show that matching a sorted index preserves
the first eligible provider of each name. [Tests](../verification/link_reference_bsd.py)
cover both widths, repeated weak definitions, whole archives, group
rescans and corrupt maps. GNU ld expects a GNU symbol index for ELF
inputs, so the BSD comparisons use Bald in LLD mode.

[The edit history](../verification/link_bsd_history.py) keeps two
definitions of the same helper in one archive. It changes the winner
by reversing their order, switches index widths, then shifts every
live member by growing a dormant member's name. It audits the previous
file against each new archive, checks fresh and incremental Bald images,
compares sparse Lean output with the complete fresh file and executes
the results. Removing both definitions must preserve the previous image.
Restoring the archive must give a null hit. Run it with the
[thin archive histories](link-history.md#reproduction).

## Thin archives

Build a thin archive with `ar rcsT lib.a obj/helper.o`. The command line
accepts it wherever an ordinary GNU archive can appear. Relative member
paths resolve from the archive's directory. Paths must be UTF-8.
Each distinct path is read once per archive occurrence, including paths
for dormant members. As with object files, use trusted inputs.

The [thin reader](../verification/LinkReferenceThin.lean) walks the
60-byte headers without skipping external payload sizes. Rebuilding an
object can change its size without changing the map. Changing its exports
requires rebuilding the index. A GNU `/offset:origin` reference must point
to a member header in a regular archive. The reader walks that archive
from its first member to validate the origin.

[Thin.providers](../verification/LinkReferenceThinProofs.lean) relates
each file slot to the external snapshot, physical header offset and ELF
declarations. [Thin.raw_map](../verification/LinkReferenceIndex.lean)
checks the physical index against all of those declarations in order.
The proofs start with the archive and external file bytes. Path resolution
and file system access happen at the CLI boundary.

## Thread-local storage

The [runtime image builder](link-tls.md) supports x86-64 local-exec
TLS, including zero-filled storage and cross-object definitions. The
front end selects it for TLS inputs or with `--runtime`. The other
access models [relax to local-exec](link-pic.md#relaxed-tls-access) first. Use `--check`
for the generated layout. Both [TLS audits](link-tls.md#auditing-a-different-tls-layout)
also accept independently linked images. With `-T`, the template and
code must obey the script at the candidate's header size. The executable
must install FS before accessing TLS.

When the same link uses GOT references or `-static-pie`, the
[combined PIC planner](link-pic.md#local-exec-tls-and-unwind-indexes)
can also compact frames and build the unwind index. Use `--check` or
`--repair` for this combination. The TLS and unwind audits currently
cover the ordinary runtime layout.

## Static visibility

Internal, hidden and protected globals resolve by name across regular
objects and selected archive members. For each spelling, internal takes
priority over hidden, then protected, then default. This includes
undefined references and losing definitions, even when GC drops their
sections. A local with the same name and a member left in the archive
have no effect. Private callback boundaries and explicitly hidden script
assignments stay hidden.

GNU `objcopy --localize-hidden` can leave the original visibility
on local definitions. Explicitly localizing a protected name can do
the same. The [reader](../verification/LinkObjects.lean) accepts these
inputs. A local definition remains private to its object, and the
writer clears its visibility byte. The full audit also accepts the
original tag, as preserved by GNU ld. It checks repeated labels on
merged data and absolute constants with their multiplicities, so two
coincident slots cannot borrow a single input tag. The
[localization tests](../verification/link_reference_localized.py) cover
objects, archives, GC and changes to the output visibility bytes.

The [visibility proof](../verification/LinkReferenceVisibility.lean)
relates the emitted `st_other` byte to symbol slots in selected files.
`--audit` accepts an internal or hidden symbol localized by the external
linker if it retains that visibility. GNU script localization can also
clear `st_other` for explicitly hidden names. The history certificate
reader still requires default visibility.

The reference preserves the winning ELF binding in `.symtab`. This
includes `STB_GNU_UNIQUE` for object definitions in ordinary sections,
as used by GCC for C++17 inline variables. COMDAT selection happens
first. Surviving unique definitions follow the strong definition rules,
including duplicate errors. Like GNU ld, the reference replaces an
earlier weak object with a unique definition. LLD keeps the first of the
two, so in LLD mode the reference refuses a name that has both
(`LinkOptions.ranked`).

The [ELF header proof](../verification/LinkReferenceReadback.lean)
reads back the GNU OS ABI byte when the image publishes a unique symbol.
An unused archive member or collected definition cannot set that byte.
The [binding cases](../verification/link_reference_bindings.py) exercise
archive extraction, visibility precedence and C++ COMDAT selection.
The [static cases](../verification/link_reference_static.py) include
freestanding GCC and Clang programs.

## Static symbol versions

For a selected x86-64 definition such as `answer@@V2`, references to
`answer` and `answer@V2` both reach the default version unless another
input defines one of those names. A definition
of `answer@V1` answers only that version. The [selection pass](../verification/LinkReferenceSequence.lean)
validates the physical archive index before adding [lookup names](../verification/LinkStaticVersion.lean).
Only selected inputs contribute default versions to the final link.
Two selected defaults with different version tags for one base name
are rejected.

The [input adapter](../verification/LinkStaticInputs.lean) preserves
member origins for script selectors. It resolves references under the
default definition's full spelling. The original input files stay
unchanged. For an affected object the [private copy](../verification/LinkStaticSpellings.lean)
extends the string table and redirects symbol names. The
[readback proof](../verification/LinkStaticVersionProofs.lean) checks
the original symbol indices and attributes, local spellings and
non-symbol payloads, including relocation records.

GNU ld and LLD join these names differently when several inputs define
them. `--flavor ld.bfd` and `--flavor ld.lld` select one linker's rules,
as in the [dynamic linker](link-dynamic.md). [Bindings](../verification/LinkStaticBinding.lean)
decides which spellings share a definition.

* LLD always joins `answer` to `answer@@V2`. It keeps `answer@V2` apart,
  so a default alone does not satisfy an explicit request.
* GNU ld follows the order of the inputs. A weak default does not replace
  an earlier definition of `answer` or `answer@V2`. A strong default
  replaces earlier weak ones. Once joined, a later strong definition of
  either name overrides a weak default. The first default also folds into
  an earlier strong `answer@V2`, even if the default is weak.
* The GNU flavor also selects `--archive-mode=gnu`. It rejects a
  tentative `answer` next to a weak default, and one object that defines
  several of these spellings. GNU ld has further rules for both.
* Without a flavor, the linker uses the GNU rules but rejects a request
  that LLD would bind to another definition. `bindings_agree` states this
  for every admitted request. A request that LLD would leave undefined is
  accepted only if joining all three names gives the same definition.

On 2026-12-22 all three choices were compared with GNU ld 2.42 and LLD
18.1.3 on 4,197 links with up to six definitions, one per object. Every
accepted link reached the expected definition. Only the tentative
mixtures above were rejected where GNU ld linked. Bald's LLD mode
accepts an explicit request that only a default satisfies. The LLD
flavor rejects it, so it cannot check those Bald outputs.

LLD can also publish several versions under one bare name. The [static audit](../verification/LinkStaticLabels.lean)
accounts for all those rows by address, binding, type, size and
visibility. The [tests](../verification/link_reference_versions.py)
cover direct and archived definitions, thin archives, mixed groups,
entry points and two versions in one executable. Shared-library
version tables belong to the [dynamic linker](link-dynamic.md).

## Undefined symbols and live references

[Resolution](../verification/LinkResolve.lean) uses all strong undefined
declarations for archive search. A member can be extracted by a reference
that section GC later removes. Retained data from that member still
belongs in the image.

[The final check](../verification/LinkObjects.lean) requires a definition
for every explicit root and every live strong use. An unresolved reference
in a collected section, an excluded section or a losing COMDAT does not
prevent linking. A live weak reference can resolve to zero only when
all selected declarations of that name are weak. Dormant archive members
cannot change this decision. [Tests](../verification/link_reference_live.py)
cover archive demand, discarded references and forced roots.
For [history replay](link-history.md), a live use with no definition is
a resolution failure. An otherwise resolved use whose storage was
discarded has a separate diagnostic. It cannot justify accepting a
rejected edit as an unresolved symbol.

## Excluded sections

`SHF_EXCLUDE` removes a section from the static image before GC. It takes
precedence over `SHF_GNU_RETAIN`. An excluded section cannot create a
live relocation or supply storage for a reference from another section.
The linker still reads its symbol declarations and validates archive
indices. [The proof](../verification/LinkReferenceAttributes.lean)
excludes these sections from the origins of retained contributions.
[Tests](../verification/link_reference_excluded.py) cover code, data,
BSS and ordinary and thin archives.

## ELF section groups

A regular object or an archive member can contain an `SHT_GROUP` with
flags zero or `GRP_COMDAT`. Reaching one member of a surviving group
keeps the other selected members during section GC. Relocations from
those members can in turn keep other sections alive.

An unnamed local `STT_SECTION` signature takes the name of the
section it identifies. The section must exist and have a nonempty
name. This handles the `.stapsdt.base` groups in the system
`libsupc++.a` and `libstdc++.a` archives. A freestanding probe used
both atomic helpers from these libraries. Lean, GNU ld and Bald
produced executables that returned 42 and passed both audits.

Only COMDAT groups compete by signature. Two ordinary groups with the
same signature survive independently, even alongside a COMDAT with that
name. The [reader and proofs](../verification/LinkReferenceGroups.lean)
distinguish the flag words in the physical group headers. Unknown flags,
out-of-file members, duplicate membership and missing `SHF_GROUP` bits
are errors. [Tests](../verification/link_reference_groups.py) exercise
both orders, GNU and thin archives, GC and a relocation from a sibling.

### GNU linkonce sections

[The reader](../verification/LinkOnce.lean) recognizes older x86-64
`.gnu.linkonce.*` sections without `SHF_GROUP`. The first selected
copy of an exact name wins. Text, read-only data, initialized data
and BSS with the same suffix have independent names. If a copy of
`.gnu.linkonce.t.X` loses, its `.gnu.linkonce.r.X` table is discarded
with it. That association only affects duplicate selection.
When the winner is a single-member COMDAT, the reference and Bald
also drop the orphaned table. GNU ld can retain it and report an
unresolved symbol used solely by the table.

A single-member COMDAT with signature `X` can represent the same
definition. The GNU comparison uses the first copy of each kind.
The section types must match, as must the nonempty multiset of
non-section symbols, including name, binding, type and visibility.
A later discarded copy cannot supply a different matching symbol set.
[The proofs](../verification/LinkOnceFacts.lean) trace these extra
keys back to the original input rows and check where each discarded
section came from.

[First-match tables](../verification/LinkFirst.lean) locate a companion
by its full section name and a COMDAT by the first file with its
signature. [The selection proofs](../verification/LinkResolve.lean)
show that these lookups produce the same claims as an ordered scan,
and that tracking signatures in a set preserves the order and
multiplicity of discarded section IDs.

[Tests](../verification/link_reference_linkonce.py) compare GNU ld
and Bald in GNU mode in both orders, with GC, thin archives and
incompatible definitions. LLD and Bald in LLD mode diagnose duplicate
strong definitions in the mixed and legacy-only cases.

## Extended section indices

The [ELF64 reader](../verification/RelrObjects.lean) accepts extended
numbering on relocatable inputs and large static executables for x86-64,
AArch64, RISC-V, LoongArch64 and PowerPC64LE. An `e_shnum` of zero takes
the section count from section zero's `sh_size`. An `e_shstrndx` of
`SHN_XINDEX` takes the name-table index from its `sh_link`. Counts
and indices must use the ELF escape encoding at and above `0xff00`.

For symbols, `SHN_XINDEX` selects the corresponding 32-bit word in
the unique `SHT_SYMTAB_SHNDX` table linked to the symbol table.
The word must be zero for every other symbol. A real section numbered
`0xfff1` or `0xfff2` can coexist with absolute and COMMON symbols.
[The proofs](../verification/LinkReferenceExtended.lean) check the
word's position and extent and prove that exactly the high physical
indices require the escape. [File-qualified IDs](../verification/LinkIndex.lean)
keep all physical section indices separate across inputs.

[The GNU assembler fixture](../verification/link_reference_extended.py)
links two physical sections at those reserved values and references
code in section 65,537. It exercises archives, GC, stripped audits and
damaged escape fields. With Clang, the
shared name table can remain at a low index while the count escapes.
The fixture also strips an object with more than 65,536
sections. With GC, the reference, Bald and GNU ld retain its anonymous
`packets` data for a live `__start_packets` reference. LLVM LLD 22.1.8
drops the data and reports an undefined symbol with its default GC.

[The cross-architecture checks](../verification/link_arch_extended.py)
link the same call through both short and extended directories. Each
input also contains an absolute symbol and a COMMON allocation. The
audit checks both complete and stripped outputs from each linker.

The [static writer](../verification/LinkReferenceElf.lean) chooses
the escape fields independently. Once allocated section indices reach
`0xff00`, it also writes `.symtab_shndx`. Each symbol gets one word,
including a zero word for every ordinary or absolute symbol.
[The directory proofs](../verification/LinkReferenceDirectory.lean)
account for the additional table. [The symbol proofs](../verification/LinkReferenceIndexWords.lean)
recover the same physical index from the two fields.

[The boundary test](../verification/LinkReferenceExtendedOutput.lean)
checks the count, name index, and symbol thresholds separately. An
end-to-end test with 65,540 distinct data sections and a reference to
the last one produced 65,546 directory entries. GNU `readelf` recovered
that data symbol in section 65,540, the entry in section 65,541 and an
absolute symbol with value 42. The executable returned 42.

## Allocated ELF notes

On x86-64 a regular object or extracted archive member can supply
read-only, four-byte-aligned `SHT_NOTE` sections named `.note` or
`.note.*`, including `.note.ABI-tag`. [The reader](../verification/LinkNote.lean)
checks the record lengths, owner terminators and padding extents.
[The proofs](../verification/LinkReferenceNoteProofs.lean) follow the
records through selection and section GC to a packed `SHT_NOTE` section,
a `PT_NOTE` view and its load segment. A valid `.note.gnu.build-id` from
a partial link identifies that earlier file and is dropped. GNU property
notes use the separate merge rules below.

[The audit](../verification/LinkReferenceNoteAudit.lean) accepts a
`PT_NOTE` spanning several sections. It locates each payload only at a
record boundary, checks the read-only mapping and prevents two groups
from claiming the same bytes. With a directory it checks the named
sections too. [Tests](../verification/link_reference_notes.py) include
coalescing, lazy selection, mixed property and ABI notes, a partial
link, corrupted records and images with the section directory removed.
Scripts can place these records with [explicit program headers](#explicit-program-headers).

An ordinary note can use x86-64 static RELA fields in its descriptor.
The [reader](../verification/LinkObjects.lean) and `Notes.source`
check that each entire field belongs to one descriptor. Lengths, owner
names, types and alignment padding remain fixed. The audit locates a
record by its fixed bytes, then checks each relocated value against
the selected definitions and mapped addresses. The tests include a
pointer, a relative address and a size in the second record, all naming
a definition pulled from an archive by the note alone.

## GNU x86 properties

The [reader](../verification/LinkProperty.lean) accepts a
`.note.gnu.property` with sorted, unique descriptors. The ELF64
reader checks each payload width and its eight-byte padding.
The section can have `SHF_ALLOC` or zero flags. Rust archive metadata
members such as `lib.rmeta` can carry the latter form. Both forms must
pass the same descriptor and alignment checks. One section can hold
several complete notes, as in some `libc.a` members. As in GNU ld, a
file unites the words of its own notes, `FEATURE_1_AND` included, and
its last stack size wins. The
linker merges the notes of regular objects and extracted archive
members before section GC. A file whose code is collected still counts.
Linker-defined symbols and generated script data cannot change the result.

* `GNU_PROPERTY_X86_FEATURE_1_AND` keeps a bit such as IBT or SHSTK
  only when every selected file sets it.
* `GNU_PROPERTY_STACK_SIZE` keeps the largest 64-bit request.
  An explicit zero still publishes a descriptor. This note leaves
  `PT_GNU_STACK` permissions unchanged.
* `GNU_PROPERTY_NO_COPY_ON_PROTECTED` has a zero-length payload.
  The descriptor survives if any selected file supplies it.
* `GNU_PROPERTY_1_NEEDED`, `FEATURE_2_NEEDED` and `ISA_1_NEEDED` keep
  every requested bit.
* `FEATURE_2_USED` and `ISA_1_USED` combine bits only when every file
  has the descriptor. Both earlier x86 compatibility encodings for
  ISA requirements and usage follow the same NEEDED and USED rules.

As in GNU ld, the linker omits zero bitmasks and an empty note. With a nonempty result
the generated program table includes `PT_NOTE` and `PT_GNU_PROPERTY`
for the same read-only bytes. An explicit `PHDRS` block can request
both views. The [audit](../verification/LinkReferencePropertyAudit.lean)
checks both headers, the load mapping and the merged words even when
stripped. A full audit also matches the named `SHT_NOTE` section.

The [proofs](../verification/LinkReferencePropertyProofs.lean) relate
selected files to their inputs, characterize the merge bit by bit
within and between files, and read back the emitted bytes. The [tests](../verification/link_reference_properties.py)
use GCC and Clang control-flow protection, thin archives, script data
and damaged notes. The tests compare the stack maximum in both input
orders and check the upper 32 bits independently. GNU ld provides
the comparison images for descriptors that LLD and Bald omit.

## Tentative definitions

`SHN_COMMON` accepts the usual `STT_OBJECT` and GNU assembler's
`STT_COMMON` encoding. The [declaration proof](../verification/LinkReferenceDefinitions.lean)
restricts the latter to global tentative definitions. Both encodings
share a single allocation with the maximum requested size and alignment.
The reference publishes an allocated object like GNU ld. The audit also
accepts an allocated `STT_COMMON` row, as emitted by LLD and Bald when
the first request uses that type. The [COMMON cases](../verification/link_reference_common_types.py)
check coalescing in both orders, archive extraction, strong overrides
and type corruption.

On x86-64, `SHN_X86_64_LCOMMON` (`0xff02`) requests large storage.
[The allocation rule](../verification/LinkResolveCommon.lean) keeps
the size and alignment maxima independent of the code model. If every
selected request for the name is large, place the allocation in
`.lbss` with `SHF_X86_64_LARGE`. Any ordinary request keeps the shared
object in `.bss`, even if the large request supplies both maxima.
A strong definition still supersedes the allocation. The processor
tag is distinct from physical section `0xff02` read through `SHN_XINDEX`.

[The large COMMON tests](../verification/link_reference_large_common.py)
run GCC `-mcmodel=medium -fcommon` code directly and from an archive.
They check mixed declarations in both orders, GNU assembler's
`STT_COMMON` variant, script placement and stripped output with GNU ld
and Bald. LLVM LLD 22.1.8 reports the GCC symbol as absolute at its
alignment value, so these comparisons use GNU ld for the external result.

A size of zero still defines an address. The reader keeps empty
PROGBITS and NOBITS contributions addressed by a named symbol, a section
symbol or a C identifier section name. It accepts zero-size COMMON with a positive power-of-two alignment.
The [placement checks](../verification/LinkReferenceSpec.lean) require
an aligned address below the ELF address limit. An empty contribution
can sit just outside a load because it has no bytes. The layout witness
uses file position zero for these endpoints, including in stripped
audits. Section headers retain their actual offsets.
[Tests](../verification/link_reference_empty_symbols.py) check addresses,
alignment, archive extraction and a zero-size request coalesced with a
larger definition.

## Mergeable strings and constants

The [static x86-64 producer](../verification/LinkReferenceMerge.lean)
automatically pools eligible read-only contributions marked `SHF_MERGE`.
The [`unmarked_apart` proof](../verification/LinkReferenceEntityImage.lean)
shows that unmarked inputs keep distinct storage, even when their
bytes match. If no input is marked, `unmarked_layout` proves the entry
pass preserves the whole job. The [layout proof](../verification/LinkReferenceMergeProofs.lean)
then gives the same layout and ELF directory as the core writer,
including section indices and symbol rows.

`SHF_MERGE` permits pooling and never requires it. The
[rule](../verification/LinkReferenceSharing.lean) pools a read-only section
with literal bytes, a positive `sh_entsize` that divides its size and,
for strings, a zero final character. Every other section is copied whole.
This covers writable, zero-filled, ordered and thread-local sections,
strings that contain pointers, and unterminated strings. GNU ld accepts
all of these, and so does Bald in GNU mode. LLD rejects writable ones and
unterminated strings, as does the LLD mode of Bald.
Executable `.rodata` is still an error.

An ELF section can carry `SHF_STRINGS` on its own. GNU assembler's
`"aS"` and `"awS"` data sections keep separate copies of equal strings,
including writable copies. GNU as 2.42 leaves `sh_entsize` zero there.
[The proof](../verification/LinkReferenceAttributes.lean) follows each
literal byte through the load map, whatever the flags. The
[tests](../verification/link_reference_string_units.py)
exercise 3-, 16- and 32-byte characters, corrupt the terminator and
compare repaired images with fresh links when `SHF_MERGE` changes.

A complete contribution can also fit inside a longer one. For example,
`"lo\0"` fits inside `"hello\0Lean\0"`. The inputs must agree on flags
and entry sizes. The shared address must respect both the entry width
and the input's alignment. Differently named `.rodata.*` inputs can
share storage. The reference uses the host section's name.

Fixed-width constants can contain static relocations. Two pointer
tables can have identical input bytes and refer to different symbols.
[The entry pass](../verification/LinkReferenceEntityProofs.lean) keeps
a contribution with such fields intact. The [sharing proof](../verification/LinkReferenceSharingProofs.lean)
requires separate storage for it. Both audits check the relocated
values and the surrounding literal bytes. [Tests](../verification/link_reference_relocated_constants.py)
cover direct inputs and archive extraction under GC, including an
image in which one pointer was copied over another.

A placement script controls the position of each contribution.
Scripted links and runtime images, including TLS and compacted unwind
data, keep separate copies.

Bald compares only the bytes within an output section, so the string `"abc"`
and the constant `0x636261` get one address, as do equal strings
of `.lrodata.one` and `.lrodata.two`. Both audits accept this for two whole
contributions of equal size and bytes at the same place in the file and in memory
(`SameBytes` in the [sharing check](../verification/LinkReferenceSharing.lean)). The
[Lean producer](../verification/LinkReferenceMergeProofs.lean)
continues to require equal flags and entry widths for every alias.

Two ranges may overlap within one physical copy. The arrays `[3, 42]`
and `[42, 6]` can use the first and last two entries of `[3, 42, 6]`.
Their relative displacement must be the same in the file and memory.
The [overlap tests](../verification/link_reference_subranges.py) check
both linkers and reject a matching byte sequence beginning partway
through a four-byte entry.

After archive extraction, COMDAT selection and GC, the producer considers
longer contributions first, then stronger alignments. It packs the physical
copies and computes each omitted copy's address and file offset inside
its host. Linker-defined values come from the resulting load map. The
[image proofs](../verification/LinkReferenceEntityImage.lean) connect
successful construction and `--check` to that map, including when the
linker supplies named section boundaries. The
[symbol proof](../verification/LinkReferenceMergeSymbols.lean) reads
each retained alias label back from its host's output section, including
its shifted value, size, binding and visibility. The
[producer tests](../verification/link_reference_pooling.py) exercise
wide strings, alignment and repeated constants. Clearing just
`SHF_MERGE` on one input moves `_end` by a page in the boundary test.
Each layout passes `--check` only with its own inputs. Both audits infer
sharing from the candidate's placement and accept a producer that keeps
separate copies of mergeable inputs.

Freestanding GCC and Clang programs can use the same local name for
different constants. The full audit compares every retained local row,
including the number of copies with the same name and address. A linker
can omit a temporary local `.L*` name on a mergeable section. This covers
untyped labels of size zero and sized objects contained in a mergeable
string section, such as Clang's `.L.str` for a RIP-relative load.
The audit still has to recover the address and verify all the bytes
and references.

The [sharing check](../verification/LinkReferenceSharing.lean) removes
redundant literal writes from a physical plan, leaving symbol resolution
and relocation operands intact. Each original field must appear in that
plan, with the same width, address, file offset, target and addend.
The check looks up each contribution's address once before comparing
ranges. It indexes physical writes by file offset. `containsFields_iff`
proves that querying the index compares the complete fields and gives
the same result as looking up each field in the list of writes.
The [proofs](../verification/LinkReferenceSharingProofs.lean) recover
each original input byte from loaded memory and show agreement with
an unshared link. The [tests](../verification/link_reference_sharing.py)
cover GNU ld's suffix sharing, Bald's repeated constants, stripped
executables and altered inputs that would require separate storage.

### Independent merge entries

Two files can both contain `"shared"` between different neighbors.
The [entry pass](../verification/LinkReferenceEntities.lean) can give
each string or fixed-width constant its own address and store the
common string once. Both audits try the original contributions first,
then recover individual entry addresses if needed. This allows other
linkers to reorder the entries.

The pass runs after GC. Each entry needs a live address reference.
All labels must be local and fit within one entry. A string ends at a
whole zero code unit, so a zero byte inside a wide character does not
split the string. An entry's alignment is the greatest common divisor of
the section alignment and the entry's original offset.
Public arrays, labels spanning entries and sections with ambiguous
references keep their original internal layout. Script placement and
generated named section ranges also keep contributions intact.

For a relocation to a section symbol, the addend selects a byte in the
original section. PC-relative fields count the distance to the next
instruction as part of it, as in GNU ld, LLD and Bald. For a local label,
the addend applies to the moved label. An address at the end of the section
moves with its last entry.
The [entry checks](../verification/LinkReferenceEntityLink.lean) verify
the boundaries, symbol resolution and transformed fields. The
[byte proofs](../verification/LinkReferenceEntityProofs.lean) recover
each input byte and the relocated references from loaded memory. The
[symbol proofs](../verification/LinkReferenceEntityRows.lean) read back
shifted local labels and generated load boundaries. The
[tests](../verification/link_reference_entities.py) include GCC and Clang
objects in thin archives, repeated constants, empty and wide strings,
interior pointers and damaged symbol rows.

## Linker-defined symbols

The ordinary static CLI tries [the core linker](../verification/LinkReferenceInput.lean)
first. If it needs a missing boundary, it uses definitions from regular
files, selected archive members and `--defsym` before supplying any names
itself. Both strong and weak references can request a boundary. A weak
reference alone cannot extract an archive member. The runtime TLS path
does not supply these symbols.

| Names | Value in the final load map |
| --- | --- |
| `__ehdr_start`, `__executable_start` | Address of the mapped ELF header |
| `etext`, `_etext`, `__etext` | Highest end of a nonempty executable load |
| `edata`, `_edata` | Highest end of a load's nonempty file-backed range |
| `__bss_start` | Start of the first writable zero-fill tail, or the initialized end if none exists |
| `end`, `_end` | Highest end of a nonempty load in memory |

With `--flavor` the reference leaves out the names that the linker of that mode doesn't define
([Lacking](../verification/LinkReferenceLacking.lean)): `__dso_handle` in GNU mode, and `__etext`, `__tdata_start` and
`__GNU_EH_FRAME_HDR` in LLD mode. A weak use of one is zero, and a strong one is an error. LLD also makes `__bss_start` zero if
`--gc-sections` leaves no `.bss`, so the reference refuses that name in LLD mode with `--gc-sections`.
[A test](../verification/link_reference_modes.py) uses each name weakly and strongly in both modes. The claim about Bald is in GNU mode.

Ends are exclusive. They include any padding inside a load. A trial
link establishes the layout. The final pass publishes absolute symbols
and checks that boundary values and the selected input slots are stable.
The [proofs](../verification/LinkReferenceBoundaryProofs.lean) recover
the original unresolved names, the generated rows in the output table
and the bytes of each live use, including PC-relative and size fields.

The audits use the candidate's program headers. The regular audit also
checks the published values, accepting section-relative labels and the
local header aliases used by GNU ld and Bald. A script can give these
names other meanings. For example, GNU ld can round `_end` up to the next
page after a text-only image. [The boundary tests](../verification/link_reference_boundaries.py)
check that such a mismatch fails the audit.

### Freestanding C++ image identity

GCC and Clang can register a static object's destructor with
`__cxa_atexit` using the address of `__dso_handle`. A regular object
or an extracted archive member can supply the handle. Otherwise LLD, and the
reference without `--flavor=ld.bfd`, supply a hidden symbol at the ELF header. This
provides an image identity without allocating storage. GNU ld requires
the startup object for a strong reference.

[The proof](../verification/LinkReferenceHandleProofs.lean) connects
the unresolved request to the symbol's value and visibility in the
output. [The tests](../verification/link_reference_handle.py) run a
constructor, register a destructor and invoke it from a freestanding
entry point with each source of the handle.

### Empty IPLT relocations

Freestanding x86-64 startup code can walk a range of indirect function
relocations using `__rela_iplt_start` and `__rela_iplt_end`. Files that
define an indirect function use [another planner](#ifunc-tables), so the
ordinary static linker has [no IFUNC winners](../verification/LinkReferenceIpltProofs.lean).
After normal archive selection, it supplies any missing, referenced
endpoints as hidden absolute symbols. Both point at the ELF header,
so an entirely synthesized range has no entries. This rule applies
without a placement script and leaves input definitions in place.

The [tests](../verification/link_reference_iplt.py) compare ordinary,
weak and archive-provided definitions. GNU ld uses the end of the
header load rounded up to eight bytes, even when the last note is
only four-byte aligned. Its default script can localize existing
definitions. The full and stripped audits check the relocated
addresses against the load map. Two equal but misplaced endpoints
fail that check.

### Weak probes for a dynamic table

The x86-64 entry code in musl can take the address of a weak hidden
`_DYNAMIC` to tell whether a loader supplied a dynamic table. An ordinary
static executable has no `PT_DYNAMIC`. With no script, if all selected
requests are weak and there is no winning definition, the
[static resolver](../verification/LinkReferenceWeakDynamic.lean) uses
zero for this address. It leaves the name out of the output directory.
A strong declaration, including a command-line root, still needs a
definition. Static PIE has a dynamic table and cannot use this fallback.

[The proof](../verification/LinkReferenceSectionProofs.lean) checks the
original declarations, the selected file slots, the internal zero base
and the absence of a published assignment. The full audit also accepts
an undefined weak symbol or a localized hidden declaration with zero
value and size. [Tests](../verification/link_reference_weak_dynamic.py)
use direct and PC-relative fields, corrupt the references and symbol
rows, and repair links as a real definition appears and disappears.

For a [fixed x86-64 GOT link](../verification/LinkPicFixed.lean), a
startup object can read the same weak address directly and through
a slot. The linker computes requested load boundaries and empty
callback ranges after placing the GOT. It repeats this step if direct
relaxation fails. [The proof](../verification/LinkPicFixedProofs.lean)
accounts for the derived assignments and checks that neither the
selected files nor the boundary values changed. [Tests](../verification/link_reference_got_bounds.py)
corrupt the displacement, the slot and the published symbol separately.

GNU ld can rewrite a RIP-relative `movq` of an unresolved weak address
even under `--no-relax`. This includes GCC's transactional memory hooks
and the absent dynamic table. With relaxation enabled, the
[fixed executable audit](../verification/LinkPicDirectLoad.lean) can
also check direct loads of selected definitions and measured section
endpoints. A GOTPCREL load can become `lea`. REX_GOTPCRELX can also
become a sign-extended immediate move. The [proof](../verification/LinkPicDirectLoadProofs.lean)
checks the input bytes, register encoding and target eligibility.
[Weak symbol tests](../verification/link_reference_weak_load.py)
distinguish an explicit zero definition from an unresolved name.
[Direct load tests](../verification/link_reference_direct_load.py)
cover archives, callback bounds, stripped files and prefixes.

The [GOT reader](../verification/LinkPicSections.lean) also resolves
nonempty callback arrays and C-named sections. A stripped image can
reveal a group through a direct displacement or the contents of the
referenced slot. A full image has to supply matching section headers
and symbols. The final link rechecks every group member, its offset
and the overall extent. [Tests](../verification/link_reference_got_arrays.py)
call constructors from a regular file and an archive in priority order,
then check a C-named table and a discarded reference under GC.

A [fixed GOT audit](../verification/LinkPicSharing.lean) can also
check shared or reordered strings and constants. Subdivision leaves
the keys and addends of GOT operations intact and skips members of
named ranges. [The proof](../verification/LinkPicSharingProofs.lean)
requires every logical field to appear in the verified physical image.
For example, GNU ld can use the last byte of `/dev/null` as an empty
string. The [test](../verification/link_reference_got_merge.py) checks
that byte along with an independent GOT pointer and its target.

### Named section ranges

A freestanding C program can collect entries from several translation
units in a section with an ASCII C identifier for its name. For example,
an entry declared with `__attribute__((section("hooks"), used))` contributes
to the range from `__start_hooks` through the byte before `__stop_hooks`.
Each endpoint is supplied only on demand. The range includes alignment
gaps. Code, read-only or writable data and zero-fill storage are supported.

The [resolver](../verification/LinkReferenceSectionNames.lean) first
searches for ordinary definitions of both names. An archive member
containing a `hooks` section alone cannot cause extraction. With
`--gc-sections`, a live reference to either generated endpoint retains
every selected member of that section. This also works for chains or
cycles between tables. A reference from unreachable code has no effect.
Lean treats an explicit `-u __start_hooks` as a request for the entire
table, even without a relocation. External linkers can retain fewer
members in that case.

In an ordinary static link without a script, a weak reference to
`__start_hooks` or `__stop_hooks` can also refer to a missing table.
If no selected object contributes `hooks` or defines the requested
name, a [weak-only request](../verification/LinkReferenceAbsentProofs.lean)
uses address and size zero. A selected empty section still has an
address. A strong declaration or `-u` requires a real resolution.

The full audit accepts an omitted name or an undefined weak symbol
with zero value and size. Both audits check the resulting relocation
bytes. [The tests](../verification/link_reference_absent.py) cover
GCC and Clang tables, thin archives and repairs as the table appears
and disappears.

The [range check](../verification/LinkReferenceSectionBounds.lean)
requires one output section of the same name containing exactly those
inputs. A script can move it. Pooling leaves its members separate.
Lean publishes absolute symbols with protected visibility unless a
hidden declaration takes precedence. The full audit also accepts
section-relative symbols and checks their section index, size and
value against the actual output section. GNU ld can omit a zero-size
section and attach its boundary symbols to another allocated section.
In that case a matching live pointer or a separate input label must
confirm the address. Both audits check the
contribution addresses and bytes. A stripped audit needs a reachable
address-bearing use of an endpoint or member. A size field or a
`NONE` relocation can retain a group without revealing its location.

The [selection proofs](../verification/LinkReferenceSectionProofs.lean)
connect requested names, archive selection, GC roots and packed extents.
The [image proofs](../verification/LinkReferenceSectionImage.lean)
read the emitted symbol and relocated bytes even when unrelated
constants share storage. The [tests](../verification/link_reference_sections.py) compare
GCC and Clang programs under Lean, GNU ld and Bald and reject altered
section headers, symbol values, table data and references.

### Constructor and destructor arrays

An ordinary static x86-64 link can collect three types of ELF function
pointer arrays. A freestanding entry point can call the pointers between
the start and exclusive end addresses. The program controls when the
callbacks run. No C startup objects are required.

| Section | First pointer | Past the last pointer | Usual traversal |
| --- | --- | --- | --- |
| `.preinit_array` | `__preinit_array_start` | `__preinit_array_end` | Forward |
| `.init_array` | `__init_array_start` | `__init_array_end` | Forward |
| `.fini_array` | `__fini_array_start` | `__fini_array_end` | Backward |

The [reader](../verification/LinkArrays.lean) requires the matching ELF
section type, writable allocated data, a whole number of eight-byte
pointers, alignment at most eight and an entry size of zero or eight.
It accepts decimal priorities from 0 through 65535 with up to five
digits for constructors and destructors. For example, `.init_array.102`
and `.init_array.00102` have the same priority. The linker puts numbered
entries in ascending priority order followed by unnumbered entries.
Equal priorities preserve input order. The output uses eight-byte
alignment and entry size.

The [legacy reader](../verification/LinkLegacy.lean) converts GNU
`.ctors` and `.dtors` pointer lists into `.init_array` and
`.fini_array`. A suffix of `65434` gives priority 101 by subtraction
from 65535. Unnumbered lists follow numbered ones.
[Each pointer](../verification/LinkReferenceLegacyProofs.lean) moves
to the opposite end of its own list, using its original byte offset
even when the relocation records are out of order. Each slot must have
one symbolic `R_X86_64_64` relocation. Literal words, CRT sentinels and
named positions are outside this conversion.

[Clang tests](../verification/link_reference_legacy.py) run
`-fno-use-init-array` objects directly and through thin archives.
The separate translated history check needs the original relocation
offsets and excludes lists that require reversal.

Each selected array survives `--gc-sections` and retains its callbacks
even without a reference to either endpoint. An array alone does not
extract an archive member. The linker supplies hidden absolute endpoints
on demand after ordinary symbol resolution.
The [full audit](../verification/LinkArrayAudit.lean) also accepts the
local symbols emitted by GNU ld and Bald. It checks the typed array
header and uses it to locate anonymous pointers. Stripped audits need a
reachable address as for other section ranges.

With `-T`, each nonempty family must occupy one dense output with
its canonical name. In particular, a location counter advance cannot
insert padding between the callback pointers. The script controls
order. For example, the following sorts the numbered initializers
before collecting unnumbered ones.

```ld
.init_array : {
  __init_array_start = .;
  KEEP(*(SORT_BY_INIT_PRIORITY(.init_array.*)))
  KEEP(*(.init_array))
  __init_array_end = .;
}
```

For equal numeric priorities, GNU script order compares the names
and then preserves input order among identical names. `REVERSE`
can wrap the priority sort. The [priority proof](../verification/LinkReferenceScriptPriority.lean)
establishes numeric order and stability among identical names. The
typed-header and dense-vector proofs cover both ordinary and scripted
placement. The full audit uses the script's pointer order and checks
each address against the typed header. The runtime profile accepts
arrays with explicit endpoints. The [scripted array tests](../verification/link_reference_script_arrays.py)
execute GCC and Clang initialization and finalization loops, including
reversed priorities, and audit changed pointers and section metadata.

Startup code can name all three ranges even when some are
[empty](../verification/LinkReferenceEmpty.lean). If no contribution
survives archive and COMDAT selection, the two generated endpoints
are equal. Lean uses the first executable load. Bald in LLD mode
can use the first byte of `.text` after a leading `.init`. The
[auditor](../verification/LinkReferenceEmptyAudit.lean) computes the
startup extent including alignment and checks the recovered placements
of both sections. [Tests](../verification/link_reference_init_anchor.py)
move all four symbol and reference values together by one byte.
The auditor also accepts LLD's header address and GNU ld's convention
of placing empty ranges at the start of writable data, after any
earlier arrays. Without a writable load it computes
the corresponding address from the ends of text and read-only data.
One convention must account for every generated empty array and IPLT
endpoint in the image, including in a stripped audit.

The [input and ordering proofs](../verification/LinkReferenceArrayProofs.lean)
cover retention, numeric priorities, ties and emitted ELF section types.
The [image proofs](../verification/LinkReferenceArrayImage.lean) show
that the pointer arrays have no padding and recover eight-byte pointers
from their input relocation and symbol slots. The
[empty range proofs](../verification/LinkReferenceEmptyProofs.lean)
establish absence, equal addresses and hidden symbol rows. The
[tests](../verification/link_reference_arrays.py) run GCC and Clang
programs with and without callbacks in a thin archive and reject
exchanged pointers, incorrect endpoints and malformed headers.

### Split startup routines

The x86-64 C startup files put the beginnings of two routines in
`crti.o` and their return sequences in `crtn.o`. A caller can name
`_init` and `_fini` without naming either return sequence. After
archive extraction and group selection, the linker keeps all executable
`.init` and `.fini` fragments through section GC. A suffix such as
`.init.extra` does not qualify. The program must still call the routines.

The [automatic layout](../verification/LinkReferenceStartup.lean)
places each routine's fragments in input order. It emits one-byte
x86 NOPs between aligned fragments, so execution can reach the next
instruction. The profile accepts ordinary executable flags and alignment
up to a page. The [file order proof](../verification/LinkReferenceStartupProofs.lean)
keeps these writes within the file and separate from every input field.
[`startup_byte`](../verification/LinkReferenceMergeProofs.lean) reads back
each instruction in the checked file.

With a placement script, only adjacent fragments of the same routine
in the same output get NOPs up to the next natural alignment. An
explicit advance beyond that point retains the script's padding.
The [declared-load proofs](../verification/LinkReferenceScriptStartup.lean)
locate each instruction inside its output and separate it from
zero-filled gaps.

A [full audit](../verification/LinkStartupAudit.lean) of the automatic
layout uses the unique executable section for each routine and checks
its extent. A stripped
audit needs a path to its first fragment. Both follow references from
the continuations and check complete NOP sequences, including the
longer encodings used by GNU ld and Bald. The
[tests](../verification/link_reference_startup.py) run the installed
C startup files, extract an anonymous continuation from a thin archive,
repair a shortened prologue and reject traps in the alignment bytes.
For scripted images both audits replay the output groups, including
renamed outputs and explicit `PHDRS`. The runtime audit uses the
complete layout before checking ordinary code, TLS and frame records
separately. The renamed-output comparison runs Bald in GNU mode.
In LLD mode Bald uses the output name to choose the fill and can
emit trap instructions when the name changes.

## Link-order metadata

With `-fpatchable-function-entry=4,2`, GCC and Clang can place an
address in `__patchable_function_entries` for each function. The
`SHF_LINK_ORDER` flag and `sh_link` associate each record with an input
section in the same object. A record can hold data, code or zeroes. Its
owner can be any allocated section, including an empty or thread-local
one or another record. Cycles are an error. A zero `sh_link` means that
the record has no owner, and it follows the others as in LLD.

Notes and constructor arrays with this flag are unsupported. An array
already has an order, by priority, which can conflict with its owners'.
A mergeable record keeps its place and is never pooled.
GNU ld, LLD and Bald pool it and lose the order.
LLD and Bald sort a table by where its owners were before those were
sorted themselves, so a chained table can come out in the wrong order. GNU ld
gets this right, but leaves zero-filled records in input order.

Keeping a function keeps its selected records through section GC.
A record without an incoming pointer can disappear with its function.
If a live record would lose its owner the link fails. Packed records
follow the order of their owners, even if the record headers occur in
reverse. A script can reorder the owners. The planner checks the
resulting order of each table after applying its selectors.

[The proofs](../verification/LinkReferenceOrderProofs.lean) recover
the input association, find a surviving owner, establish the sort
order and read both output headers back. `followed` states that each table
of an ordinary layout has the final order of its owners. The reference writes the
output index of the first sorted record's owner to `sh_link`. GNU ld
can keep the association of the first input record instead. The
[full audit](../verification/LinkOrderAudit.lean) checks the linked
section's mapping, orders records by observed owner addresses and
checks the table extent. As with other anonymous data, a stripped audit
requires enough incoming references to recover every address.
[Tests](../verification/link_reference_link_order.py) cover both
compilers, archive extraction, scripts, GC and corrupt associations.

## Packed layout

The [section reader](../verification/LinkObjects.lean) groups labels and
relocation tables by input section. [The grouping proof](../verification/LinkBuckets.lean)
preserves every row in file order, including multiple relocation tables
for the same target. For a section with relocations, the reader marks
the byte positions of the fields once and copies only the remaining
literal bytes. The proof of `completeSites_indexed` covers ordinary
fields and the separate SIZE records of the history checker. It keeps
overlapping writes visible to validation. A [dense table test](../verification/link_reference_dense.py)
checks unaligned addresses, displacements, symbol sizes and the bytes
between them.

[The relocation plan](../verification/LinkPlanIndex.lean)
indexes section bases once per layout. Lookup still returns the first
base for a repeated ID and the same default for a missing ID. Coverage
checks still reject duplicate placements. These optimizations apply
automatically when Lean compiles the linker.

The [image checks](../verification/LinkReferenceSpec.lean) use those
same bases to validate each contribution. When sorted byte ranges
are disjoint, that establishes the separation check for the whole
image. Only overlapping ranges need the [sharing rules](../verification/LinkReferenceSharing.lean)
for aliases and pooled entries.

A `PT_LOAD` with zero file size contributes no file bytes. GNU ld
can place the offset of such a BSS segment inside the ELF header.
[The mapping proof](../verification/RelrMapping.lean) still requires
disjoint virtual ranges including zero-fill tails and disjoint nonempty
file ranges. [The regression](../verification/link_reference_bss_load.py)
audits a COMMON allocation with both full and stripped outputs, then
checks that supplying a file byte or overlapping memory is rejected.

GNU `strip --strip-section-headers` can remove trailing file padding
from an LLD image. For an over-aligned BSS load the least file offset
congruent to the virtual address can then be past EOF. The
[static audit](../verification/LinkReferenceSpec.lean) requires a live,
nonempty NOBITS input inside that load with matching permissions.
The alignment must come from that input or its scripted output.
[`WideBss.owner`](../verification/LinkReferenceSpec.lean) recovers
the live input in either case, using the script plan's permutation of
the selected inputs. [`Mapping.past_bss`](../verification/LinkReferenceRuntime.lean)
proves the offset is exactly `p_vaddr % p_align`, the file size is zero
and every byte of the mapped range reads as zero. The
[tests](../verification/link_reference_wide.py) reject a later
congruent offset, a false alignment, a missing file byte and an
unrelated load claiming the same reservation.

The default [section planner](../verification/LinkReferencePacking.lean)
collects equal input names with matching permissions, storage type,
link-order and large-section flags. Each group preserves input order
except for the numeric priorities of
[function pointer arrays](#constructor-and-destructor-arrays) and the
owner order of [link-order metadata](#link-order-metadata).
Other dotted names stay distinct. Frame records keep individual headers
for the audit. Within each class, inputs aligned above a page form
a separate group, leaving ordinary siblings together. File-backed inputs
aligned above 64 KiB start their own sections and fresh loads, so large
virtual gaps consume no file space. NOBITS has no alignment cutoff.
Each section starts at its strictest alignment and each contribution
still gets its own aligned address and relocation base.

The [overlap check](../verification/LinkReferenceSeparation.lean)
sorts a copy of the address ranges and checks consecutive neighbors.
For equal starts, shorter ranges come first. The proof covers empty
ranges too and establishes the same pairwise condition in input order.
[File field validation](../verification/LinkLayout.lean) uses the same
algorithm on file offsets and widths. This matters for large instruction
sections, where every unrelocated byte is a separate literal. Sorting
the ranges leaves the writes in their original order.

The [compiled planner](../verification/LinkReferenceBuckets.lean)
indexes eligible inputs by output name, flags, storage type, note status
and whether alignment exceeds a page,
then walks the [ordered inputs](../verification/LinkArrayOrder.lean) to
consume each group at its first occurrence. The map's iteration order
cannot affect the file. The
`compiled` theorem proves equality with the filter-based planner and
enables the compiler to substitute the indexed implementation.

The [definition index](../verification/LinkDefinitionIndex.lean)
groups candidates by name after selection, group removal and COMMON
allocation. Each lookup sees the original order of definitions.
The writer folds the binding rules over each bucket. The
[validator](../verification/LinkPlanIndex.lean) independently searches
for the first strong definition and falls back to the first candidate.
It builds the buckets once per plan. The equality proofs compare both
lookups with the original list searches.
[Output labels](../verification/LinkReferenceElf.lean) keep every
local row. For equal global rows the [deduplication proof](../verification/LinkUnique.lean)
shows that a set used for membership preserves the first occurrence.
The [audit](../verification/LinkAudit.lean) indexes candidate labels
by name while retaining every row for the ambiguity and offset checks.
It computes archive selection once for all labels. The
[`forLabels` proof](../verification/LinkAudit.lean) shows that the same
definitions, visibility and symbol lookup apply to every row.

[Runs](../verification/LinkReferenceRuns.lean) group sections by load
permissions, putting initialized data before NOBITS. A load ends its file
image at the last initialized byte. Alignment gaps before BSS and all
subsequent zero storage use only virtual memory. The next load after
a zero-fill tail begins on a fresh page. Read-only NOBITS gets a separate
load even at ordinary alignments. Over-aligned writable BSS follows ordinary
writable BSS in its own load. The planner skips the gap before that load.
[`zero_load`](../verification/LinkReferencePadding.lean)
proves that the emitted load has zero file size and every byte in its
memory range reads as zero, including gaps between sections.
The [TLS profile](link-tls.md) uses the same packing for ordinary
sections after its separate template.

In GNU mode, Bald's [default placement](../crates/bald-layout-builtin-reuse/src/gaps.rs)
keeps the empty data cursor for `_edata` and starts a load containing only
over-aligned BSS at its first reservation. With `_edata` at `0x402000`
and BSS aligned to 32 KiB at `0x408000`, the load can use file offset
zero even if the executable is smaller than 8 KiB.

The [coalescing proofs](../verification/LinkReferenceCoalescing.lean)
show that each eligible class appears in exactly one output section,
with all occurrences in the order above. If alignments fit within a page,
the default layout uses at most one payload load per class. It places
read-only file bytes first, then read-only zero storage, executable code
and writable data. Including the header mapping and GNU stack,
`program_bound` allows five headers plus one for read-only zero storage
when present.
With any NOBITS alignment and file-backed alignments up to 64 KiB,
`load_order` and `zero_program_bound` allow at most eight headers.
For larger alignments, [`wide_program_bound`](../verification/LinkReferenceCoalescing.lean)
allows one more header per initialized input aligned above 64 KiB.
Whenever two loads share a rank, the first section of the later load
must contain such an input. Counting these inputs separately also
covers repeated section names.
[`file_bound`](../verification/LinkReferenceFileBound.lean) bounds
the file size of each default payload load by the initialized bytes
plus at most 65,535 bytes per initialized contribution. The same
[bound on the entire payload](../verification/LinkReferenceFileBound.lean)
holds from the end of the page-rounded headers to the start of
the output tables. In `file_end_bound` the first contribution starts
aligned, leaving its full 65,535-byte allowance for rounding the end
of the load to a page. A zero-only load consumes none of this budget.
The header counts add one per output note section and two when
[GNU x86 properties](#gnu-x86-properties) survive.
For scripts with generated headers,
`maximal` proves that every load boundary separates a pair of sections that cannot share
a load under the ordering and gap rules.

## Script placement

This section covers freestanding static executables and ROM images. [System
links](system-link.md#placement-scripts) run the scripts of all other output,
and also those that the stages here cannot read.

The [script adapter](../verification/LinkReferenceScript.lean) uses the
[standalone interpreter](dyn-script.md) in GNU mode. For example, save
this as `placement.ld` and run
`"$ref" -o app -T placement.ld start.o helpers.o`.

```ld
SECTIONS {
  . = 0x410040;
  .boot : { *(.text) }
  .calls : { *(SORT_BY_NAME(.text.*)) }
  . = ALIGN(4096);
  .constants : { *(.rodata*) }
  . = ALIGN(4096);
  .rw : { KEEP(*(.data.keep)) *(.data*) }
  .zero : { *(.bss*) }
}
```

The [script reader](../verification/LinkReferenceScriptSource.lean)
expands `INCLUDE` at its position in the script. It checks the current
directory, then the search directories, but like GNU ld not the including
file's directory. A cyclic include, or nesting beyond 64 files, fails.
`SEARCH_DIR` adds a search directory. `INPUT` adds files at the script's
position among the command-line inputs. `GROUP` gives archives and
regular objects a joint search. One `STARTUP` file can go first. Target declarations
`OUTPUT_ARCH`, `OUTPUT_FORMAT` and `TARGET` must agree with the actual
machine. The reader accepts the little-endian ELF64 targets supported
by the linker.

[Composition](../verification/LinkReferenceScriptCombine.lean) joins
multiple `SECTIONS` lists and keeps surrounding assignments in source
order. For example, the included file can contain output descriptions
and the archive can supply their input sections.

```ld
SEARCH_DIR("build")
STARTUP(start.o)
GROUP(-lplatform -lboard)
SECTIONS {
  INCLUDE layout.inc
}
```

An augmenting block can move one or more output descriptions with
`INSERT BEFORE` or `INSERT AFTER`. For example, supply this script
before a second `-T` script whose `.text` catches all code.

```ld
SECTIONS {
  .cold : { KEEP(*(.text.unlikely.*)) }
} INSERT AFTER .text;
```

[Selection](../verification/DynScriptInsert.lean) happens in source
order. The move changes placement order before evaluation. The
[proof](../verification/DynScriptInsertProofs.lean) identifies the exact
eligible slots for each rule when input IDs are unique. Moves preserve
the command inventory. A missing anchor fails the link. With only
augmenting blocks, the [built-in layout](../verification/LinkReferenceScriptCombine.lean)
provides code, read-only data, frame, TLS, callback, data and BSS anchors
with page-aligned permission changes. [Comparisons](../verification/link_reference_insert.py)
cover overlapping patterns, grouped outputs and repeated insertions.

The [source tests](../verification/link_reference_sources.py) exercise
full and stripped replay, changes to included files, and invalid targets.

The static front end accepts [entry and archive directives](../verification/LinkReferenceScriptRoots.lean)
alongside `SECTIONS`. For example, a startup routine can call into an
archive and request a separate registration record by name.

```ld
ENTRY(firmware)
EXTERN(registry)
```

An explicit `-e` wins even when it names `_start`. For repeated `ENTRY`
directives, GNU archive mode takes the last and the default mode takes
the first. `EXTERN` accepts one or more names separated by spaces or
commas. These names join the strong command-line roots before the first
archive search. The [proofs](../verification/LinkReferenceScriptRootProofs.lean)
identify the entry winner and show that a selected provider for an
external root survives section GC. The [C fixture](../verification/link_reference_roots.py)
uses GCC and Clang, an archive, a retained lookup table, hidden symbols,
a generated pointer table and three memory banks in one executable.


The location counter starts at zero. Automatic loads reserve a read-only
header mapping starting at 0x400000. Separate permission changes by pages.
A declared load with `FILEHDR PHDRS` can share its first page with the headers.
The final output address must meet the strictest input alignment.
Each output must have one storage type and permission class. Adjacent
compatible outputs share a load. An intervening unused page starts a
new load, so a large address gap costs no file space.

A leading `.data ALIGN(256) :` aligns the start address. GNU `BLOCK`
has the same effect in this position. Writing `.data : ALIGN(256)`
also changes `ALIGNOF(.data)` and the section header. If an output
has both attributes, put `AT(...)` before `ALIGN(...)`. GNU rounds
a requested minimum up to a power of two. The [alignment proof](../verification/DynScriptAlignment.lean)
shows this is the smallest suitable power. By default an output also
satisfies the strictest alignment of its inputs. The [tests](../verification/link_reference_output_alignment.py)
exercise data and BSS, an alignment larger than a page, in-body queries,
physical addresses and tampered ELF alignment fields.

Use `SUBALIGN(expr)` to replace the alignment of each selected input.
For example, `.packed : SUBALIGN(4) { *(.data.*) } =0xaabb` packs
the contributions on four-byte boundaries and fills the intervening
gaps. The expression can use constants and declared memory regions.
GNU rounds up as for `ALIGN`, with zero giving byte alignment. Write
`ALIGN` before `SUBALIGN` when using both. For an explicit start,
`ALIGN` still rounds the address and `SUBALIGN` determines the
section alignment.

The [input proof](../verification/LinkReferenceOrigin.lean) connects the
effective placement to each original ELF contribution and the matching
script rule. File selection and `SORT_BY_ALIGNMENT` use original input
alignment. Data directives stay at dot. The linker rejects an override
that would change the fixed alignment of an array or allocated COMMON.
The [differential tests](../verification/link_reference_subalign.py)
exercise both directions of the override, including BSS, relocations,
explicit program headers, stripped audits and repair after a script edit.

A `MEMORY` block can supply the addresses instead. Region origins and
lengths accept integer literals with optional K, M or G suffixes, arithmetic,
conditionals and queries on earlier banks. For instance, a RAM bank can
start at `ORIGIN(ROM) + LENGTH(ROM)`. The [expression reader](../verification/DynScriptBankExpressions.lean)
runs before section placement. A bound cannot depend on the location
counter, a later bank, an output section or a script-assigned symbol.

```ld
MEMORY {
  ROM (rx) : ORIGIN = 0x410000, LENGTH = 32K
  RAM (rw) : ORIGIN = 0x430000, LENGTH = 16K
}
SECTIONS {
  .boot : { *(.text*) } >ROM
  .payload : { *(.data*) LONG(LENGTH(RAM)) } >RAM
  .arena (NOLOAD) : { . = ALIGN(64); . = . + 8K; } >RAM
  limit = ORIGIN(RAM) + LENGTH(RAM);
}
```

An explicit `>ROM` selects the named bank. Without a name the
[first matching attribute list](../verification/DynRegionMemory.lean)
wins, using the actual selected inputs. Each bank advances independently.
A section with an explicit address must fit the same bounds. The packer
requires increasing, nonoverlapping output ranges, including across
region switches. The script can use the default headers or
[declare its own](#explicit-program-headers).

A `REGION_ALIAS("FLASH", ROM);` declaration between `MEMORY` and
`SECTIONS` makes `>FLASH` and `AT>FLASH` refer to the same cursor as
`>ROM` and `AT>ROM`. Use either name with `ORIGIN` and `LENGTH`.
Aliases may refer to earlier aliases. Duplicate names, shadowing and
unknown targets are rejected. The [alias proofs](../verification/DynScriptBankAliasProofs.lean)
show that declarations preserve the bank list and that cursor updates
are visible through every name for a bank.

The [bank proof](../verification/LinkReferenceScriptBanks.lean)
connects the script execution to the [translated cursor check](dyn-region.md).
Each accepted output, including padding, and every packed input inside
it fits a declared bank. The [memory tests](../verification/link_reference_memory.py)
exercise explicit and implicit choices, an exact fit, one-byte
overflows and stale region assignments. GNU ld associates a top-level
`ORIGIN` value with the preceding output or the first output before
any allocation. The audit also accepts the absolute association used
by Bald's default personality. `ABSOLUTE(ORIGIN(RAM))` forces the latter.

The script can keep a section's initial bytes at a different address
from the one its symbols and relocations use. For example, `>RAM AT>ROM`
places the data in RAM and advances a second cursor in ROM for the copy.

```ld
MEMORY {
  ROM (rx) : ORIGIN = 0x410000, LENGTH = 64K
  RAM (rw) : ORIGIN = 0x510000, LENGTH = 32K
}
SECTIONS {
  .text : { *(.text*) } >ROM
  .data : { *(.data*) } >RAM AT>ROM
  .bss (NOLOAD) : { *(.bss*) } >RAM AT>ROM
  copy_from = LOADADDR(.data);
  copy_to = ADDR(.data);
  copy_size = SIZEOF(.data);
}
```

For an expression, use `.data 0x510000 : AT(LOADADDR(.text) + SIZEOF(.text)) { *(.data*) }`.
An implicit following output can inherit the translation. A different
translation starts a new load even if the virtual addresses are
adjacent. `Region.translation` proves that every member of one run
uses the same difference between physical and virtual addresses.
The [load cursor](../verification/DynScriptLoad.lean) charges the GNU
load region for initialized bytes and excludes overlapping copy ranges.
A GNU `NOLOAD` output in RAM spends no space in a separate ROM bank.
`memory_outputs` also proves that the initialized extent, including
padding, fits the specified load bank.

[Mapping.physical](../verification/LinkReferencePhysicalProofs.lean)
reads `p_paddr` at the actual program table offset and stride, even
without section headers. It relates the entire requested output to
a load with the correct permissions and file or zero-fill coverage.
TLS and unwind audits check the physical addresses of `PT_TLS` and
`PT_GNU_EH_FRAME` too. The [tests](../verification/link_reference_load_addresses.py)
compare address queries, generated bytes, adjacent loads, mutations
and repairs. The [architecture tests](../verification/link_arch_script.py)
also exercise separate load addresses on AArch64 and RV64.

Section patterns support `*` anywhere in the name, `?`, bracket
lists and ranges, negation with `!` or `^`, and backslash escapes.
For example, `KEEP(*(SORT_BY_NAME(.data.a?[1-3].end)))` keeps, sorts
and consumes matching inputs. Quoted input and output names can include
punctuation. [Tests](../verification/link_reference_patterns.py)
compare addresses and GC results with GNU ld, LLD and both Bald modes.

File patterns select physical input occurrences. For example,
`KEEP(lib*.a:boot*.o(.text))` selects text from matching archive members.
`EXCLUDE_FILE(*test.o) *(.data .bss)` excludes those objects from
both patterns. Inside a list, `*(EXCLUDE_FILE(*test.o) .data .bss)`
excludes them from the next pattern only. A selector only examines
inputs already chosen by archive search. Use `EXTERN` or `-u` to request
a provider. Exact paths match regular inputs or archives, and unqualified
wildcards match object paths or member names.

[Origin tracking](../verification/LinkReferenceScriptOrigins.lean)
follows each physical member, including GNU long names and thin archives.
[The extraction proof](../verification/LinkReferenceScriptOriginProofs.lean)
pairs the bytes and the label at the same slot. For x86-64 a script
closes the last archive search before placement. Wildcards see selected
members in extraction order, including when a later member pulls in an
earlier one. The default and `--archive-mode=gnu` each use their own
search rules. [Tests](../verification/link_reference_file_rules.py)
cover both modes, GC, exclusions, generated data and stripped audits.
An automatically inserted orphan cannot take a slot claimed by a qualified
rule.

The [selector index](../verification/DynScriptIndex.lean) groups inputs
by exact names in source order. It also indexes exact `KEEP` patterns
before GC. The [placement proof](../verification/LinkReferenceScriptPool.lean)
shows that each match takes exactly the same inputs and leaves the same
remainder as filtering the original list. Consecutive exact selectors
share the index. A wildcard or combined selector partitions the remaining
inputs in order, so a later exact name cannot recover an earlier match.

The planner consumes live contributions in selector order, including
exact names, general wildcard patterns, sorting, overlapping selectors and orphan
insertion. A selector-only body with no matches emits no header.
Top-level assignments to `.` and output addresses can refer to earlier
sections. `ASSERT` can appear between outputs or inside a body.
The [empty-body proof](../verification/LinkReferenceScriptProofs.lean)
checks that assignments and tests still run when an optional selector
matches nothing. The output can publish equal start and end labels
and report zero through `SIZEOF` without adding a LOAD. The reference
associates its labels with the next allocated section, or the final
preceding one. The [audit](../verification/LinkAudit.lean) also accepts a
retained zero-size header with the original name and address. The
[tests](../verification/link_reference_empty_sections.py) check both
representations, changed owners and failed assertions.

An output with no matching inputs can still reserve writable zero-fill
storage. For example, this creates a 16 MiB range without adding 16 MiB
to the executable.

```ld
.arena 0x500000 (NOLOAD) : {
  lo = .;
  KEEP(*(.optional))
  . = . + 16M;
  top = .;
}
```

As in GNU ld, an output that only advances `.` defaults to NOBITS.
Use `(NOLOAD)` to request it explicitly. Initialized inputs and data
directives in a NOLOAD output are rejected. If a selector takes real
NOBITS inputs, advances add ordinary padding. Otherwise the
[adapter](../verification/LinkReferenceScriptData.lean) measures the
body with a zero-width marker and places a private retained NOBITS
input over the resulting interval. A zero-length reservation disappears
and the planner recomputes values that may depend on `SIZEOF_HEADERS`.
The [spacing proof](../verification/LinkReferenceSpacingProofs.lean)
shows the input covers exactly the distance advanced. The
[loaded-byte proof](../verification/LinkReferenceScriptDataProofs.lean)
gives zero and no file offset at every byte of the interval.
[Tests](../verification/link_reference_reservations.py) read and write
the endpoints and reject truncated, file-backed or read-only ranges.

[Script definitions](../verification/LinkReferenceScriptSymbols.lean)
can appear at top level or inside an output. For example, code can
reference all three names below, including the one-past-the-end label.

```ld
.payload : {
  begin = .;
  KEEP(*(.data.values))
  limit = .;
}
count = (limit - begin) / 4;
```

A compound assignment can change either a symbol or the location
counter. For example, `. += 3 * 4;` reserves twelve bytes. The
[same rule](../verification/DynScriptAssign.lean) handles `-=`,
`*=`, `/=`, `<<=`, `>>=`, `&=`, `|=` and `^=`. The `compound` proof
evaluates the right operand as a whole and uses the binding in scope
before the assignment. The [test](../verification/link_reference_assignments.py)
checks that a reference in machine code and a generated word both
use the final value.

Assignments run in order. A later assignment replaces an earlier
binding. A single assignment can also supply a forward reference.
Body labels carry the output section index in `.symtab`.
`ABSOLUTE(.)` captures the same address with `SHN_ABS`. GNU mode
also treats a bare number inside a body as a section offset. The
resolver reserves names before lazy archive search, computes values on
live contributions and repeats selection with the resolved values.
Both passes must agree on file slots, part IDs and all published values
and section associations. The [proofs](../verification/LinkReferenceScriptSymbolProofs.lean)
connect the final bindings to ELF symbol rows and loaded relocation
fields. The external audit looks up the associated output by name and
address, allowing the producer to number its sections differently.

`PROVIDE(name = expression);` supplies a default inside `SECTIONS`
or an output body. `HIDDEN` always defines its symbol. `PROVIDE_HIDDEN`
combines a default with hidden visibility. For example, a program can
override the start of a lookup table in a regular object or archive.

```ld
.table : {
  PROVIDE(table_start = .);
  KEEP(*(.lookup*))
  HIDDEN(table_end = .);
}
```

The [default resolver](../verification/LinkReferenceScriptProvide.lean)
searches the ordered inputs first. A weak reference, a command root
or a use in an active expression can request a default. `DEFINED` alone
cannot. Only the first offer for a name is eligible. An unused offer
never evaluates its right hand side. In the default archive mode an
active right hand side can pull a provider. With `--archive-mode=gnu`
it can use a selected definition or request another default after the
archive search. Use `-u` to require a provider during that search.
The [proof](../verification/LinkReferenceScriptProvideProofs.lean)
ties the final script to the requested names without a winning
definition. Installing them preserves the ordered input bytes and
selected objects. An unstable set of defaults fails the link.

The reference emits global hidden rows. The [audit](../verification/LinkAudit.lean)
also accepts localized script symbols. GNU mode applies the hiding
request even to an existing definition of a `PROVIDE_HIDDEN` name.
The [tests](../verification/link_reference_provide.py) compare both
modes, run the links and reject a hidden symbol made public.


Expressions can use `--defsym` and the [winning input definitions](../verification/LinkReferenceScriptGlobals.lean).
An absolute symbol has a value from the outset. An ordinary symbol gets
its address when the containing input is placed. `DEFINED(name)` can
test a selected global before placement. A local of the same spelling
or a definition in a dormant archive member does not count.
An unconditional reference in a symbol assignment, such as
`dispatch = handler;`, can extract an archive provider and retain its
section. A `DEFINED` test alone never does. Conditional arms, assertions
and data commands can use symbols already available at the point of
evaluation. Use `-u` to request additional providers.

Data commands emit little-endian values at the current position.
`BYTE`, `SHORT`, `LONG` and `QUAD` keep the low 1, 2, 4 or 8 bytes.
`SQUAD` also emits eight bytes on ELF64. They can appear before,
between or after inputs, or form an entire output. For example, this
table has an eight-byte pointer followed by a four-byte length.

```ld
.index : {
  index_ptr = .;
  QUAD(ADDR(.payload))
  LONG(SIZEOF(.payload))
}
```

The [adapter](../verification/LinkReferenceScriptData.lean) builds
one in-memory relocatable object with a retained, byte-aligned section
per directive. A first pass reserves the widths. The second writes the
values and requires them to agree with replay on the final inputs.
Only the resulting output name and explicit script symbols are published.
Generated data inherits the real inputs' permissions. A standalone
output defaults to writable PROGBITS in GNU mode. Data in a NOBITS
output and wildcards matching a private input are rejected.
The [proofs](../verification/LinkReferenceScriptDataProofs.lean)
relate the captures to the standalone interpreter, read back the encoded
values and recover the loaded bytes from the executable.
[Tests](../verification/link_reference_script_data.py) exercise truncation,
field corruption and producers with different header counts.
[AArch64 and RV64](../verification/link_arch_script.py) also load a word
through a script-defined label.

With no script, the [static x86-64 reader](../verification/LinkReferenceOrdinary.lean)
also accepts application-defined section names such as `.early.boot`
and `.parameters-2`. The default layout keeps the names and groups inputs
by type and flags. Only C identifier names request automatic
`__start_` and `__stop_` symbols. Reserved names such as `.eh_frame`
and `.init_array` still require their own formats.

GCC's medium code model can mark read-only data, initialized data and
BSS with `SHF_X86_64_LARGE`. Clang also sets it on code in `.ltext`
with `-mcmodel=large`, including non-PIC objects. The reference keeps
that bit in the
[output section header](../verification/LinkReferencePackedProofs.lean)
and keeps large and ordinary inputs in separate sections. The flag
does not change load permissions or relax relocation range checks.
[Compiler tests](../verification/link_reference_ordinary.py) exercise
both code models with GNU ld and Bald, including absolute references
to code and data in an archive member under section GC.

Scripts can select custom input names. For instance, `.tables : { *(.lookup*) }`
can collect read-only lookup tables from a regular object and a library.
The [input check](../verification/LinkReferenceScriptInputs.lean) uses
the original selectors before inserting orphans. By default, a script must name
custom inputs outside the standard families and C identifiers, including
those in archive members that stay dormant. An explicit orphan policy
also admits unmatched names so the linker can handle them after selection.
The same type and permission checks apply. PROGBITS can be read-only,
executable or writable. NOBITS can be writable or, on x86-64,
read-only for `.rodata` and application sections. Writable executable
sections and executable NOBITS remain unsupported.

A read-only load can expose stale bytes in the last page mapped
from the file on Linux. The default writer puts read-only NOBITS
in a separate load with no file bytes. For other layouts,
[`Mapping.readonly_zero`](../verification/LinkReferenceSpec.lean)
requires that a nonempty read-only reservation either belong to a
load with no file bytes or start on or after the next page boundary
at the end of the file-backed range. [The tests](../verification/link_reference_readonly_zero.py)
check both layouts and reject a one-byte file mapping that leaves
the reservation on the same page.

`SIZEOF_HEADERS` is the ELF header size plus the program header table
size. Its value can affect whether two outputs share a load. The
[planner](../verification/LinkReferenceScript.lean) tries feasible load
counts in ascending order and takes the first whose placement reproduces
that count. It rejects a script that alternates between two counts with
no fixed point. The [replay proof](../verification/LinkReferenceScriptAudit.lean)
recovers the size from the ELF header and shows that the script produces
the same plan with this size. Both alternate-layout audits use the
candidate's own header fields. If a producer reserved more rows than it
emitted, a position based on that estimate can fail the script audit
even when the ordinary load and relocation checks pass.

Inside a nonempty output section, assignments to `.` can reserve space
before, between and after inputs. Each contribution is still rounded to
its own alignment after a move. Assertions test the location counter
at their position in the body. For example, an output aligned at a page
boundary can reserve its first eight bytes and check the position of
the next group of inputs.

```ld
.rw : {
  . = . + 8;
  *(.data)
  . = ALIGN(256);
  ASSERT(. == ADDR(.rw) + 256, "alignment");
  *(SORT_BY_NAME(.data.*))
  . = . + 16;
}
```

A trailing `=expr` supplies the initial fill for an output. Inside the
body, `FILL(expr)` replaces it for subsequent gaps. In GNU mode a
literal such as `0x000abc` repeats the three bytes `00 0a bc`. A
computed value such as `0xabc + 0` repeats `00 00 0a bc`. Each
assignment that advances the counter and each implicit input alignment
restarts the pattern. NOBITS reservations have no fill bytes on disk.

The [spacing proof](../verification/LinkReferenceSpacingProofs.lean)
recovers the fill intervals from the command sequence. The
[writer](../verification/LinkReferenceFill.lean) checks that the writes
stay within initialized output and are disjoint from inputs and x86
startup instructions. Both audits [check each byte](../verification/LinkReferenceFillAudit.lean)
at its virtual address in the candidate's own load. The
[loader proof](../verification/LinkReferenceFillProofs.lean) recovers
the selected pattern there even without section headers.
[Tests](../verification/link_reference_fill.py) edit the fill expression,
damage individual bytes and compare repair with a fresh link.

The [spacing pass](../verification/LinkReferenceSpacing.lean) records
distances and symbol bindings. A gap in initialized output, including
alignment, is limited to 1 MiB. NOBITS gaps can be larger and require no file bytes.
The [execution proof](../verification/LinkReferenceScriptProofs.lean)
projects the entire sequence onto the standalone interpreter's input
distribution after ordering any associated metadata. It replays the commands in order and uses
[scheduled](../verification/LinkReferenceSpacingProofs.lean) to recover
the same piece addresses and final counter by executing each body
directly. [script_placement](../verification/LinkReferencePackedProofs.lean)
reads each requested address, name, alignment and size from the ELF
directory.

For alternate layouts, [audited_placement](../verification/LinkReferenceScriptLoads.lean)
replays the script with the candidate's header size. Each input must map
at its requested address with its required alignment and permissions.
The proof identifies the file offset of each initialized byte and shows
that each NOBITS byte loads as zero with no backing offset. This uses
the program headers even when the section directory is absent. The
producer can choose different file offsets and segment boundaries.
The [AArch64 and RV64 checks](../verification/link_arch_archive.py)
exercise both audits on Lean, Bald and LLD images. Changing the alignment
of an archive member inside a packed output invalidates the script match
even when the entry address stays the same.

`KEEP` and the layout planner share the [selection rules](../verification/LinkPlan.lean)
for archive members and COMDAT groups. The compiled filter computes
selection once per pass and, with `--gc-sections`, builds the reachability
graph once for all contributions in that pass. The `keptBy_shared` and
[keep_roots](../verification/LinkReferenceScriptProofs.lean) proofs
preserve the order and multiplicity of the live inputs and roots.

The first matching output rule also decides whether an input is
[discarded](../verification/DynScriptDiscard.lean). For example,

```ld
.text 0x401000 : { *(.text) }
.data 0x403000 : { KEEP(*boot.o(.data.slot)) LONG(42) }
/DISCARD/ : { *(.data.*) }
```

retains `boot.o`'s slot, emits the word and drops the remaining
`.data.*` inputs. A discard rule accepts only selectors. It creates no
output section, consumes no address space and overrides `SHF_GNU_RETAIN`.
A live reference to discarded storage fails the link. The
[selection proofs](../verification/LinkReferenceScriptDiscardProofs.lean)
recover the reason for each exclusion from the original decoded inputs
and show that no excluded ID reaches the live list. COMDAT selection
remains independent.

Use `--orphan-handling=place`, `warn`, `error` or `discard`. A warning
names each unmatched live allocated input and its file slot. Error mode
requires a matching rule for each such input. Discard mode excludes
unclaimed inputs before computing reachability. Without `-T`, the
diagnostic and discard modes use the same built-in sections as `INSERT`.
These policies apply to allocated contributions in the reference model.
They do not report nonallocated metadata or private linker-generated
bytes. The [tests](../verification/link_reference_discard.py) check
command order, file guards, GC, live references and replay against GNU ld
and Bald, including images with the section directory removed.

With `--gc-sections`, `KEEP` adds roots after archive extraction.
[keep_root](../verification/LinkReferenceScriptProofs.lean) proves that
a matching selected input survives collection. A match in a dormant
archive member has no effect. For a discarded COMDAT copy, GNU ld and
Bald scan references from every member of the matched group.
[ScriptKeep](../verification/LinkScriptKeep.lean) collects only targets
that survived input selection. The `keep_discarded` proof shows that
the target is live and the losing contribution stays out of the plan.
The [layout tests](../verification/link_reference_layout.py) match
both copies, then only a sibling in the discarded group. They check the
winner's pointer, transitive references and the absence of dormant
archive members in all three producers.

[Runtime scripts](../verification/LinkReferenceScriptRuntime.lean)
can place x86-64 local-exec TLS. Use separate outputs for ordinary
data, initialized TLS and zero-filled TLS, in that order. Ordinary
data may share a writable load with the template. The planner counts
PT_TLS in `SIZEOF_HEADERS`. The [TLS examples](link-tls.md#local-exec-access)
describe alignment and validation.

The [forward-reference pass](../verification/LinkReferenceScriptForward.lean)
runs only if a direct execution fails. For example, the following
table can precede the output it describes.

```ld
.pointers : {
  ptr = .;
  QUAD(ADDR(.data))
  QUAD(item)
  QUAD(later)
  LONG(SIZEOF(.pointers))
}
.data 0x430000 : { KEEP(*(.data.item)) later = .; }
```

Discovery starts with location-independent top-level constants.
It can defer named assignments, assertions and data values while
measuring the outputs. Each address and change to `.` must already
be computable when needed. Only names with a single definition can
be read early. `DEFINED` still tests visibility at the source position.
The [proofs](../verification/LinkReferenceScriptForwardProofs.lean)
show that a strict replay succeeds using the resulting section
descriptions and symbol values, including the final extent of an open
section. A missing value, unresolved cycle or failed assertion stops
the link. [Tests](../verification/link_reference_forward.py) exercise
a chain of definitions, a later input label and a table describing
its own size. The same mechanism works for addresses and sizes of
later TLS sections and script-only reservations on AArch64 and RV64.

A script can position tentative storage with `*(COMMON)` separately
from `*(.bss*)`. Each allocation retains its maximum requested size
and alignment. For a file pattern, the [owner](../verification/LinkScriptCommon.lean)
is the first selected declaration with the largest size. The proof traces
that slot to a selected file and establishes that no larger request exists.
A later equal-size declaration can raise the alignment. Strong definitions
supersede tentative storage before this step.

[Unclaimed inputs](../verification/LinkReferenceScriptOrphans.lean)
join an existing output of the same name after its body assignments.
The default destination for `COMMON` is `.bss`. An all-large x86-64
allocation matches `*(LARGE_COMMON)` and defaults to `.lbss`. The
[comparisons](../verification/link_reference_common_rules.py) swap
equal-sized owners, match archive members and exclude files, check
GC, section sizes, alignment and body labels, and replay stripped images.

The [layout suite](../verification/link_reference_layout.py) runs scripts
with Lean, GNU ld and Bald, compares symbol values, and checks retention,
sparse BSS, changed scripts, invalid permissions and corrupted directory
rows. It compares GNU orphan insertion, nested sort keys and `REVERSE`
with GNU ld and Bald's `--flavor ld.bfd`. For example, reverse name order
preserves input order for equal names. Bald's default mode can use
different rules. A sorted table of 32 pointers from an archive tests
`KEEP` and the relocations that keep its data and BSS targets alive.
Two stress cases pack 1,172 BSS contributions into one
output section or 1,172 distinct sections. Both share one writable load
and run under Linux's 64 KiB program header table limit. The second
checks each NOBITS row and reads the final zero-fill byte at runtime.
The [over-aligned cases](../verification/link_reference_wide.py)
repeat both tests at 8 KiB alignment with NOBITS and initialized data.
Each initialized image checks the file offsets, data words and alignment
gaps. A mix of 8 KiB through 1 MiB alignment tests sparse file placement,
both audits and repair of a changed word. A second mix alternates
seven larger inputs with seven at the 64 KiB limit. Each pair shares
a load, and all seven BSS inputs use a single zero-only load.
The BSS cases also repair
mutations to the permissions, extent, file size and offset.
A [scripted case](../verification/link_reference_phdr.py) places all
1,172 names in even then odd order, repeats one selector and checks
every output name, address and size under an inherited writable load.

### ROM overlays

A static script for x86-64, AArch64 or RV64 can describe code or initialized
data copied one member at a time from ROM to a shared run address. For example,
a six-byte `.fast` and a sixteen-byte `.slow` need sixteen bytes of
RAM and twenty-two bytes of ROM.

```ld
SECTIONS {
  .text 0x410000 : { *(.text) }
  OVERLAY 0x420000 : NOCROSSREFS AT(0x520000) {
    .fast { *(.fast) }
    .slow { *(.slow) }
  }
  after = .;
  .last 0x430000 : AT(0x530000) { *(.last) }
}
```

Both functions run at `0x420000`. The first is stored at `0x520000`
and the next at `0x520006`. The following assignment observes
`0x420010`, the greatest end. The script can instead put `>RAM AT>ROM`
after the closing brace with appropriate [memory banks](dyn-region.md).
A `SUBALIGN(4)` between `AT(...)` and the opening brace gives every
member four-byte input alignment. Its fill bytes count toward both
the RAM extent and the next load address.
The audit accepts GNU ld 2.42's larger header alignments when they
match the original inputs and the file offsets satisfy the segment
alignment. The whole image must use one convention. Both conventions
require the same input placement and fill bytes.
Without a separate load address, the first member starts at the run
address and later members follow in storage order.
Use `__load_start_fast` and `__load_stop_fast` to refer to the load
boundaries from resident code. The [expansion](../verification/LinkReferenceOverlay.lean)
supplies them through `PROVIDE` when referenced.
The boundary names omit punctuation from a member name. For example,
a member named `.two-low` supplies `__load_start_twolow`. `NOCROSSREFS` rejects
relocations between distinct members of this group, including through
a symbol assigned inside a member. The check includes local section
symbols, size references and symbol-bearing `R_X86_64_NONE` records.

Use the automatic program table with two or more nonempty initialized
members. The [ROM writer](../verification/LinkReferenceOverlayImage.lean)
gives each occupied output a separate load. A ROM loader uses the
physical addresses for storage and copies a chosen member into RAM
before entering it. Linux process images retain their ordinary checks
against overlapping virtual mappings.

Consecutive groups can use the same RAM and ROM banks. The second
window starts after the largest member of the first, while its first
copy source follows all bytes stored for the first group.
[GNU ld can share one load](../verification/link_reference_overlay_banks.py)
across the boundary. Both audits require a unique load per member,
matching file, virtual and physical displacements for each byte, and
no unclaimed bytes in the load. A shared segment uses the largest
required alignment and the union of the permissions. Writable and
executable combinations are rejected.

The [proofs](../verification/LinkReferenceOverlayProofs.lean) connect
script replay to the load ranges in member order, the RAM bound and
relocations at the run addresses. The [repair proof](../verification/LinkDeltaFrontendProofs.lean)
establishes the same properties after patching an older image.
The [audit](../verification/LinkReferenceOverlayAudit.lean)
identifies the sources by both physical and virtual address, even
without section headers. The [tests](../verification/link_reference_overlay.py)
simulate both copies and exercise changes to the program table,
section headers, member order and payloads.
A [boot test](../verification/link_reference_overlay_switch.py) gives
Linux an empty RAM page and a read-only ROM mapping. It executes the
linked entry code from stripped GNU and reference images. That code
copies and calls the fast, slow and fast members in sequence, switching
the page between writable and executable. A changed instruction in
the second member fails both the stripped audit and the running test.

On [AArch64 and RV64](../verification/LinkReferenceOverlayArch.lean) every
instruction keeps the size that the assembler gave it. The relaxation
and veneers of these machines assume that sections follow one another, which
members with one address do not. So a branch out of range is an error, and so is
`R_RISCV_ALIGN` padding that does not fit. Programs with unwind records are
refused. [The tests](../verification/link_arch_overlay.py) run the
same copying program under QEMU.

### Explicit program headers

An ordinary static x86-64, AArch64 or RV64 script can declare the load
boundaries. For example, these two executable sections each start a
`PT_LOAD`. The BSS inherits the preceding writable load.

```ld
PHDRS {
  table PT_PHDR PHDRS FLAGS(4);
  code PT_LOAD FILEHDR PHDRS FLAGS(5);
  cold PT_LOAD FLAGS(5);
  heap PT_LOAD FLAGS(6);
  stack PT_GNU_STACK FLAGS(6);
}
SECTIONS {
  .text 0x401000 : { *(.text) } :code
  .cold 0x402000 : { *(.text.cold) } :cold
  .data 0x403000 : { *(.data*) } :heap
  .bss : { *(.bss*) }
  table_size = SIZEOF_HEADERS;
}
```

The [declaration reader](../verification/LinkReferenceScriptPhdr.lean)
fixes the header size before evaluating expressions. A bank selector
can precede a load name, as in `>ROM :code`. Each nonempty output has
one load, named explicitly or inherited. The first must name its load.
The [packing pass](../verification/LinkReferenceScriptPhdrPacking.lean)
groups consecutive outputs by that name. Each run uses the same region
placement and page sharing rules as automatic loads. For declared loads
the [file cursor](../verification/LinkReferenceScriptFiles.lean) also
accounts for the greatest alignment of any member. For example, a
load at `0x420010` with a later section aligned to `0x4000` needs
`p_offset % 0x4000 == 0x10`. The [tests](../verification/link_reference_output_alignment.py)
also check this rule when the whole load is NOBITS. Such a load has
no file bytes.

For example, a load starting at `0x436010` can contain a small leading
reservation followed by `.bss (NOLOAD) : ALIGN(32768)` at `0x438000`.
Its offset `0x6010` can exceed the file length even if every input
has byte alignment. The audit replays the script at the observed
program table size and checks that the aligned output, including its
padding, fits in this load. Reducing the rule to `ALIGN(16384)` leaves
the address unchanged but no longer explains the recorded alignment.

Each generated file gap, including the adjustment before
a declared load, is limited to 1 MiB. Separate loads can skip whole
virtual pages without allocating the intervening file bytes.

Two declared loads may share a page when a second file mapping
preserves the first one's data and permissions. For example, change
the cold address above to `0x401080`. Both executable loads then map
the same file page at the same virtual page. [The allocator](../verification/LinkReferencePages.lean)
checks this condition pairwise, including when a third load uses that
page. The earlier load must have no zero-fill tail and the later load
must have file bytes. A BSS-only mapping could otherwise replace
initialized data on the page with zeros. [Follows.translation](../verification/LinkReferenceRuntime.lean)
proves the file translation and backing conditions from the audited
program headers. [The tests](../verification/link_reference_phdr.py)
move one function to identical bytes on another file page and reject
the resulting remap even without a section directory.

The [writer](../verification/LinkReferenceScriptPrograms.lean) uses the
[region interpreter](dyn-region.md) to derive the table. Each declared
load must have the exact permissions of all its members. The checker
resolves inherited membership once per declaration and reuses it for
each output. Even a description that matches no input can set the tag
for a later section. The interpreter carries the tag through empty
descriptions in placement order. A load can carry initialized data
followed by a zero-fill tail.

The first load may include `FILEHDR PHDRS` together. A leading
`PT_PHDR PHDRS` requires that mapping. A trailing non-executable
`PT_GNU_STACK` is optional. With a header mapping the first instruction
can follow the program table directly, subject to input alignment.

```ld
PHDRS { code PT_LOAD FILEHDR PHDRS FLAGS(5); }
SECTIONS { .text 0x400000 + SIZEOF_HEADERS : { *(.text) } :code }
```

A separate read-only load can hold just the ELF header and program
table. Its base is the last page boundary that leaves enough space
before the first payload. For example, with five program headers the
table ends at file offset 344. Starting text at
`0x400000 + ALIGN(SIZEOF_HEADERS, 64)` leaves 40 bytes of padding.
The two mappings must translate that page to the same file page.
The first load must end exactly at the table, so a second mapping
cannot make additional read-only data executable.

The [writer](../verification/LinkReferenceScriptVacant.lean) places a load with neither headers nor members at a page boundary
after the previous load, respecting the address of its first explicitly
tagged empty output as a lower bound. It keeps the output's load address
for `p_paddr` unless the declaration supplies an `AT` override. Both
lengths are zero, so the load contributes nothing to `_end` or `_etext`.

The [proofs](../verification/LinkReferenceScriptVacantProofs.lean)
show that such a load covers no byte and must start beyond the last
page of every preceding live load. The [tests](../verification/link_reference_vacant.py)
read the ELF magic through `__ehdr_start`, exercise repair and reject
a remap of a data page even after stripping. The audit still requires a
row for every declaration. An image that omits an empty load or changes
its mapping cannot satisfy that script.

Without `FILEHDR`, round the header reservation up to a page.
[after_headers](../verification/LinkReferenceScriptPhdrPacking.lean)
proves that every output file offset follows the complete table.
When an input references `__ehdr_start`, the relocation, script assignments
and [generated words](../verification/LinkReferenceScriptDataBounds.lean)
all use the address from the declared load. The sectionless audit recovers
it from the candidate's load map and checks that map against the script.

An x86-64 static script can put adjacent four-byte-aligned notes
in one read-only `PT_NOTE`. The eight-byte-aligned GNU property note
has its own `PT_NOTE` and `PT_GNU_PROPERTY` covering the same bytes.
The latter also accepts the numeric type `0x6474e553`. Permissions
default to `FLAGS(4)` for these views.

```ld
PHDRS {
  code PT_LOAD FLAGS(5);
  meta PT_LOAD FLAGS(4);
  ordinary PT_NOTE;
  features PT_NOTE;
  property PT_GNU_PROPERTY;
}
SECTIONS {
  .text 0x410000 : { *(.text) } :code
  .note.ABI-tag 0x420000 : { KEEP(*(.note.ABI-tag)) } :meta :ordinary
  .note.gnu.property : { KEEP(*(.note.gnu.property)) } :meta :features :property
}
```

Each declared view needs a nonempty payload. The [property writer](../verification/LinkReferenceScriptProperty.lean)
merges the selected files before assigning storage. The
[proofs](../verification/LinkReferenceScriptNoteProofs.lean) identify
the literal bytes of that merge and recover the two distinct header
slots at the same file offset, VMA and physical address. Ordinary views
cannot include padding between records, writable contents or unrelated
outputs. The [tests](../verification/link_reference_declared_notes.py)
cover multiple records and shared views, section GC, stripped files
and repair after an input edit that preserves the payload size.

A section `AT(...)` moves all of its note views. A segment-only
override such as `meta PT_LOAD AT(0x620000) FLAGS(4);` has two
conventions. GNU ld translates the physical addresses of both
kinds of note through the load. The reference and LLD keep the
section load addresses on the notes. The [audit](../verification/LinkReferenceScriptPhdrAudit.lean)
accepts either convention across the entire table. A file cannot
mix them, even when its two GNU property views agree.
[Readback](../verification/LinkReferenceScriptVacantProofs.lean)
ties every adjusted address to the declared `AT` on a read-only
load covering those same file bytes. Names such as `.note.ABI-tag`
also work unquoted inside `ADDR`, `LOADADDR`, `SIZEOF` and `ALIGNOF`.

For x86-64 local-exec TLS and compacted frames, a declared table can
include one read-only `PT_TLS` and one read-only `PT_GNU_EH_FRAME`.
Name the additional view alongside the load. The tags go on every
member of that view, explicitly or by inheritance. Reset them on
the next ordinary output. For example, these declarations and
placements describe a writable template and a read-only search index.

```ld
PHDRS {
  code PT_LOAD FILEHDR PHDRS FLAGS(5);
  ro PT_LOAD FLAGS(4);
  ram PT_LOAD FLAGS(6);
  tls PT_TLS FLAGS(4);
  idx PT_GNU_EH_FRAME FLAGS(4);
}
SECTIONS {
  .text 0x410000 : { *(.text*) } :code
  .eh_frame_hdr 0x420000 : { *(.eh_frame_hdr) } :ro :idx
  .eh_frame : { KEEP(*(.eh_frame)) } :ro
  .data 0x430000 : { *(.data*) } :ram
  .tdata : { *(.tdata*) } :ram :tls
  .tbss : { *(.tbss*) } :ram :tls
  .bss 0x440000 : { *(.bss*) } :ram
}
```

[Runtime placement](../verification/LinkReferenceScriptPhdrRuntime.lean)
checks the declared members against the live template and index.
The [proofs](../verification/LinkReferenceScriptPhdrRuntimeProofs.lean)
read the table from the emitted image and recover the views used for
TLS relocations and unwind encoding. [External audits](../verification/LinkReferenceScriptPhdrRuntimeAudit.lean)
also accept GNU's shorter load when `.tbss` occupies only thread-local
memory. With a zero-only template, LLD can pad the load's file image
up to the first TLS address. The extra bytes cannot cover a zero-fill
output. [Tests](../verification/link_reference_declared_runtime.py)
check both layouts, measured frame lengths, stripped images and repairs.

`heap PT_LOAD AT(0x812000) FLAGS(6);` gives this segment a physical
base independent of its virtual address. The reference follows LLD's
linear file extent for a segment-only override. GNU ld can enlarge
the extent when the two bases differ. A segment override leaves
the virtual addresses of the symbols and the section `LOADADDR`
expressions unchanged. If a section requests its own load address,
the two requests must agree. `physical_address` proves recovery of `p_paddr`
from the written program table. Both audits check that field even
if the section directory is missing.

For a load containing only BSS, place `.data : { *(.data) } :heap`
before the BSS rule and put `:heap` on the BSS rule too. The assembler
can emit an empty `.data`. If it has no rule, LLD and Bald in default
mode can place it after BSS and extend `p_filesz` over the entire load.
The [BSS test](../verification/link_reference_phdr.py) checks that both
audits reject this mapping even when the file contains all zeros and
the executable runs. The explicit rule preserves the sparse mapping.

The [proofs](../verification/LinkReferenceScriptPhdrProofs.lean) connect
each inherited name to the corresponding ELF program header and every
loaded output byte to a file offset or to zero. The
[audit](../verification/LinkReferenceScriptPhdrAudit.lean) recovers the
output extents without reading section headers. RV64 producers may
append a read-only attributes segment. The audit checks that row,
its file extent and the RISC-V vendor and file record headers, and
includes it in `SIZEOF_HEADERS`. The
[tests](../verification/link_reference_phdr.py) compare GNU ld,
LLD and both Bald modes and reject changed mappings and stale headers.
A [freestanding C test](../verification/link_arch_packing.py) links two
archive members into ROM and RAM on x86-64, AArch64 and RV64. It checks
GC, a shared data load with an 8 KiB-aligned BSS contribution and a
header-only load. Both audits reject a missing row from the mapped table.

## Frame records

This section covers simple records. Files with personality routines,
language-specific data or several CIEs use the
[static library planner](#unwind-record-streams).

The linker can copy GNU assembler `.eh_frame` contributions into separate
sections within a read-only load. The [reader](../verification/LinkCfi.lean) accepts one
24-byte `zR` common information entry (CIE) followed by contiguous,
four-byte-aligned frame description entries (FDEs). Each FDE has a
single PC32 relocation on its initial PC, in record order, with a local
section symbol and a nonnegative offset. The covered range must fit
in the executable section. The FDE can contain a variable-length
instruction sequence, including an ordinary GCC frame pointer prologue.

GCC supplies a separate terminator in `crtend.o` and `crtendS.o`.
The ordinary x86-64 and GOT readers accept a read-only `PROGBITS`
section containing exactly four zero bytes with no relocation table.
[The proof](../verification/LinkReferenceCfi.lean) checks each loaded
byte. [Tests](../verification/link_reference_frame_end.py) link GCC's
objects and reject truncated, extended, nonzero and relocated markers.

For x86-64 scripts, the [frame adapter](../verification/LinkReferenceScriptFrames.lean)
reserves the compact stream and index after code GC. This applies to
GNU PROGBITS and LLVM unwind inputs. Each output must keep its original
name and contain only its reserved bytes. The script can put either
first, leave a gap between them or place them in separate read-only
loads. An unclaimed index follows the usual orphan rules. For example,

```ld
.eh_frame_hdr 0x420000 : { *(.eh_frame_hdr) }
.eh_frame 0x424008 : { KEEP(*(.eh_frame)) }
```

The [search proof](../verification/LinkReferenceScriptFrameProofs.lean)
relates the decoded table to each surviving record's placed PC and
addend. The [scripted tests](../verification/link_reference_script_frames.py)
check data-relative pointers against GNU ld and both Bald modes, exercise
a combined TLS and unwind image, and run C++ exceptions and Rust panics
through script-placed code.

With section GC, a live code section retains its frame data. A frame
record does not itself keep code alive. When a live frame contribution
also describes discarded code, the runtime builder keeps just its live
records. Use `--eh-frame-hdr` to request the [compact representation and
search index](link-unwind.md#fresh-links) even without GC. LLVM
SHT_X86_64_UNWIND inputs also select the runtime builder. Use `--check`
for the generated layout. Both
[alternate-layout audits](link-unwind.md#auditing-static-runtime-images)
recover compact frame records and the search index from PT_GNU_EH_FRAME.
They replay placement scripts with the observed lengths of both outputs,
including generated data that uses `SIZEOF(.eh_frame)`.

For ordinary unmodified frame contributions, the [frame proofs](../verification/LinkReferenceCfi.lean) establish
record coverage, retention, the decoded PC and range in the loaded code,
and preservation of every byte outside the PC fields.

For ordinary frame contributions, `--audit` uses the output `.eh_frame` section as
a placement hint. Each contribution still has to pass the load and byte
checks. Linkers that share CIEs or even trim padding in the last FDE
can produce a different representation. The
[unwind reader](../verification/LinkUnwind.lean) checks the physical
FDEs and the index separately. The reference linker does not interpret
the instructions.

## Static C library programs

The linker command links these programs with the
[system link stages](system-link.md#static-executables). This section is about an
earlier planner in the static stages, which `LinkReferenceMain` uses. It
accepts the files that `gcc -static` passes to `ld`, including
`crt1.o`, `crti.o`, `crtbeginT.o`, `crtend.o`, `crtn.o` and glibc's `libc.a`:

```sh
link-reference -o program crt1.o crti.o crtbeginT.o program.o \
    --start-group libgcc.a libgcc_eh.a libc.a --end-group crtend.o crtn.o
```

The [static library planner](../verification/LinkStaticImage.lean) handles a
fixed x86-64 link when a selected file has an IFUNC definition, an unwind
section outside the [simple profile](#frame-records), or an undefined weak
TLS name. It also takes a link with TLS or LLVM unwind sections and a
`crtend.o` terminator. It combines GOT slots, TLS, notes, startup arrays and
linker-defined names in one layout. Other links keep their earlier planner,
so their images and audits do not change.

The planner first [rewrites private copies](../verification/LinkStaticEdit.lean)
of the selected objects. Each copy is read back and must hold the same
sections, bytes and symbols apart from the listed edits.
[`link_correct`](../verification/LinkStaticProofs.lean) states that a written
image satisfies the checked plan, and that its unwind and IFUNC tables hold
when read from the image itself.

These images support `-o` and `--check`. `--audit` and `--repair` report that
they are unsupported. A placement script or explicit PHDRS selects the
other planners, which still reject IFUNC definitions and general unwind
records. `--eh-frame-hdr` also keeps the earlier planner for a link that
needs this one only for its unwind terminator, because that planner can build an index.

### IFUNC tables

A resolver runs at startup, so no use of the function can bind to its
final address. The [lowering](../verification/LinkStaticIfunc.lean) gives each
winning definition a 16-byte stub in `.iplt` that jumps through a slot in
`.igot.plt`. The stub becomes the function's address. Calls, stored
pointers and GOT entries in every file therefore agree. GNU ld does the
same for non-PIC references. Local, weak, hidden and COMDAT definitions
follow the usual resolution rules, and losing definitions get no stub.

`.rela.iplt` holds one IRELATIVE record per stub between `__rela_iplt_start`
and `__rela_iplt_end`. [`dispatch`](../verification/LinkStaticProofs.lean)
follows a function's address through the loaded bytes to its slot. After
the records have run, the slot holds what that function's own resolver
returned. `stub_addresses` shows that two functions never share a stub.

### Unwind record streams

glibc and libgcc use several CIEs in one file, personality routines,
LSDAs and signal frames. The [stream reader](../verification/LinkCfiStream.lean)
checks the record boundaries and CIE references and parses the `R`, `P`, `L`
and `S` augmentations. Each pointer has the width and base that its encoding
byte gives: 4 or 8 bytes, absolute or PC-relative. Together these cover the
small, medium and large code models of GCC and Clang, with and without PIC.
Every relocation must fill such a field and have the one type that stores its encoding, and
every function must fit in its code section. `Encoding.decode_exact` proves
that an unwinder then reads `S + A`. The instructions stay opaque and are
copied unchanged.

`crtbeginT.o` registers the table by its first address, and libgcc then
walks it up to a zero length. The [output](../verification/LinkStaticFrames.lean)
has no gaps between inputs, puts the terminator last and keeps it through
GC. `unwind_table` proves that the records cover the section exactly.
GC drops the FDEs of discarded functions. A live function keeps the LSDA and
personality routine that its FDE names, although no code refers to them.

### Undefined weak TLS names

glibc refers to optional locale data through undefined weak TLS symbols.
Their local-exec fields [keep the addend alone](../verification/LinkStaticTls.lean),
as in LLD. GNU ld subtracts the thread pointer. glibc tests another symbol
before it uses such a value. Access through a GOT slot is an error.

[The tests](../verification/link_static_libc.py) take the inputs from the
command that `gcc -static` or `g++ -static` prints. They compare programs using
stdio, `malloc`, `qsort`, `libm`, threads, cancellation, signals and C++
exceptions with GNU ld and Bald, with and without GC. Smaller cases cover
each IFUNC binding in three code models and compare the unwind records of
each function. C++ exceptions also run in every code model. Controls damage every record field and the finished tables.

## The claims

* [link_complete](../verification/LinkReferenceInput.lean) characterizes
  success by input acceptance and [Buildable](../verification/LinkReferenceBuild.lean).
  These conditions concern symbol resolution, placement coverage,
  representability, bounds and separation of the required writes. They
  do not assume a successful run or an accepted output.
* [linked](../verification/LinkReferenceSpec.lean) proves the resulting
  file meets the shared contract `Implements`. The proof reads the actual
  program headers and entry address. Every initialized contribution has a
  file and virtual address in the same load with appropriate permissions
  and alignment. Permission changes start a new page in the constructor.
  An external image can also map just the ELF and program headers read-only
  and start aligned executable text on the same page.
  [Follows.shared_page and Follows.header_padding](../verification/LinkReferenceRuntime.lean)
  prove that both mappings have the same page base and that every
  header byte retains its original file offset. Contributions
  occupy distinct memory ranges, including uninitialized objects. The entry lies
  inside executable file bytes. The canonical layout has a read-only
  header load, packed loads and a non-executable stack.
* [layout_exact](../verification/LinkReferenceLayout.lean) proves that
  the packed slots are a permutation of the live inputs. The placement
  witness stays in input order. [slot_start](../verification/LinkReferencePacking.lean)
  bounds the extra rounding after each explicit location-counter move
  by the next input's alignment.
  [packed_section](../verification/LinkReferencePackedProofs.lean)
  reads back the ELF header at each contribution's shared section index
  and establishes its flags, type, alignment, extent and file translation.
  [image_load](../verification/LinkReferenceLoad.lean) connects each
  contribution to the actual containing program header. The virtual and
  file cursors advance independently. An 8 MiB-aligned BSS and a boundary
  case at 2^46 each keep the file below 32 KiB.
* [packed_storage](../verification/LinkReferencePackedStorage.lean)
  follows each selected input through its actual ELF section and load.
  For every byte of initialized storage the loader uses the contribution's
  own file offset plus the byte index. Every NOBITS byte reads as zero
  with no file offset. `input_stored` gives the same byte result for any
  validated mapping, including the ones recovered by an audit.
* [placed_exact and packed_input](../verification/LinkReferenceScriptPhdrInputs.lean)
  prove the corresponding result with explicit `PHDRS`. The declared
  allocator preserves the complete multiset of input contributions.
  The script's requested address, indexed ELF row, inherited load name,
  table slot and relocation base agree on the position, permission class,
  alignment and storage of each input. The [integration test](../verification/link_reference_packed_inputs.py)
  reverses two code owners and checks their metadata, aligned data and
  zero tail in fresh, repaired and stripped images.
* [zero_tail and zero_gap](../verification/LinkReferencePadding.lean)
  cover gaps within and between sections. In a constructed file, every
  address in a packed load outside initialized inputs and
  [startup instructions](#split-startup-routines) reads as zero.
  The entire tail starting at `p_vaddr + p_filesz` has no file offset
  and reads as zero even for a checked file. A Linux fixture reads four
  such gaps. Modifying physical bytes past `p_filesz` leaves the result
  unchanged. Modifying file-backed padding changes it.
* [ScriptPhdr.zero_gap and zero_load_gap](../verification/LinkReferenceScriptPadding.lean)
  extend the padding guarantee to declared loads. Given the checked
  input-field bounds (`Contained`), no literal or relocation can write
  to a gap. Startup alignment instructions are checked separately.
  Every file-backed byte inside a placed output lies between
  the header reservation and the symbol table. The same zero guarantee
  covers gaps between outputs in that payload and the virtual tail.
  For supported jobs `zero_prefix` also covers the file padding after
  the header reservation and before all initialized outputs, even when
  the gap lies outside the declared load extents.
  The [Linux test](../verification/link_reference_layout.py) exercises
  both header policies, then repairs a file with stale padding and
  compares every byte with the original image.
* [checked_file](../verification/LinkReferenceCanonical.lean) characterizes
  all files accepted by `--check` for a successful link. They have the
  constructed file's length and agree byte for byte on the directory,
  startup instructions, input literals and relocation fields. The
  constructor fills every remaining byte with zero. [generated](../verification/LinkReferenceIntervals.lean)
  also proves the converse without assuming a successful link. An
  accepted file witnesses that the linker can build an image. It is the
  exact image if and only if its gaps are zero. The gap test changes a
  byte between ELF regions and checks that validation still succeeds.
* [link_directory](../verification/LinkReferenceOutput.lean) reads
  the resulting image back with the shared ELF decoder. Every section
  and symbol is in its specified slot. The proof reads section names,
  virtual addresses, alignment, string offsets and symbol information
  from the file. The [string table index](../verification/LinkReferenceNameIndex.lean)
  computes each first occurrence once. The compiler rewrite proves that
  empty and repeated names keep the same offsets as the sequential scan.
  Changing a name's index to a second copy of the same spelling passes
  `--audit` and fails `--check`. The symbol rows after the null entry cover
  the surviving labels. All local occurrences remain, while identical
  global rows coalesce. The index in `sh_info` separates locals from
  globals. `checked_directory` gives the same result for a file accepted
  by `--check`. The differential suite also runs GNU readelf's lint checks.
* [link_loaded](../verification/LinkReferenceRuntime.lean) reads the
  bytes back by virtual address through the [loader model](../verification/RelrMapping.lean).
  Every live field maps to its prescribed bytes. The same conclusion
  follows for each successfully audited image from `loaded`.
  `zero_loaded` proves that each byte in a NOBITS contribution reads as
  zero and has no file offset. A 2 MiB BSS fixture fits in a file under
  64 KiB. Redirecting an unrelated zero-initialized symbol into its
  storage causes the alternate-layout audit to reject the image.
* [link_payload and audit_payload](../verification/LinkReferenceBytes.lean)
  account for **every byte** of every retained section. Both start
  with the request's input files, including physical archive members.
  [Origin](../verification/LinkReferenceOrigin.lean) relates each retained
  part to an input section or a synthesized COMMON allocation. In the
  other direction, every nonempty allocated payload section outside
  `SHF_EXCLUDE` in a [selected file](#lazy-archive-payloads) enters the
  plan before COMDAT, script discards and GC. The linker handles
  [GNU property notes](#gnu-x86-properties) separately. [Rows](../verification/LinkReferenceRows.lean) relates
  symbolic fields in order to 24-byte RELA records in that input file.
  It recovers offsets, symbol slots, types and signed addends.
  `Rows.ordered` follows the physical order even through repeated
  R_X86_64_NONE entries. `Records.count` accounts for each row as a
  field or a marker. A marker occupies no bytes and can coincide with
  a field or point just past the last byte. [marker_iff](../verification/LinkReferenceMarkers.lean)
  identifies exactly which physical records contribute a GC dependency.
  A nonzero symbol index creates a reference by local slot or global
  name. The addend has no effect. `marker_kept` shows that the live
  source keeps the winning section. A dead source creates no GC root.
  The loader reads the encoded byte inside a relocation, the input byte
  in each gap, and zero in BSS. A mixed, unaligned data fixture
  changes every byte separately and checks overlapping and out-of-bounds
  relocation requests.
* [index_iff and providers](../verification/LinkReferenceIndex.lean)
  relate a GNU archive's map to its actual member definitions, including
  order and multiplicity. Both `/` and `/SYM64/` use big-endian words
  for the count and every header offset. The width is four or eight
  bytes, respectively. The [shared decoder](../verification/DynThinIndex.lean)
  pairs consecutive words with consecutive, bounded, NUL-terminated names.
  The static reader requires nonempty names and permits only alignment
  after them, fewer than eight NUL bytes. rustc rounds an empty map to
  eight bytes. A file containing only the archive magic
  represents an empty archive.
* [physical_member](../verification/LinkReferenceArchive.lean) traces
  each archive input back to its file number in the group, local
  member index, physical header and embedded or external bytes. The input ID
  counts regular objects and every member of the preceding files,
  including those with no exports. Equal offsets in different files
  cannot alias. Each chain of consecutive members ends at EOF,
  accounting for alignment bytes. The optional `//` filename table
  consumes no file number. Long filenames may be referenced only at
  the start of an entry. Members without exported symbols have no
  index entries.
* [Sequence.lower_exact](../verification/LinkReferenceSequenceProofs.lean)
  characterizes how the command line becomes an ordered request.
  `advance_exact` describes each earlier search by the decoded input
  prefix, the extraction trace and the exact bytes of each selected
  member. `occurrence` traces these bytes to a physical archive header.
  `once` excludes repeated file slots within a search. `advance_success`
  shows that copying the selection cannot fail on decoded inputs that
  pass inspection. Later steps preserve every regular slot from this
  prefix. `Sequence.correct` and `Sequence.complete` compose these
  ordered searches with the executable and buildability theorems.
* [Trace.reason and upgrade_closed](../verification/LinkReferenceUpgrade.lean)
  give each extracted member an earlier strong reference or a tentative
  declaration that requested an upgrade. The selected pair is the first
  eligible one. The default searches in demand order. The two upgrade
  modes give priority to archive order. When extraction finishes, every
  eligible upgrade has a real strong definition in the selected objects.
  Later COMDAT selection can still discard its section. These policies
  apply to the concatenated member lists of each search. They
  cover the tested COMMON cases, with
  no claim about general GNU or LLD option compatibility.
* [Sources.unique](../verification/LinkReferenceIdentity.lean) identifies
  physical inputs by position, including objects whose declarations
  are identical. A member with no definitions cannot contribute a
  section. A regression links two otherwise anonymous data sections and
  checks that adding the archive leaves the whole executable unchanged.
* [input_declarations](../verification/LinkReferenceWinners.lean)
  accounts for the definitions and undefined references in each input
  in order, with duplicates. For every surviving candidate and winner
  it recovers a symbol table slot in a regular object or physical
  archive member, or a command-line assignment. The input order and
  extraction order may differ. `size_origin` relates the loaded SIZE
  field to the actual eight-byte `st_size` of that winner.
* [Winning.found](../verification/LinkReferenceWinnerRow.lean)
  proves that an executable search for a live physical winner recovers
  its file and a matching symbol index that fits in 32 bits. Equal
  declarations can share the first matching index. For absolute symbols
  the target is the row's value. For section definitions the end of
  the symbol fits below the 47-bit address limit. Command-line
  assignments and allocated COMMON symbols have separate origins.
* [common_resolution and common_storage](../verification/LinkReferenceCommon.lean)
  cover tentative definitions. A real strong definition wins, otherwise
  COMMON takes precedence over weak definitions. After archive and COMDAT
  selection, [maxima](../verification/LinkResolveCommon.lean) identifies
  the largest size and strictest alignment separately. They can come
  from different objects. Each live allocation meets every contributing
  alignment request. Nonempty allocations occupy writable, zero-initialized
  memory. GC can discard an unused allocation. SIZE relocations and
  the output symbol table use the winning size.
* [Selector.effective](../verification/LinkReferenceFold.lean)
  checks that a single pass over the original declarations gives the
  same winner and collision flag as allocating COMMON before selection.
  The running maxima need only two words, even when the largest size
  and strictest alignment come from different files.
* [command_root and command_row](../verification/LinkReferenceCommands.lean)
  prove that every required name selects a definition, keeps its section
  or absolute value and has a corresponding output row. `entry_origin`
  traces the ELF entry address to the selected name and offset in an
  executable input section. The result holds for both constructed and
  audited images, including links whose entry comes from an archive.
* [local_origin](../verification/LinkReferenceLocal.lean) recovers the
  definition at the relocation's own symbol index. File and slot
  identity distinguish even unnamed section symbols. The proof finds
  the retained section, shows its address range fits below 2^47 and
  handles local absolute symbols separately.
* [external_origin](../verification/LinkReferenceExports.lean) follows a
  resolved external use from the input record to the global portion of
  the executable's symbol table. Both names have the same bytes. The
  published value and size come from the selected definition. Selection
  checks the offset, size, type and binding as well as the section. A regression
  puts two weak definitions of the same name at different offsets in
  one section and a same-named local in another file.
* [discarded_group](../verification/LinkReferenceGroups.lean) accounts
  for COMDAT groups and [legacy linkonce claims](#gnu-linkonce-sections).
  Each discarded section has a bounded member index and an earlier
  matching key in extraction order. A group can never discard a
  command-line assignment or absolute definition.
* [retained_input](../verification/LinkReferenceAttributes.lean) proves
  that a nonempty allocated section marked `SHF_GNU_RETAIN` and free
  of `SHF_EXCLUDE` survives GC
  exactly when its object is selected and its group survives. Marking a
  section does not extract a dormant archive member. In the same module,
  `merge_bytes` traces each byte of a live mergeable contribution in
  memory to its input byte or the corresponding relocation field.
  `MergePayload.literal` recovers byte equality for tables with no
  relocations.
* [published_global](../verification/LinkReferencePublished.lean) proves
  the converse for the output table. Every global row identifies a
  selected definition with the same value, size, type and binding.
  For a live external use, looking up a definition succeeds exactly
  when the executable contains a global row with that name.
* [global_unique](../verification/LinkReferenceUnique.lean) proves that
  two global rows with the same spelling have the same index. This
  includes repeated weak definitions at the same offset and absolute
  definitions. An ambiguous entry would defeat replacement lookup.
* [absolute_target](../verification/LinkReferenceAbsolute.lean)
  traces each selected `SHN_ABS` definition to its input symbol. Its
  address is the unmodified value in every placement. The loader reads
  that value or the declared size with the relocation's addend and
  place adjustment. Named absolute definitions survive in the output
  directory. File markers (`STT_FILE`) never become addressable symbols.
  GNU ld can omit local absolute labels under section GC. The external
  audit permits that omission and checks all live bytes.
* [zero_origin and zero_bytes](../verification/LinkReferenceZero.lean)
  distinguish `STN_UNDEF` from a copied literal and an unresolved weak
  name. Symbol slot zero has six zero fields. Its relocations use zero
  for both address and size, keeping the signed addend and subtracting
  the place for PC-relative fields.
* [size_bytes](../verification/LinkReferenceRuntime.lean) identifies the
  little-endian encoding of the winner's declared size plus the addend.
  `same_size_bytes` proves that these fields agree across placements,
  even if every address changes. [classify_exact](../verification/LinkObjects.lean)
  relates the history checker's separate SIZE records to the same
  decoded sites. [repair_size](../verification/LinkDemandObjects.lean)
  recovers the same field from a history snapshot in GNU mode.
* [missing_weak](../verification/LinkReferenceWeak.lean) proves
  that a missing live target is a weak undefined declaration at the
  symbol slot named by that RELA record. There are no strong demands
  and no surviving candidates for that key. Its address and size are
  zero, with the usual addend and PC-relative arithmetic. Weak uses
  alone never pull a provider out of an archive. The fallback excludes
  [reserved names](../verification/LinkReserved.lean), the frame header,
  section boundaries, and `.startof.` and `.sizeof.` names. It also excludes
  bounds such as `__tdata_start` that GNU ld's scripts define. The CLI [supplies load boundaries](#linker-defined-symbols)
  such as `_end` and resolves [weak probes](#weak-probes-for-a-dynamic-table)
  in fixed images. Other unresolved reserved names such as `__rel_iplt_end`
  still fail on live uses. An explicit winner or a discarded use needs no fallback.
* [kept_sibling](../verification/LinkPlan.lean) proves that reaching
  one member of a surviving [ELF section group](#elf-section-groups) retains all its selected
  siblings. [path_iff](../verification/LinkResolveTargets.lean) characterizes
  reachability by roots, winning symbol references and group membership.
  References in a losing group cannot keep another section alive.
* [input_tables](../verification/LinkReferenceTables.lean) relates the
  section directory and each symbol slot to its fields in the input
  bytes. [string_iff](../verification/LinkReferenceStrings.lean) recovers
  all bytes up to the first NUL within the declared string table.
  Object and GNU archive symbol names have no fixed 127-byte cap.
* [LinkReferenceNames](../verification/LinkReferenceNames.lean) proves
  injectivity for global byte names and file-qualified local symbol
  indices, including unnamed section symbols. Their numeric keys occupy
  disjoint sets. Local keys are positive multiples of 257. Nonempty
  global byte strings have a nonzero last digit. Local symbols never
  enter the archive index.
* [emit_correct](../verification/LinkReference.lean) connects a concrete
  byte-array writer and folded symbol lookup to the independent
  first-strong-or-first-weak specification. The checker reads the
  designated fields of a supplied file. `verifyAt_iff` and `check_iff`
  prove both directions of the checks.
* [recovered and Hints.located](../verification/LinkReferenceHints.lean)
  justify this address recovery. In a conforming image, inverting a
  field from a known address yields the exact target base. Starting
  with accurate label addresses, each round preserves accuracy and
  finds targets along paths of the corresponding length. The auditor
  checks all inferred placements and all bytes before accepting.
* [Stripped.audit_link_iff](../verification/LinkReferenceStrippedProofs.lean)
  characterizes exactly when a successful reference link also passes
  the audit using only its entry address. Every part must have a path
  of address-bearing fields from the entry section. The proof recovers
  the original layout, including file coordinates at the end of a load
  for BSS. `Stripped.necessary` proves the path requirement for any
  accepted image. `Stripped.agrees` proves agreement with the reference
  for other layouts, even with both the symbol table and the section
  directory removed. Tests use outputs from the reference, GNU ld and
  Bald, and cover a seven-edge path from a nonzero entry offset to BSS.
* [audited_link](../verification/LinkReferenceSpec.lean) relates a
  successful link and an accepted external executable. Every live
  resolved use targets the same winning input definition at the
  corresponding address. Ordinary bytes and normalized observations
  agree. At equal placements every field agrees byte for byte.
* [revision_agrees](../verification/LinkReferenceAgreement.lean) allows
  an arbitrary prior state, proposed placement and supplemental cache.
  With a successful reference build as the fallback, the incremental
  [binding and repair model](../verification/LinkBindingRepair.lean)
  succeeds, returns reusable cache entries and agrees on the live fields.
  This result concerns the modeled step.

## From translated Rust to loaded bytes

Run `scripts/check-aeneas.sh /path/to/aeneas --reference` after the
[toolchain setup](aeneas.md). The full Aeneas job also runs these proofs.
Both suites import the same [relocation contract](../verification/LinkReferenceKernel.lean).

For a live symbolic use, [relocation](../verification/LinkReferenceRefinement.lean)
identifies the containing contribution, proves the store is in bounds
and gives its exact bytes at the virtual address.
[link_agrees and audit_agrees](../verification/aeneas/LinkReferenceRefines.lean)
connect that result to two freshly generated Rust functions.

1. Fold [select](../crates/bald-resolve-binding/src/lib.rs) over all the
   surviving definitions of this name in effective load order. Lean
   first replaces surviving COMMON requests with their effective
   allocation, if any. Each call
   receives the previous call's returned `Global`. The selector uses
   the [binding nibble read from the ELF row](../verification/aeneas/LinkBatchNames.lean).
   Under the [GNU policy](../verification/aeneas/LinkBindingGnu.lean)
   only `STB_WEAK` is weak. The result agrees with first strong or
   first weak, including the duplicate diagnostic.
2. Index the target table by the symbol ID in that final Rust state.
   If no definition was found, a weak use takes a zero target with
   `weak_undefined` set. No symbol ID or table row is needed in that case.
   Run the replacement writer's [apply](../crates/bald-elf-replace-reloc/src/lib.rs)
   on an arbitrary buffer for the section. It returns success, requests
   no dynamic relocation, leaves the prefix and suffix unchanged, and
   writes exactly what the loader reads from the linked or audited image.

One archive extraction trace suffices for all those uses. The Lean
composition supplies the loop, table access and arguments. It assumes
the table supplies the address or declared size for each candidate, with
defined non-import targets, strict GNU binding, no weak tie
reordering and PIE disabled. SIZE32 uses the GNU unsigned range
check. The selector's displacement callback
returns success. The theorem leaves extraction in the Lean model and
does not cover callback side effects or filesystem publication. The
separate `relocate` theorem also covers missing symbols, duplicate
definitions, overflow and short buffers.

### Complete section buffers

[Batch.link_agrees and audit_agrees](../verification/aeneas/LinkBatchRefines.lean)
compare **every byte of every initialized section**. This includes
PROGBITS and the [preinit, init and fini arrays](../verification/LinkArrays.lean).
The two writers start separately from the original bytes of the object
or archive member. They return the same complete buffer. Its length is the input
section size and every byte equals the byte read at the corresponding
virtual address in the constructed or audited image. NOBITS and
synthesized COMMON storage instead have the zero-fill guarantee.
The same module proves `stripped_agrees` when the audit recovers all
placements from the entry and relocation graph alone.

1. [Decode](../verification/aeneas/LinkBatchRead.lean) reads the physical
   offsets in table order, using the generated RELA, symbol and string
   readers. It uses the file and symbol indices for local references,
   the entire name for external references, and zero for slot zero.
   The Rust RELA reader also runs for NONE. For a nonzero symbol slot,
   [marker_read](../verification/aeneas/LinkBatchRead.lean) shows that the
   translated readers recover the dependency used by the collector.
   [The fresh path](../verification/aeneas/LinkBatchStep.lean) models
   skipping the row after the offset check. The translated repair
   writer returns its entire input unchanged for every target.
2. [Lookup](../verification/aeneas/LinkBatchLookup.lean) runs the
   [archive replay](#selecting-archive-members). Its
   [binding loop](../verification/aeneas/LinkSelectionReplay.lean)
   sends ordinary and tentative definitions to Rust in input order.
   Both halves of an input symbol ID index the surviving declarations.
   For an ordinary winner Rust supplies the ID directly. For a tentative
   winner the key and Rust's final size and alignment identify the
   allocated row. The proof constructs the table from the input and
   placement. It needs no assumption about a caller-supplied target
   or a lookup result.

   [Value assignment](../verification/aeneas/LinkGlobalAssign.lean)
   recovers the selected [input row](../verification/aeneas/LinkGlobalRow.lean)
   and runs the translated ELF reader. A missing slot or a failed
   assignment aborts the replay. Both modes read absolute values through
   [section_sym_value](../verification/aeneas/LinkGlobalAbsolute.lean).
   For an ordinary definition, the [general lookup](../verification/aeneas/LinkGlobalPlacement.lean)
   calls the translated `sym_real_section` before indexing the file's
   placement slice. It passes the resolved 32-bit number and placement
   to the same value routine, including [deletion handling](../verification/aeneas/LinkGlobalGeneral.lean)
   with no symbol movement. The [placement proof](../verification/aeneas/LinkGlobalSection.lean)
   gives the exact address and rules out wraparound.

   The fast mode uses [resolve_fast](../crates/bald-layout-assign-values/src/lib.rs)
   on ordinary definitions with direct section indices and name lengths
   that fit in 32 bits. For extended indices the replay models Rust's
   fallback with the general lookup above. [The fast proof](../verification/aeneas/LinkGlobalFast.lean)
   covers arbitrary valid file and symbol indices, output addresses
   and placement offsets. It checks the mutated value and the value,
   size and name returned in the symbol record. The [whole-section
   instance](../verification/aeneas/LinkGlobalTable.lean) projects
   the winning file to slot zero and uses the reference placements.
   The name pointer denotes the borrowed bytes for the duration of
   the link. Its [external model](../verification/aeneas/GlobalFast/FunsExternal.lean)
   checks the length and assumes the unsafe borrow is valid.

   The [caller](../verification/aeneas/control/GlobalRecordMode.lean)
   uses the flags returned by `prepare_globals`. Its decision trees
   cover both arms of each short-circuit test, including stripping,
   recording origins, scripts, relaxation and symbol movement.
   [The compiled policy](../verification/aeneas/control/GlobalRecordPolicy.lean)
   uses the global count threshold of 262,144. The 128-symbol
   subdivision needs relaxation and at least 128 globals per worker.
   [Each callback](../verification/aeneas/control/GlobalRecordCalls.lean)
   receives the same index and paired mutable entries from the collector.
   The proof checks both const arguments to `resolve_fast` and both
   callers of `resolve_general`. It assumes successful setup, valid
   borrows, the observed external predicates and a positive thread count.
   The [negative controls](../verification/aeneas/control/GlobalRecordRoutes.lean)
   reverse sixteen switches and change 39 operands.

   The [compiled record collector](../verification/aeneas/control/GlobalRecords.lean)
   pairs mutable global and value chunks. It takes a prefix of the
   values of exactly the global count. The
   [operand proof](../verification/aeneas/control/GlobalRecordInputs.lean)
   recovers the minimum run of 1,024 and the 64-bit swept bitmap.
   It checks both uses of the absolute row number and the separate
   in-chunk indices of the two mutable references. Record boundaries
   use saturating multiplication followed by a clamp to the total.
   The control check follows the prefetch, swept, success and error
   paths through collection and the error join. It rejects eleven
   reversed branches and 39 changed operands.

   [Batch.link_scheduled](../verification/aeneas/LinkWorkerScheduled.lean)
   derives the [assignment mode](../verification/aeneas/LinkWorkerPolicy.lean)
   for fresh static x86-64 without symbol movement. The number
   of distinct active spellings is the length of the very global
   slice the [workers receive](../verification/aeneas/LinkWorkerCaller.lean).
   The request supplies script presence. The remaining record
   settings are strip-all, incremental recording, emitted relocations
   and version script presence. With default settings and no script
   the caller selects the unrelaxed fast callback even for one
   global. Recording origins selects general assignment. Stripping
   also selects general assignment and ignores the returned record.
   In each case the request for one symbol per task becomes a run
   of 1,024. The resulting context supports the same initialized
   writers in every permitted worker order.

   The [translated constructor](../verification/aeneas/LinkGlobalUndefined.lean)
   starts a global with a weak undefined definition, undefined rank,
   no strong reference and cleared flags. Splitting a name into its
   pointer and 32-bit length preserves the original slice on readback,
   including empty and non-UTF-8 names. A length that cannot fit in
   32 bits fails the pointer adapter's conversion. The [native test](../crates/bald-resolve-types/tests/undefined_name.rs)
   checks the initial state and that moving the globals preserves
   the borrowed slices.

   [Coalesced COMMON definitions](../verification/aeneas/LinkStorageAddress.lean)
   use the translated block-relative address calculation in both modes.
   Every retained COMMON winner has a packed output row on the reference
   layout. An independent image can use its observed contribution bases.
   Command-line assignments use the plan.

   For all eight definitions, the [control proof](../verification/aeneas/control/GlobalProof.lean)
   checks the compiled `resolve_general` at every block position.
   [Its graph](../verification/aeneas/control/GlobalGraph.lean) keeps
   writes to the value, definition and result, and the calls that
   supply values. The [termination proof](../verification/aeneas/control/GlobalProgress.lean)
   shows that each choice of test results yields the same trace in
   both directions, including on error. The
   [negative tests](../verification/aeneas/control/GlobalEffectsChecks.lean)
   remove each observed write, exchange branch destinations and try
   self-loops. These results describe normal control flow given the
   predicates and outcomes of calls. They leave memory validity,
   calculations inside calls and the contents of optional records
   to separate proofs.

   The [placement operands](../verification/aeneas/control/GlobalOperands.lean)
   follow the winning file and symbol IDs through the real section
   lookup, the placement slice and the comparisons against
   `DROPPED` and `EH_FRAME_SEC`. The
   [value operands](../verification/aeneas/control/GlobalSources.lean)
   check the inputs to both section calls, the IFUNC replacement,
   COMMON, absolute and zero values and the recursive weak redirect.
   [Override checks](../verification/aeneas/control/GlobalOverrides.lean)
   follow a linker-defined name through `linker_value`, `anchor_value`
   and `anchor_word`, and include the PowerPC64 PLT adjustment and the
   matching copy address in `dynamic_value`. They do not look inside
   the functions that apply the Thumb bit, the IPLT address and the
   32-bit word of X32 (`callable_value`, `anchor_value`, `anchor_word`).
   Aeneas translates those, and [GlobalValues](../verification/aeneas/GlobalValues.lean)
   covers what x86-64 needs from the first. The
   [mutation tests](../verification/aeneas/control/GlobalSourceChecks.lean)
   remove 161 individual typed definitions and substitute 26 incorrect
   operands.

   The [fast dispatch proof](../verification/aeneas/control/GlobalFallback.lean)
   checks the direct path and fallback on all definitions. Even a
   failing TLS offset computation follows the direct value write.
   A fallback passes the same mutable pair and global index to the
   general resolver, propagates errors and compacts only successes.
   The [operand checks](../verification/aeneas/control/GlobalFallbackInputs.lean)
   include the section-index bounds and the two fields copied into
   a compact record. The tests cover all 2,048 combinations of
   definition and flags, 69 deletions and 14 substitutions.

   [Each definition](../verification/aeneas/control/GlobalDefinitionRoutes.lean)
   has a unique trace for given test results. The [interpreter](../verification/aeneas/control/GlobalStored.lean)
   identifies the last value stored, including a prior value left
   intact by a COMMON read or an early failure. Record construction
   can fail after a write. [The combined invocation](../verification/aeneas/control/GlobalInvocation.lean)
   connects the fast caller's result test to the general call.
   Only a weak undefined symbol can redirect. Its linker-defined
   retry uses the same mutable pair and cannot redirect again.
   [Examples](../verification/aeneas/control/GlobalInvocationChecks.lean)
   replay the extracted programs, including both retry outcomes.
   These proofs classify the source of a value. Numeric results
   still depend on the computations supplying that source.

   For live fresh static winners the [numeric proof](../verification/aeneas/LinkResolverWinner.lean)
   supplies those computations. It decodes the winning definition's
   compact file and symbol indices. [Real-section lookup](../verification/aeneas/LinkResolverPlacement.lean)
   and the placement slice supply the input to the
   [compiled dispatch](../verification/aeneas/LinkResolverChoice.lean).
   A live ordinary row enters the direct path exactly when the caller
   chose fast mode and the raw section index is below `0xff00`.
   The [translated fast routine](../verification/aeneas/LinkGlobalTable.lean)
   accepts the caller's global index, old value and borrowed global
   spelling. [General assignment](../verification/aeneas/LinkResolverRead.lean)
   uses the translated section value for ordinary, extended-index
   and absolute inputs. Even an in-bounds `SHN_ABS` has no placement.
   Both paths recover the winning address and SIZE operand.

   [COMMON](../verification/aeneas/LinkResolverCommon.lean) reads the
   slot installed by the block packer and the assignment loop.
   For a checked layout the same address can be computed from its
   output base and contribution offset. The [static cases](../verification/aeneas/LinkResolverGlobal.lean)
   also cover explicit absolutes, weak misses, deferred undefineds
   and discarded COMMONs. A command-line assignment uses its value
   from the static plan. Script evaluation, dynamic providers and
   optional output record contents remain outside this numeric proof.

   [Resolver.invoked](../verification/aeneas/LinkResolverCaller.lean)
   runs the same policy and [paired workers](../verification/aeneas/LinkResolverWorker.lean)
   with a separate starting value column. For every spelling read by
   a live relocation the [setup and callback](../verification/aeneas/LinkResolverSetup.lean)
   use the numeric resolver. The absolute global index fits the host
   word. A COMMON entry reads the address installed before chunking.
   [Misses](../verification/aeneas/LinkResolverLive.lean) distinguish
   an unresolved weak target from an absent required definition.
   Names with no live relocation retain their previous eager
   observations. This is a restriction of the proof to observed
   values. The native workers process the whole global slice.
   Every permitted schedule constructs the same file symbol context
   consumed by the initialized writers in `Batch.link_scheduled`.

3. [Collect](../verification/aeneas/LinkBatchSymbols.lean) runs that
   lookup once per physical symbol slot, including the null entry
   of a present table. [A symbol-free input](../verification/aeneas/LinkBatchLoop.lean)
   has zero slots, accepts an empty name list and passes its initialized
   sections through either writer unchanged. Every active
   decoded row indexes the same decision as the reference. Resolution
   does not depend on the relocation kind, offset or intermediate
   buffer. Unused symbols may stay unresolved.
4. [The dispatch table](../verification/aeneas/LinkBatchSymbols.lean)
   reads the first nonlocal slot from `sh_info` at byte 44 of the input
   ELF64 symbol table header. The reference reader checks the entire
   partition, including the null symbol. [A proof](../verification/LinkReferenceDefinitions.lean)
   shows that a row precedes this boundary exactly when its binding
   is local. Both writers and [the size view](../verification/aeneas/LinkBatchSizes.lean)
   use this same boundary. [The default file map](../verification/aeneas/LinkBatchRoutes.lean)
   assigns the first global slot with the same symbol key and weak
   binding as the representative. Repeated queries get a single ID.
   Both Rust lookups use this ID to reach the representative in a
   normalized defining file. The input index still selects where to
   write the value and which symbol to inspect for an undefined weak.
   Weak misses carry no defining symbol. The address, flags, sizes and
   definitions are fixed before either writer starts. The same zero-valued
   symbol can supply an address of zero and a size of 23 at several sites.
5. [Local assignment](../verification/aeneas/LinkLocalFind.lean) uses
   the input symbol number and the translated ELF symbol reader. For
   ordinary locals it runs the [thunk planner's value lookup](../crates/bald-layout-local-value/src/lib.rs).
   The planner and the non-cursor eager walk share
   [ordinary_address](../crates/bald-layout-local-value/src/lib.rs)
   when no deletion moves a symbol. [The helper](../verification/aeneas/LinkLocalLookup.lean)
   decodes the complemented output section index and adds the output
   address, placement offset and symbol value. It rejects a missing
   output row and leaves absolute symbols and special placements to
   the fallback.
   [The proof](../verification/aeneas/LinkLocalRead.lean) rules out
   wraparound. It uses the translated `sym_real_section` to recover
   the placement index from either the direct field or the linked
   32-bit word at the same symbol number. This includes real sections
   numbered `0xfff1`, `0xfff2` and `0xffff`. For an absolute symbol the
   translated fallback reads
   the same slot again and returns its value before any deletion lookup.
   Size relocations take the size of that slot. The null symbol remains
   a separate anonymous target.

   [The file view](../verification/aeneas/LinkLocalTable.lean) places
   the current object at index zero. On a fresh reference layout the
   local lookup and both global modes share the packed output section
   numbers and contribution offsets. On a different audited layout the
   placements share one zero base, with each observed section address
   stored as its offset. The
   [physical lookup](../verification/aeneas/LinkLocalPhysical.lean)
   also works for arbitrary file numbers and placement offsets.
   These are static ELF64 lookups without relaxation deletions, IFUNC
   dispatch, merge maps or frame-label remapping. The proof covers the
   planner function, including its call into `section_sym_value` for
   absolutes.

   [The serial local loop](../crates/bald-layout-local-value/src/eager.rs)
   starts with zeroed values and flags. It walks from
   the null symbol to the first global, calling a visitor for each pair
   of mutable slots. [The loop proof](../verification/aeneas/LinkSlotPrefix.lean)
   allows private visitor state, such as a count of output records. It
   proves that the prefix contains each computed pair and that the
   global suffix is still untouched.

   [The replay's visitor](../verification/aeneas/LinkSlotVisitor.lean)
   uses the values above and the translated Rust flag calculation.
   For a non-TLS symbol, both a missing section and any live ordinary
   placement give just the wide-address bit when required. This also
   holds for section symbols. The replay uses a representative ordinary
   row for that calculation. It does not translate the complete
   `visit_local` callback, local record emission or the parallel walk.
6. [Eager global assignment](../verification/aeneas/LinkSlotLoop.lean)
   runs the translated [assign_globals](../crates/bald-layout-assign-locals/src/lib.rs)
   and `fill_globals` functions. Rust selects the file's ID map and
   enumerates the suffix starting at `sh_info`. The callback indexes
   the map by the relative offset and calls `global_slot`. The loop
   writes both arrays at the absolute ELF symbol index.
   [The proof](../verification/aeneas/LinkSlotWrites.lean)
   preserves both lengths and the complete local prefix. The
   [per-row contract](../verification/aeneas/LinkSlotRows.lean) allows
   repeated and unordered global IDs. The [mask](../verification/aeneas/LinkSlotMask.lean)
   checks the sweep bitmap. For a zero-valued section definition the
   [discard test](../verification/aeneas/LinkSlotRefines.lean) follows
   its defining file's placement. Zero by itself does not mean discarded.

   [The native file map](../verification/aeneas/LinkKeyRows.lean) can
   also supply that per-row contract. A partitioned archive numbers a
   present key by its word's first global plus the [number of earlier
   set bits](../verification/aeneas/LinkKeyRank.lean). Rust's
   [name lookup](../verification/aeneas/LinkKeyLookup.lean) returns no
   global for key zero, a missing word or a clear bit. For each present
   key the [tagged file slot](../verification/aeneas/LinkKeyRebase.lean)
   and name index give the same ID after rebasing. The proof also
   covers an unkeyed occurrence with a matching shard entry. Installing
   these IDs runs the eager loop with the live or discarded globals
   above.

   The [occurrence lookup](../verification/aeneas/LinkKeyChoice.lean)
   skips empty names and empty partitions before even indexing a
   retained row. Otherwise it drops the low two flags, probing the
   archive table only when the row or key is absent. The proof
   propagates index and probe failures and checks the reserved tag
   bit before applying the partition bound. A key of zero or one
   beyond the partition goes unkeyed. For every accepted key, the
   [returned cell](../verification/aeneas/LinkKeyAccept.lean) is at
   exactly the key minus one. Retention and probing agree whenever
   they supply the same key.

   [Collecting rows](../verification/aeneas/LinkKeyGather.lean)
   identifies each accepted cell by its position in the zero-filled
   array. The [marking proof](../verification/aeneas/LinkKeyMark.lean)
   allows workers to finish in any order. Two workers may both read
   zero and store one, or a worker may skip a byte already marked.
   Every completion order admits an execution and yields exactly the
   set of accepted cells. [mark_exact](../verification/aeneas/SeenKeys.lean)
   proves for the shipped function which key a name gets, and that its
   byte is one afterwards. The proof
   assumes the workers finish before packing starts and models their
   observed actions without formalizing the Rust memory model.

   The [whole-section result](../verification/aeneas/LinkBatchRefines.lean)
   also runs with [the IDs Rust publishes](../verification/aeneas/LinkBatchNative.lean).
   Each global ID indexes an [owner table](../verification/aeneas/LinkBatchNumbering.lean)
   of the link's global count. The normalized defining file uses the
   first occurrence of that ID in the input. Earlier shards can therefore
   push the ID beyond this file's symbol count. Given one numbered
   occurrence per global slot, IDs in range and equal destinations
   for slots sharing an ID, both writers produce the very same section
   buffer as the default replay. This includes the size lookup, which
   follows the ID back to its owner. No condition is imposed on the
   order of IDs or how many times a global is used.

   Rust [borrows the finished array](../verification/aeneas/LinkKeyWords.lean)
   in groups of eight bytes, then eight groups per word. For an aligned
   partition both borrows leave empty remainders. [Each flag](../verification/aeneas/LinkKeyChunks.lean)
   still identifies its original occurrence byte. The translated
   [range operation](../verification/aeneas/LinkKeyWindow.lean) selects
   a shard's words from that shared view and runs the numbering loop.
   This includes empty shards and ranges starting after the first word.

   The [byte proof](../verification/aeneas/LinkKeyByte.lean) checks the
   little-endian load, wrapping multiply and shift on all 256 inputs.
   [The word loop](../verification/aeneas/LinkKeyWord.lean) preserves
   the order of all 64 flags. [Numbering](../verification/aeneas/LinkKeyNumbering.lean)
   and [rebasing](../verification/aeneas/LinkKeyTable.lean) fill both
   slices from arbitrary old contents. For each covered key the
   [resulting ID](../verification/aeneas/LinkKeyRange.lean) counts
   earlier presence bytes, including any previous range of that shard.
   This assumes word-aligned disjoint slices installed at the original
   offsets, valid counts and matching name entries. Hash table probing
   and publication of the slices remain outside the proof. [A native test](../crates/bald-resolve-shards/tests/sparse_exclusions.rs)
   compares the file slots and lookups with independent shard and key
   order on a partitioned table of 16,384 names.

   The [shard loop](../verification/aeneas/LinkKeyBases.lean) computes
   the start of each range by adding both kinds of names in all earlier
   shards. It checks each addition, including the sum within one shard.
   Success gives disjoint ranges and the exact global count, including
   empty shards and totals up to `u32::MAX`. On overflow Rust reports
   failure before allocating the global array. The proof identifies the
   bases already written and shows that later entries are untouched.

   [Unkeyed names](../verification/aeneas/LinkKeyMapped.lean) follow
   the keys in each shard. The translated entry comparison checks both
   the confirmation hash and the name length. A replay in file and symbol
   order calls Rust's [insertion helper](../verification/aeneas/LinkKeyExtra.lean)
   for each new pair. The [scan proof](../verification/aeneas/LinkKeyOrder.lean)
   gives every occurrence the position of its first insertion. Rebasing
   the file slot and looking up the final entry agree even after later
   insertions. This treats the hash table as a search of its entries
   and assumes that distinct names in a shard have distinct pairs.

   For one consecutive range of whole words per shard, including empty
   ranges, the [combined proof](../verification/aeneas/LinkKeyRegions.lean)
   starts with the presence bytes and unkeyed names. It [derives both
   counts](../verification/aeneas/LinkKeyPrepare.lean), runs the global
   prefix sum, rebases each shard and [joins the slices](../verification/aeneas/LinkKeyJoin.lean)
   in order. This supplies the window assumption above. A present key's
   rank increases strictly at the next present key. Within a shard,
   [two occurrences](../verification/aeneas/LinkKeyShard.lean) have
   the same local number only for the same key or unkeyed pair.
   The input still has to fit the native counts and host slices.

   The [partition construction](../verification/aeneas/LinkKeyPlan.lean)
   needs just the range widths, the gathered labels and the finished
   array. It computes each offset, initializes both output slices and
   keeps unkeyed comparisons in encounter order. The [range proof](../verification/aeneas/LinkKeyRanges.lean)
   runs the translated operations on the whole array and obtains the
   same per-shard inputs. If every key belongs to its [owning range](../verification/aeneas/LinkKeyHome.lean)
   and every unkeyed row names an existing shard, the table [admits
   exactly the collected labels](../verification/aeneas/LinkKeyCoverage.lean).
   An unused archive key cannot acquire a slot.

   [Enumerating each shard](../verification/aeneas/LinkKeyItems.lean)
   recovers its live labels without duplicates. A marked position
   cannot overflow the key field because a successful lookup returned
   that key. The [complete enumeration](../verification/aeneas/LinkKeyLive.lean)
   is a permutation of the distinct input labels. For any worker order
   the [allocation proof](../verification/aeneas/LinkKeyGathered.lean)
   now takes a bound on the number of distinct labels and returns
   exactly that count, along with the installed tables and their bases.

   [The name scan](../verification/aeneas/LinkBatchNames.lean) starts
   at the physical `sh_info` boundary and reads every nonlocal row with
   the translated ELF symbol, binding and string readers. It recovers
   the original name bytes and undefined-weak flag in file order, even
   for unused slots. An absent symbol table yields an empty list.

   [Scanning the selected files](../verification/aeneas/LinkBatchActive.lean)
   first runs the archive worklist. Each selected object contributes
   its nonlocal rows once in the order of that list, even when the
   object supplies no initialized bytes. A row keeps its physical file
   index and its zero-based global slot. Command assignments add no
   rows. [Every initialized contribution](../verification/aeneas/LinkBatchUsed.lean)
   comes from a selected file and refers back to the same slots,
   regardless of how many sections it contributes.

   The translated [shard calculation](../verification/aeneas/LinkKeyRoute.lean)
   selects the low four bits of the route hash on both host widths.
   [Per-file metadata](../verification/aeneas/LinkBatchMetadata.lean)
   supplies the retained row using that file's global index. The proof
   assumes the name length fits in 32 bits, the archive key fits under
   the tag bit and any retained nonzero key agrees with a fresh probe.
   Empty names and empty partitions bypass the key checks. With hash
   values and probe answers supplied per spelling, [the full scan](../verification/aeneas/LinkBatchCollected.lean)
   gives the same labels for every worker completion order.

   The [translated archive probe](../verification/aeneas/LinkArchiveProbe.lean)
   computes the shard, tests the confirmation hash and length on
   each candidate and returns the stored ordinal. The
   [Bloom filter](../verification/aeneas/LinkArchiveBloom.lean)
   accumulates marks in any order and admits exactly the hashes
   sharing their top 19 bits with a mark. A false positive still
   runs the full comparison. The [hash table interface](../verification/aeneas/LinkArchiveKey.lean)
   requires that every visited candidate belongs to the shard and
   every entry with the requested confirmation hash is reachable.
   Candidate order and extra comparisons are unrestricted. The
   [ordinal proof](../verification/aeneas/LinkArchiveOrdinal.lean)
   checks both overflow paths and shows that neither provider flag
   changes the one-based key.

   Given routed archive definitions, [the builder](../verification/aeneas/LinkArchiveBuild.lean)
   counts duplicates when rounding each of the sixteen
   [capacities](../verification/aeneas/LinkArchiveRanges.lean) up to
   a multiple of 64. Only first occurrences consume ordinals. The
   [lookup result](../verification/aeneas/LinkArchiveQuery.lean)
   follows for every query, including unregistered hashes that pass
   the filter. The [occurrence scan](../verification/aeneas/LinkArchiveNames.lean)
   uses that callback for each selected row. Given this partition,
   [the fresh image](../verification/aeneas/LinkArchiveImage.lean)
   needs no supplied keys or ranges and can use the callback alone.
   It assumes the shard, confirmation hash and length distinguish selected
   spellings. The host bounds cover record counts, the packed ordinal
   and the reserved tag. Computing the hashes and deciding
   provider flags remain separate steps.

   The [insertion loop](../verification/aeneas/LinkArchiveInsert.lean)
   starts with empty [buckets](../verification/aeneas/LinkArchiveBuckets.lean).
   Any number of different confirmations can share a bucket. A miss
   runs the same Rust entry constructor as the vacant branch, including
   the checked ordinal and the increment of the used count. A hit leaves
   the count alone. The proof attaches the supplied final flags when
   inserting, since the comparison and ordinal key ignore them.
   [Collecting all sixteen results](../verification/aeneas/LinkArchiveFill.lean)
   gives the candidate interface above. [Rounding](../verification/aeneas/LinkArchiveCapacity.lean)
   reserves at most 1,008 extra slots in total. The model covers
   collisions and bucket insertion. Allocation and probing inside
   hashbrown remain outside it.

   The [Rust reuse checks](../verification/aeneas/LinkArchivePolicy.lean)
   require the stored length to match and the number of ranges to
   be a power of two at least as large as the shard count. When
   keyed numbering is enabled, at most one eighth of occurrences
   may lack retained rows. Dividing the total by eight keeps the
   comparison exact up to the largest host count.

   For [unrenamed members](../verification/aeneas/LinkArchiveCapture.lean),
   the retained word is the ordinal with both provider bits or
   exactly zero for an absent or skipped lookup. The
   [publication directory](../verification/aeneas/LinkArchiveStorage.lean)
   skips empty members and records offsets into one retained array.
   [Retrieval](../verification/aeneas/LinkArchiveRetrieve.lean)
   checks the table bound, metadata address and length. It assumes
   live nonempty metadata identifies the corresponding member and
   represents the raw pointer as a view into the retained words.
   [Counting returned slices](../verification/aeneas/LinkArchiveCount.lean)
   includes zero words. The [dispatch](../verification/aeneas/LinkArchiveDispatch.lean)
   uses that count, the caller's switch, the filter flag and the
   published boundaries. Both keyed numbering and fallback supply
   the [fresh image](../verification/aeneas/LinkArchiveSelected.lean),
   including physical symbol reads and initialized section writes.

   [Extraction](../verification/aeneas/LinkArchiveExtract.lean)
   uses that same index before occurrence numbering. The
   [directory](../verification/aeneas/LinkArchiveInput.lean)
   takes the archive's external definitions in declaration order.
   Decoding a key formed from ELF bytes recovers its original spelling.
   A hit on ordinal `n` reads or updates [definition state](../verification/aeneas/LinkArchiveState.lean)
   at `n - 1`. A miss cannot supply a member. The
   [demand check](../verification/aeneas/LinkArchiveDemand.lean)
   compares the request and candidate ordinals, checks archive order,
   and filters weak references and ineligible COMMON upgrades.
   Regular definitions come first. Each extraction promotes the
   member's definitions before rescanning. In reference probe order,
   this yields [the same selected files and fresh image](../verification/aeneas/LinkArchiveChosen.lean)
   for either numbering path. [Every live demand](../verification/aeneas/LinkArchiveExternal.lean)
   comes from a command root or a named ELF row. The proof assumes
   distinct shard and stamp combinations for different external
   names across the input, including unselected members. The hash
   functions and provider flags remain inputs.

   With the unfiltered sixteen-shard builder,
   [publishing selected files](../verification/aeneas/LinkArchivePublished.lean)
   uses compact file indices to model distinct live metadata addresses.
   Every active row gets its own file’s words. This makes the retained
   count equal to the occurrence count even when all the words are zero.
   [The assembled link](../verification/aeneas/LinkArchiveAssembled.lean)
   constructs both the index and this publication. It reaches extraction,
   occurrence numbering and initialized writes using the caller’s switch.
   The address model assumes stable live storage. It does not check
   allocator internals or raw pointer lifetimes.

   The [translated shard selector](../verification/aeneas/LinkArchiveShards.lean)
   uses one shard for fewer than 16,384 definitions and sixteen
   otherwise. For a [single shard](../verification/aeneas/LinkArchiveSingle.lean)
   all names start in the same bucket directory. Clearing the low four
   bits for routing preserves the Bloom bit. The [physical query](../verification/aeneas/LinkArchiveDirect.lean)
   uses the original hash. Every hit fits the exact definition count
   without padding. There are no ranges, so [numbering](../verification/aeneas/LinkArchiveDirectRows.lean)
   uses unkeyed IDs even with complete retention. In this mode the
   confirmation and length alone must distinguish external spellings.

   [The production choice](../verification/aeneas/LinkArchiveProduction.lean)
   supplies the index, extraction state, selected rows and fresh image
   in both cases. It counts the input’s external archive definitions,
   with no query filter or version aliases. It assumes the caller’s
   definition counts agree with those records. A [Rust boundary test](../crates/bald-resolve-lazy-table/tests/shard_count.rs)
   checks the empty table, 16,383, 16,384 and 16,385 definitions at
   one and four workers. Duplicates take up capacity and leave the
   next ordinal unchanged.

   Within each file the [bucket proof](../verification/aeneas/LinkScatterRows.lean)
   gives each row a position from its shard and the number of earlier
   rows in that shard. The sixteen ranges are disjoint and cover the
   whole nonlocal suffix. From the counts of those rows, the translated
   [Rust offset loop](../verification/aeneas/LinkScatterOffsets.lean)
   produces all seventeen boundaries. A 32-bit bound on the file's
   nonlocal count suffices for every intermediate sum. The [native
   test](../crates/bald-resolve-shards/tests/sparse_exclusions.rs)
   interleaves all sixteen shards across two objects with an empty file
   between them and compares IDs with the physical symbol table order.

   [Counting the rows](../verification/aeneas/LinkScatterCounts.lean)
   starts with sixteen zero counters. The [scatter replay](../verification/aeneas/LinkScatterWalk.lean)
   uses the returned offsets as cursors, advancing one cursor per row.
   [Every write](../verification/aeneas/LinkScatterStore.lean) reaches
   an unused in-bounds slot. All slots are initialized when the walk
   ends, and each cursor reaches the start of the next range.
   [Reading those ranges](../verification/aeneas/LinkScatterRanges.lean)
   in file order gives exactly the original rows filtered by shard.
   The [selected-file proof](../verification/aeneas/LinkBatchBuckets.lean)
   derives the 32-bit suffix bound from the null entry or the absence
   of a symbol table. [Each worker](../verification/aeneas/LinkBatchEncounter.lean)
   then sees exactly the unkeyed comparisons used in the allocation
   for both writers. This covers the ordinary path without symbol
   wrapping. The count and scatter walks are replays over the rows,
   with the Rust offset loop and name lookup translated directly.

   [ScatteredNames](../verification/aeneas/ScatteredNames.lean) proves the
   two loops themselves, as Aeneas translates them. Each name gets a place
   of its own in the range of its shard, in the order of the file. The
   offsets between the two loops come from the sums proved above.

   Rust's [occurrence constructors](../verification/aeneas/LinkOccIdentity.lean)
   keep the key flag separate from a 31-bit length. All ones in the
   length field select a wrapped name. Before scattering, the
   [translated length check](../verification/aeneas/LinkOccCheck.lean)
   rejects any original name at or above that sentinel. A short
   string table needs no scan because each name ends before its NUL.
   Larger tables remain valid when their individual names fit. A read
   before numbering returns the original length and confirmation
   hash. [Local numbering](../verification/aeneas/LinkOccStore.lean)
   puts the ID in the high half of the word, clearing the low half
   for an original name and preserving a wrapped name's side index.
   The [atomic adapter](../verification/aeneas/OccData/FunsExternal.lean)
   exposes the store argument to an arbitrary observer. The proof
   identifies it uniquely and checks the next read assuming that
   the shard owns the write and the next phase sees the stored word.

   The [input bound](../verification/aeneas/LinkBatchLengths.lean)
   follows the symbol table's `sh_link` and uses the checked NUL of
   each physical name. [Across the selected files](../verification/aeneas/LinkBatchChecked.lean)
   the length checks succeed exactly when every nonlocal name fits.
   The [stored index](../verification/aeneas/LinkBatchAbsolute.lean)
   adds the first-global boundary at byte 44 of the symbol table
   header to the suffix index. The host addition and 32-bit cast
   preserve the absolute row used by both name and binding readers.

   The [occurrence builder](../verification/aeneas/LinkBatchPack.lean)
   uses the key lookup, absolute row and translated constructor.
   [Each record](../verification/aeneas/LinkBatchRecords.lean) carries
   the physical symbol index and key flag. After [scatter](../verification/aeneas/LinkBatchPackedFile.lean),
   the worker reads comparisons from the records between its offsets,
   using only the payload to skip keyed entries and recover the
   confirmation hash and length. [In file order](../verification/aeneas/LinkBatchPackedRanges.lean)
   these reads supply every unkeyed input of the numbering pass.
   [Both writers](../verification/aeneas/LinkBatchPacked.lean) use the
   resulting table. A shard exceeding the local ID limit still
   reaches the same rejection before the global prefix sum.

   An [unkeyed mask](../verification/aeneas/LinkScatterMask.lean)
   starts at zero in each file. A zero key sets the bit for its shard.
   A nonzero key preserves every bit. [Testing a bit](../verification/aeneas/LinkScatterSkip.lean)
   therefore permits the worker to skip the file exactly when that
   shard has no unkeyed comparisons. Its bucket may still contain
   keyed names. [The worker replay](../verification/aeneas/LinkBatchSkips.lean)
   checks each file's mask before iterating its slice and supplies the
   same ordered comparisons to the allocation used by both writers.

   [fit_exact](../verification/aeneas/SeenKeys.lean) proves the limit of
   names in a shard. Tests cover that the worker carries the keyed count
   between ranges and gives map entries and file IDs the same base.

   [number_exact](../verification/aeneas/ShardTable.lean) proves which slot
   a symbol has, that only a keyed name reads it, which number the name
   gets and that the slot holds the global number afterwards. The
   [loop](../verification/aeneas/ShardWalk.lean) that visits every
   file and symbol is proved from the translated Rust.

   In `resolve_symbol`, Rust pairs the **absolute symbol index** with the
   compact file number, not with the suffix index used for publication.
   [SymbolStep](../verification/aeneas/SymbolStep.lean) proves what the
   function does to a global in both modes. Tests cover what it notes
   besides: the section that was selected and what a selection displaces.

   [Counting one shard](../verification/aeneas/LinkKeyCensus.lean)
   in the permutation of distinct spellings gives the actual sum of
   keyed and unkeyed counts, even for an uneven partition. The
   [host-width additions](../verification/aeneas/LinkKeyLimit.lean)
   fit on both host widths under the global 32-bit bound. The
   [worker checks](../verification/aeneas/LinkBatchLimit.lean) use
   Rust's translated `LOCAL_MASK`. Exactly 2²⁸ distinct names in a
   shard are allowed. [Guarded numbering](../verification/aeneas/LinkBatchGuarded.lean)
   passes the same counts to the global prefix sum when every shard
   fits and reaches a panic in the replay if any shard is too large.
   Every local number in an accepted shard then fits in 28 bits.

   During [file-slot publication](../verification/aeneas/LinkBatchCarry.lean)
   subtracting the file's first-global boundary from the stored symbol
   number recovers the original suffix position. Only the keyed path
   reads the temporary word there. The [other path](../verification/aeneas/LinkBatchLocal.lean)
   reads the ID stored in the occurrence from the [worker's entry](../verification/aeneas/LinkBatchPackedWorkers.lean).
   [Resolution](../verification/aeneas/LinkBatchPackedWalk.lean) visits
   the full ranges, including keyed rows skipped during comparison.
   [Both paths](../verification/aeneas/LinkBatchPublish.lean) recover
   the exact index in the shard's region. Rebasing it gives the ID
   returned by the [name index](../verification/aeneas/LinkBatchPublication.lean)
   and used by [both writers](../verification/aeneas/LinkBatchPublished.lean).
   This replay assumes visibility of the completed worker stores
   across the phase boundary.

   The [completed shard visits](../verification/aeneas/LinkWorkerVisits.lean)
   address a permutation of the selected file slots. Every
   [physical suffix position](../verification/aeneas/LinkWorkerSlots.lean)
   occurs once, including repeated names and rows that no relocation
   uses. Each [publication](../verification/aeneas/LinkWorkerWrite.lean)
   reads the current array, computes the index from the occurrence
   and stores the rebased ID there. It leaves every other word alone.
   The [array proof](../verification/aeneas/LinkWorkerFiles.lean)
   permits any completion order for these stores. Selected files
   have no uninitialized words and unselected files are unchanged.
   Reading in extraction order produces the exact nested slices
   in the [fresh resolution](../verification/aeneas/LinkEagerPlaced.lean).
   The argument concerns the file-slot operations. Each shard still
   processes its private binding and initialization state in visit
   order. It assumes disjoint array storage and visibility at join.

   Rust's [initialized-slot tracker](../crates/bald-resolve-shard-state/src/lib.rs)
   allocates one word per 64 slots, rounding up for a partial final
   word. The [translated indexing](../verification/aeneas/LinkReadyBit.lean)
   uses the zero-based local ID. A [bit update](../verification/aeneas/LinkReadyWord.lean)
   preserves every other position including padding. When each first
   visit marks its slot, the [initialized count](../verification/aeneas/LinkReadyState.lean)
   is exactly the number of distinct visits. The count reaches the
   region length if and only if every slot has been visited.

   The [region proof](../verification/aeneas/LinkReadyRegion.lean)
   models an unwritten slot by `none` and an initialized payload by
   `some`. It runs the translated tracker at every visit. The first
   visit writes an empty slot before marking it ready. A repeat reads
   an initialized slot without invoking the constructor. The [walk](../verification/aeneas/LinkReadyWalk.lean)
   records that distinction for every row in order. Given coverage of
   all local IDs and consistent payloads for repeated IDs, the [final
   prefix](../verification/aeneas/LinkReadyFinish.lean) is the whole
   region, in local ID order. [FirstWrites](../verification/aeneas/FirstWrites.lean)
   proves the same of the shipped functions that write, mark, borrow
   and hand out the globals.

   For an original occurrence, the [name reconstruction](../verification/aeneas/LinkReadyOriginal.lean)
   uses the stored length and absolute symbol number after publication.
   The [translated ELF reader](../verification/aeneas/LinkReadySpelling.lean)
   recovers the string offset. A terminator inside the linked string
   table proves that [adding the length and borrowing the range](../verification/aeneas/LinkReadyBorrow.lean)
   are safe. The empty case takes no slice of the string table. Reading
   the initialized global returns exactly the bytes of the selected
   input row even when the local number has replaced the confirmation hash.
   [name_exact](../verification/aeneas/ShardTable.lean) proves the same of
   the shipped function, also for empty names and for the side table of
   wrapped names. Only original names enter the reconstruction proof.

   [Initialization from selected files](../verification/aeneas/LinkReadyImage.lean)
   discharges the coverage and consistency conditions of the region
   proof for all 16 shards. [Inverting the directory](../verification/aeneas/LinkReadySource.lean)
   finds a selected input row for each local number, even if no relocation
   uses it. The [ordered visits](../verification/aeneas/LinkReadyVisits.lean)
   use the actual key or local-number read from each published record.
   The [first visit](../verification/aeneas/LinkReadyCover.lean)
   determines the borrowed spelling. Later visits to that number have
   identical bytes. The [final name region](../verification/aeneas/LinkReadyNames.lean)
   has no holes, and each file slot points to its own spelling at the
   rebased ID. This models the immutable name fields of the globals.
   It does not replay changes to each definition during the walk.

   [Joining the exposed regions](../verification/aeneas/LinkReadyJoin.lean)
   gives one array of borrowed names, with the global count as its length.
   [Reading by ID](../verification/aeneas/LinkReadyGlobal.lean)
   recovers the bytes of every selected row. Conversely, every valid
   ID has such a row. The [order proof](../verification/aeneas/LinkReadyOrder.lean)
   recovers the native sequence of labels from those bytes and shows that
   the array contains each distinct selected spelling exactly once.

   [One fresh target table](../verification/aeneas/LinkReadyTable.lean)
   runs the selector once per ID with the [initial fields](../verification/aeneas/LinkReadySeed.lean)
   of that name's translated constructor. The two translations use
   different pointer representations. The proof allows any opaque
   address for each immutable name. The [query](../verification/aeneas/LinkReadyQuery.lean)
   takes its key from the borrowed bytes. Only a missing definition
   uses the weak bit, taken from the first matching writer input.
   [The result](../verification/aeneas/LinkReadyFields.lean)
   supplies the eager address and SIZE observations at every ID either
   writer can inspect, for GNU selection and ordinary LLD selection.
   The simulated defining slots in those writer contexts are still
   per-file representatives. The table records an unresolved target as
   `none`, with no requirement that unused rows resolve.

   The [defining file table](../verification/aeneas/LinkDefiningRows.lean)
   uses selected inputs in extraction order. Its compact file numbers
   can differ from physical archive positions. A [file-backed winner](../verification/aeneas/LinkDefiningWinner.lean)
   has a selected file, an absolute symbol index and the decoded ELF
   size even when no relocation uses it. The [row lookup](../verification/LinkReferenceWinnerRow.lean)
   needs no output layout. The [translated ID constructor](../verification/aeneas/LinkDefiningId.lean)
   checks both conversions for every pair of 32-bit inputs. Its extracted
   assertions fail on larger inputs. The table must fit the host and
   have at most 2³² files. A [native test](../crates/bald-resolve-shards/tests/sparse_exclusions.rs)
   checks used and unused definitions in two file orders, including
   zero-valued absolutes, weak replacements and an unused COMMON
   whose size and alignment come from different files.

   The [binding replay](../verification/aeneas/LinkDefiningReplay.lean)
   keeps the actual global returned by the Rust selectors for each name.
   It preserves the original name pointer and length, rules out a
   duplicate-strong report on a sound input and recovers the winning
   rank and definition. [Ordinary rows](../verification/aeneas/LinkDefiningState.lean)
   carry the selected input ID, COMMON carries the merged size and
   alignment, and a missing name keeps the initial definition. The
   [LLD replay](../verification/aeneas/LinkDefiningPolicies.lean)
   agrees with GNU on this state when the name has no GNU unique rows,
   including when the first COMMON retains a noncanonical type nibble.

   The [static SIZE view](../verification/aeneas/LinkDefiningView.lean)
   starts with the borrowed spelling and the translated undefined-global
   constructor. It checks the binding result and copies the returned
   fields into the SIZE reader's types. A synthetic assignment uses
   [reserved symbol zero](../verification/aeneas/LinkDefiningSymbol.lean)
   in the adapter and takes the zero-size linker-defined branch. This
   represents its size only. A file-backed winner always has a
   nonzero index, even when its value is zero. When the input row selects
   that global, [the translated size reader](../verification/aeneas/LinkDefiningSize.lean)
   follows its file and symbol numbers, takes the COMMON payload or
   returns zero for a missing name or assignment. This assumes no
   deletions, defsym aliases or discarded dynamic sizes.

   [One shared resolution](../verification/aeneas/LinkDefiningReader.lean)
   uses the compact file table, the [published ID vectors](../verification/aeneas/LinkDefiningIds.lean)
   and the [resolved name array](../verification/aeneas/LinkDefiningGlobals.lean).
   For every active nonlocal input row it recovers the absolute symbol
   number, subtracts the first-global boundary in that same object
   and finds the selected definition by ID. Rust's SIZE lookup gives
   the winning size for **every** such row, including unused names
   and references in other objects. The [fresh-link result](../verification/aeneas/LinkDefiningImage.lean)
   ties this reader to the same IDs and borrowed names as both writer
   views, for GNU and for LLD without GNU unique definitions.

   The [section loop](../verification/aeneas/LinkBatchLoop.lean) now
   accepts any fresh dispatch input that [supplies](../verification/aeneas/LinkBatchStep.lean)
   the required tables at its live uses. Only SIZE32 and SIZE64
   require size entries. The fresh run with such an input and the
   repair run produce the same entire buffer, including bytes outside
   the written fields. The original writer views are instances.

   The [physical dispatch input](../verification/aeneas/LinkDefiningSite.lean)
   selects an object from the shared file table and uses its actual
   [ELF section index and flags](../verification/aeneas/LinkDefiningHeader.lean).
   A SIZE relocation below the first-global boundary reads its
   [own input row](../verification/aeneas/LinkDefiningLocal.lean).
   The null entry has size zero. A nonzero local's slot is its
   definition. The two SIZE codes require the byte count from
   the reference field, independently of the symbol address.

   The [fresh writer with physical SIZE tables](../verification/aeneas/LinkDefiningWriters.lean)
   uses **one resolution for every section**. Its per-file ID slice
   is exactly the one used to populate the eager address arrays.
   A [nonlocal relocation](../verification/aeneas/LinkDefiningGlobal.lean)
   selects a global by its input file, symbol index and first-global
   boundary. The [dispatch proof](../verification/aeneas/LinkDefiningSupply.lean)
   provides both local and global SIZE tables to the translated Rust
   writer. The static profile permits arbitrary scan flags with
   `GF_STATIC_SIZE` clear. That bit handles dropped dynamic providers.
   This result still uses the eager address view and a normalized
   repair target. The [complete section result](../verification/aeneas/LinkDefiningOutputs.lean)
   covers a fresh reference link, a successful byte audit and a
   stripped audit. The LLD variant changes the binding policy only,
   keeping the static GNU dispatch profile and excluding GNU unique rows.

   The [physical SIZE fixture](../verification/link_reference_defining.py)
   places two uses and their winning definition at three distinct
   symbol indices. One link starts with a weak definition and extracts
   the strong one through a backward archive reference. The other
   presents the strong definition first. Both check the resulting sizes
   and addresses for local, absolute, merged COMMON and unresolved
   symbols. The fixture compares one and four workers in each native
   mode and checks that the byte audits reject altered fields with
   and without section headers.

   The [eager file view](../verification/aeneas/LinkEagerFiles.lean) copies
   the physical symbol rows, first-global boundary and extended index
   table from the SIZE reader. [Declaration checks](../verification/aeneas/LinkDefiningPlain.lean)
   exclude section symbols and TLS in the nonlocal suffix. At address
   zero the eager loop can inspect the defining section even if no
   relocation reads that name. For `SHN_XINDEX`, the [file projection](../verification/aeneas/LinkTargetExtended.lean)
   reads the 32-bit word in the linked table at the original symbol
   number. The translated lookup returns that physical section even
   when its number is `0xff02`, `0xfff1` or `0xfff2`. A raw AMD64
   large COMMON, absolute or ordinary COMMON tag returns no section.
   This check assumes a placement slice per file.
   The [global projection](../verification/aeneas/LinkEagerGlobals.lean)
   preserves order, name pointer, length, rank and the [selected definition](../verification/aeneas/LinkEagerDefinition.lean),
   including both physical indices or both COMMON fields. Dynamic and
   deferred variants fail the projection.

   The [local visitor](../crates/bald-layout-local-value/src/eager.rs)
   used without IFUNCs or symbol-moving deletions shares its address
   calculation with the thunk planner. The [translated evaluation](../verification/aeneas/LinkLocalCases.lean)
   covers undefined, absolute, discarded and ordinary symbols, including
   missing sections and extended input indices. For these placements,
   [the Rust store](../verification/aeneas/LinkLocalFlags.lean) writes
   the planner value and sets the discard, TLS and wide bits according
   to the physical row and address. No merge lookup is needed.

   On a fresh link the [local directory](../verification/aeneas/LinkLocalDirectory.lean)
   copies both fields of every placement from the eager context in
   file order. The local visitor reads the compact file ID also used
   by SIZE and global assignment. [Every visit](../verification/aeneas/LinkLocalShared.lean)
   agrees with its single-file evaluation, including the drop flag
   and the extended section index. All values and flag bytes agree
   before the first global write. [Both initialized writers](../verification/aeneas/LinkEagerShared.lean)
   therefore produce the same complete buffers with that directory.

   The [paired runs](../verification/aeneas/LinkWorkerChunks.lean)
   use the minimum width and bitmap width recovered from the compiled
   collector. They cover exactly the global IDs, even for empty inputs
   or a short last run. The final boundary is the global count even
   when the preceding multiplication saturates. A [local write](../verification/aeneas/LinkWorkerSlices.lean)
   to either slice reaches the same ID as the record position.
   [Swept entries](../verification/aeneas/LinkWorkerCallback.lean)
   keep their global and value, with no output record. For successful
   callbacks every completion order gives the serial arrays.

   In the [fresh eager case](../verification/aeneas/LinkWorkerEager.lean)
   the bitmap is empty. Each worker takes its resolved global and
   looks up the borrowed name by ID. Its observation is the optional
   destination, including the address and SIZE. The proof permits
   any initial values covering the globals. Short storage fails before
   assignment. The [resulting context](../verification/aeneas/LinkWorkerContext.lean)
   agrees with serial assignment for all the initialized writers.
   This models the address and destination projection. Rayon iterator
   semantics, memory visibility, prefetch behavior and the complete
   emitted symbol records remain separate.

   The [shared eager context](../verification/aeneas/LinkEagerContext.lean)
   evaluates the selected addresses in global ID order, copies the
   SIZE reader's file-global vectors and uses an empty GC bitmap.
   A [file slot](../verification/aeneas/LinkEagerLive.lean) recovers
   the same address as its normalized representative. This works
   with any placement slice per selected file. At zero the Rust
   [global loop](../verification/aeneas/LinkEagerRows.lean) can set
   the import and discard bits independently. The [array proof](../verification/aeneas/LinkEagerArrays.lean)
   starts with zeroed slots and runs [the local loop](../verification/aeneas/LinkLocalPrefix.lean).
   It reads the parsed object and a one-file view of its
   [placements](../verification/aeneas/LinkLocalCells.lean), with
   dropped cells for discarded sections on a fresh link. Each
   [Rust visitor call](../verification/aeneas/LinkLocalVisit.lean)
   supplies the local address, including the null symbol. The global
   loop then loads the physical file by its compact ID. The proof
   checks every address and flag byte,
   including unused slots. The [translated merge reader](../verification/aeneas/LinkEagerInput.lean)
   can fetch each completed value directly.

   The [whole-section proof](../verification/aeneas/LinkEagerWriters.lean)
   feeds those arrays and the physical SIZE tables to the **same
   fresh writer**. All initialized sections share one resolution
   and eager context. Each starts with the input section after
   copying and produces the reference memory bytes, also recovered
   by the normalized repair path. Zero-fill parts retain their separate
   storage check. [The result](../verification/aeneas/LinkEagerImage.lean)
   covers a fresh link and successful ordinary and stripped audits.
   The LLD result keeps the static GNU dispatch profile and assumes
   no GNU unique rows. The projection between the separately
   translated Rust type families remains model code.

   For a [legacy callback list](../verification/aeneas/LinkLegacyCopy.lean),
   copying reverses whole words. The [translated Rust offset](../verification/aeneas/LinkLegacyOffset.lean)
   reverses the pointer index and keeps the byte position within
   that pointer. Applying it twice is the identity. The [decoder](../verification/aeneas/LinkLegacyDecode.lean)
   moves each field using its original offset, so a shuffled RELA
   table still writes the same slots. The validated offsets cover
   every byte of the list. Both replays therefore produce the loaded
   pointers for any initial bytes of the right length. The proof
   uses the reference decision to convert a legacy section and
   covers the static x86-64 format with one symbolic pointer per slot.

   The [address lookup](../verification/aeneas/LinkEagerOrigin.lean) can
   also start from the **same physical ID as SIZE**. Index the selected
   files with its compact file number, then read its absolute symbol
   number in the original object. This retrieves the winning row even
   if another occurrence has identical fields. [Address assignment](../verification/aeneas/LinkEagerAssignment.lean)
   uses the translated fast or general path for that row and the merged
   size for COMMON. Linker assignments use the plan. The [selector](../verification/aeneas/LinkEagerSelect.lean)
   replays binding with a fresh undefined definition and proves the
   decision independent of the incoming global. Missing weak names
   resolve to zero. Missing strong names stay unresolved.

   The [physical selector proof](../verification/aeneas/LinkEagerCorrect.lean)
   covers every live reference and shows when weak and strong uses can
   share an ID. The [whole-link theorem](../verification/aeneas/LinkEagerPhysical.lean)
   uses these decisions at every global slot. This removes the separate
   2⁶⁴ bound on the flattened list of candidate definitions. The file,
   symbol, name and shard limits of the native tables still apply.
   The same proof covers ordinary LLD names and the ordinary and stripped
   output audits.

   [Reusing the resolution](../verification/aeneas/LinkEagerValues.lean)
   lets the eager loop take the definition directly from the same array
   that supplies SIZE. Each successful binding call determines the
   address decision for that ID, including an unresolved result for an
   unused name. The [constructor](../verification/aeneas/LinkEagerInstall.lean)
   checks the two lengths before pairing names and globals, so an
   unused suffix cannot disappear. It installs the identical context
   without running the binding fold a second time. [`link_bound`](../verification/aeneas/LinkEagerBound.lean)
   connects this construction to the fresh image. The same argument
   applies to ordinary and stripped audits through `EagerImage.bound`.

   For a fresh link, [`link_placed`](../verification/aeneas/LinkEagerPlaced.lean)
   builds those placement slices from the same files and output plan.
   [The directory](../verification/aeneas/LinkEagerDirectory.lean)
   uses the compact file number after extraction and the full input
   section number within that file. It has one entry per section header.
   [A retained contribution](../verification/aeneas/LinkEagerPlacement.lean)
   decodes to its packed output index and its byte offset from that
   output's base. An absent contribution gets the DROPPED sentinel.
   [The translated discard checks](../verification/aeneas/LinkEagerDiscard.lean)
   therefore agree with membership in the plan for every real section.
   A defined symbol uses the winner's file. An undefined weak reference
   checks the referring file. Foreign and stripped audits can use
   different grouping and keep the more general placement interface.

   [Whole-link numbering](../verification/aeneas/LinkBatchShards.lean)
   shares this allocation across every initialized contribution in a
   fresh link. [The input proof](../verification/aeneas/LinkBatchInputs.lean)
   uses each retained section's physical file index to recover its
   object and the scan's labels in slot order. A label consists of
   a shard and either a key or an unkeyed pair. Repeated labels must
   resolve to the same destination. For two references to the same
   name, [this holds exactly when](../verification/aeneas/LinkBatchWeak.lean)
   the undefined-weak flags match or resolution selects a definition.
   A missing strong name has no destination. A missing weak name has
   the weak zero target. The [identity proof](../verification/aeneas/LinkKeyIdentity.lean)
   and the [file proof](../verification/aeneas/LinkBatchPartition.lean)
   then derive the ID bounds and agreement for both writers.

   [Routing](../verification/aeneas/LinkBatchRouting.lean) uses the
   first occurrence of a label in the contributing inputs as its
   common query. The supplied router must cover their nonlocal names
   and separate different byte strings. For names with no winner the
   undefined-weak flags must agree. These conditions only concern files
   contributing initialized sections, even when an archive has many
   dormant members. [The combined proof](../verification/aeneas/LinkBatchPhysical.lean)
   derives both the labels and their common interpretation for a fresh
   link, an audited or stripped image, and sharded COMDAT selection.

   [The selected-file result](../verification/aeneas/LinkBatchGathered.lean)
   constructs that router and table. It uses the sixteen archive range
   widths, name hashes, archive entries and retained keys. Each accepted
   key must be in the range for the name's shard. [Name identity](../verification/aeneas/LinkBatchSpelling.lean)
   requires distinct keyed spellings to have different keys and distinct
   unkeyed spellings in one shard to differ in confirmation hash or
   length. These conditions concern the selected objects. Under those
   assumptions, [the table size](../verification/aeneas/LinkBatchWidths.lean)
   is the number of distinct nonlocal spellings in those objects. That
   count must fit in 32 bits. Both writers read the same allocated IDs
   and emit the same contribution bytes. Ordinary names without GNU
   unique definitions also support the LLD selector. For
   [disabled key numbering](../verification/aeneas/LinkBatchDisabled.lean),
   all sixteen ranges are empty. Neither retained rows nor table probes
   can change any label in that case.

   [Reading an ID back](../verification/aeneas/LinkKeyInverse.lean)
   enumerates the original presence flags and first unkeyed occurrences.
   The [owner proof](../verification/aeneas/LinkBatchOwners.lean) recovers
   the corresponding label and destination for each published file slot.
   Different files read [the same destinations](../verification/aeneas/LinkBatchShared.lean)
   in global ID order. Their normalized representative slots can differ.
   [The field proof](../verification/aeneas/LinkBatchFields.lean) checks
   the eager address, the weak or section definition in both contexts
   and the defining symbol's size for every ID used by a file.

   [All selected files](../verification/aeneas/LinkBatchDirectory.lean)
   get a complete ID vector, including symbols without relocations and
   files that supply only zero-fill storage. The proof [indexes the
   enumeration](../verification/aeneas/LinkKeyDirectory.lean) to recover
   the ID returned by publication and lookup. Two selected file slots
   have the same ID exactly when their name bytes are equal, and every
   allocated ID comes from such a slot. [The writer proof](../verification/aeneas/LinkBatchFileIds.lean)
   identifies the whole vector with the array used by both writers.

   [The archive fixture](../verification/link_reference_partition.py)
   reaches the native GNU sharding thresholds with a dormant member.
   Two objects read the same globals in different orders, including
   weak references to strong definitions. A third supplies only a
   zero-fill object. The test reads its address and size from both
   files and runs the image to check the zero value. Lean audits one
   image against the full archive and the rest against the selected
   objects. The test covers GNU ld and both Bald driver modes, compares
   output at one and four workers within each mode, and checks rejection
   after changing address and size fields.

   [The replay](../verification/aeneas/LinkSlotInput.lean) passes
   the two slices returned by the local loop into the global loop.
   The arena supplies zeroed values and flags. The proof shows that
   the two loops write every flag, even for unused rows. The fresh
   writer reads the returned arrays directly. Both x86-64
   wide-address modes are covered. With marking enabled, addresses
   from `0x7f000000` up set bit 5. The [differential case](../verification/link_reference_slots.py)
   straddles that boundary and gives two input indices the same name.

   The replay uses the computed local values, a normalized file with
   a shared ID for repeated queries, an empty sweep mask and ordinary
   non-section global symbols. Prefetch is a no-op. Lazy assignment,
   mixed TLS, arena allocation and the postprocessing of merged
   sections are outside this result.

   The [placement check at zero](../verification/aeneas/LinkSlotInspect.lean)
   distinguishes the use-site file of an unresolved weak symbol from
   the defining file of a section winner. A missing placement leaves
   the discard bit clear. An explicit dropped placement sets it,
   including on an unbound weak import. The [ordinary slot proof](../verification/aeneas/LinkSlotStatic.lean)
   allows either result. Rust's two address fetch orders both need
   the merge and deferred bits clear. The discarded, unbound and
   wide-address bits can remain in the stored flag byte.

   The [zero-valued slot tests](../verification/link_reference_slots.py)
   reverse two COMDAT inputs. A weak symbol occurs only in one
   group. A second weak definition in that group always loses to an
   absolute zero with a nonzero size outside the group. The tests
   check which group survived, compare address and SIZE addends
   against a missing weak reference and reject changes to the fields.

   [The single-global shortcut](../verification/aeneas/LinkSlotSingle.lean)
   is checked separately against the eager steps. Its local prefix is
   the null symbol and optionally an absolute FILE symbol. For a live,
   resolved global, the translated guard reads the first ID in the
   file map. It declines zero values, TLS and section symbols. Other
   prefix lengths or a different number of globals also miss the shortcut.

   [The tiny tables](../crates/bald-layout-local-value/src/eager.rs)
   have two or three entries. The global occupies the last slot. The
   optional FILE value comes from the regular visitor, even if the
   corresponding output record is stripped. Both values get independent
   wide-address bits. The proof compares the returned arrays before
   the arena copies them. [Two input objects](../verification/link_reference_slots.py)
   relocate their own sole global and check the address and size in
   each shape. The checks strip the FILE record both at link time and
   after linking, and also audit images without section headers.
7. [The loop](../verification/aeneas/LinkBatchLoop.lean) threads each
   returned slice into the next call in that run. The
   [invariant](../verification/LinkReferenceReplay.lean) tracks every
   touched and untouched byte, including prefixes, gaps and suffixes.

The [eager-symbols fixture](../verification/link_reference_slots.py)
uses two different ELF indices for one name, a local section reference,
a weak miss and an absolute zero with a nonzero size. The two indices
request the same address and both widths of the symbol size. The audit
rejects changing the second address or either size, including damage
confined to the upper half of the 64-bit field. It runs the Lean,
Bald and GNU ld images and audits the loaded bytes before and after
stripping.

The [fresh run](../verification/aeneas/LinkBatchStep.lean) reads the
symbol value and flags and calls the translated x86-64 dispatcher for
each ordinary relocation. The repair run passes the selected target to
the translated replacement writer, including cases where the production
replacement resolver would decline the operation.

### Offsets inside packed output sections

Both serial inputs and parallel chunks use
[place](../crates/bald-layout-bin-serial/src/lib.rs) to align the current
section size and advance it. [The arithmetic proof](../verification/aeneas/LinkNativeAlign.lean)
covers every representable power-of-two alignment. It distinguishes
overflow during alignment from overflow when adding the size. The
reference rounds absolute addresses. Rust rounds offsets from the
section base. The two agree because every input alignment divides the
alignment of the output section.

[The replay](../verification/aeneas/LinkNativeLoads.lean) starts from
the header extent including any GNU property note, and the groups in
each permission run.
[Output placement](../verification/aeneas/LinkNativeOutput.lean) aligns
the previous end or a higher address requested by a script with Rust's
checked alignment. [The input loop](../verification/aeneas/LinkNativeGroup.lean)
then places the contributions from offset zero. Its returned extent
includes any final padding requested by the script.

[The load calculation](../verification/aeneas/LinkNativeRun.lean) stops
counting file bytes at the first NOBITS output. It keeps advancing the
virtual address through all zero-fill inputs. The translated
[congruence and segment functions](../verification/aeneas/LinkNativeCursor.lean)
place the file image at the same page offset as its virtual address
and compute the page-aligned fallback with `SeparateCode::Loadable`
and 4096-byte pages. For an explicit script placement, the replay can
keep the exact cursors when consecutive file-backed mappings share a
page with identical permissions and virtual-to-file translation. The
congruence proof covers the resulting unaligned file cursor too. All
section addresses and offsets equal the reference's.

[The cursor fixture](../verification/link_reference_cursors.py) puts
13 bytes of script padding before an aligned BSS. The writable load
takes 61 bytes in the file and 8,392 bytes in memory. A relocated
pointer reaches the next read-only load. Substituting the file
displacement or shortening the zero-filled range by one byte fails
the audit, including on GNU and Bald images.

[The table proof](../verification/aeneas/LinkNativeMap.lean)
recovers the reference section number and offset for every selected
input. [The placement entry](../verification/aeneas/LinkNativeSections.lean)
encodes the number through Rust's `From<OutputSectionId>` and
decodes it in the two readers. Exactly the last three 32-bit output
indices map to the MERGE, EH_FRAME and DROPPED sentinels. The output
table contains the packed bases and one zero base for inputs absent
from the plan. Its length is independent of the input section count,
so even a 32-bit input section number can use a small output index.
The 32-bit section count includes at least four rows outside this
table. That leaves room for the shared zero base below the three
reserved indices even when the output uses an extended directory.
Every selected contribution in the reference layout uses its packed
entry.

The [packed-symbols fixture](../verification/link_reference_slots.py)
puts three inputs in `.data` and two in `.bss`. Its middle contribution
contains pointers to a local, a global in the next input and a zero-fill
symbol. All three addresses are checked in Lean, GNU ld and Bald images.

The replay uses the reference's group membership, input order, section
sizes, script requests, padding and permission runs. Parallel placement
chunk formation, script evaluation, incremental reservations and
the hashbrown implementation remain outside the proof.
Each file length plus eight must fit in the host's `usize`. The earlier catalog
proofs require at most 2⁶⁴ entries. The physical-ID proof uses the
bounds of the native tables.

[The translated symbol reader](../verification/aeneas/LinkTargetRow.lean)
decodes the raw field. The declaration replay resolves `SHN_XINDEX`
with the linked table using the same row number. The fresh local and
global assignments, SIZE and eager discard checks handle this encoding.
The separate [replacement lookup](../verification/aeneas/LinkTargetLocal.lean)
still uses the [direct-index bound](../verification/aeneas/LinkTargetPhysical.lean)
of fewer than `0xff00` sections per parsed input.

[The extended-index slot test](../verification/link_reference_indexed_slots.py)
links local and global references to physical sections numbered
`0xff02`, `0xfff1`, `0xfff2`, `0xffff`, `0x10000` and `0x10001`.
It checks the assembler's parallel index table, skips an unused archive
member, and checks both the relocated addresses and the 32-bit and
64-bit SIZE fields. The audits with and without output symbols reject
damaged slots, including an address truncated to an undefined reference.

### Selecting archive members

[The archive replay](../verification/aeneas/LinkSelectionArchive.lean)
starts with the regular objects. It builds a table indexed by interned
name and publishes each selected member's definitions before resuming
the search. The [translated Rust operations](../crates/bald-resolve-lazy-table/src/lib.rs)
decide whether to store a stronger definition, decode the state byte and
test whether a [worklist reference](../crates/bald-resolve-extract-worklist/src/lib.rs)
still needs a provider. An ordinary demand accepts a weak, COMMON or
real definition. A COMMON upgrade needs a real definition.

[The table invariant](../verification/aeneas/LinkSelectionTable.lean)
states that the answer for every demand agrees with searching all
objects loaded so far. [The proof](../verification/aeneas/LinkSelectionState.lean)
covers all sixteen pairs of incoming and existing states. The resulting
object list is exactly the reference extraction trace, including order
and termination, in lazy, Fortran COMMON and GNU modes. COMDAT
elimination leaves an ordered list of declarations. From that list
the replay builds the binding state and the catalog used for lookup.

For each repeated COMDAT signature the
[replay](../verification/aeneas/LinkComdatSelect.lean) runs
[the Rust loop](../crates/bald-resolve-comdat/src/lib.rs) that marks
the losing group's sections. [Its proof](../verification/aeneas/LinkComdatMask.lean)
covers repeated indices, preserves earlier marks and stops before the
first invalid index. [The input proof](../verification/aeneas/LinkComdatRows.lean)
recovers the file and section count from the ELF headers, proves that
all members fit and uses a separate mask per file. Filtering with those
masks yields exactly the reference declarations. The serial replay
uses Lean's first-signature choice.

A [sharded replay](../verification/aeneas/LinkComdatOwners.lean)
instead compares occupied keys with Rust's `same_name`. Each shard sees
its groups in input order. The [union proof](../verification/aeneas/LinkComdatShards.lean)
allows losing groups to be reordered by file before their members are
marked. If every loaded signature reaches a shard and the shard number,
confirmation hash and length together distinguish those signatures,
[both writers](../verification/aeneas/LinkComdatWriters.lean) get the
same declarations as in the serial replay. Hash computation, hash table
internals, concurrent execution, legacy linkonce sections and link-order
dependencies remain outside these proofs.

[Each update](../verification/aeneas/LinkSelectionUpdate.lean)
passes the previous Rust `Global` to
[select or select_common](../crates/bald-resolve-binding/src/lib.rs).
The proof follows the rank, definition, collision flag and unresolved
type after every prefix, including when a COMMON displaces a weak
definition and later loses to a strong one. It tracks whether the
shard has been told to clear the cached section. The
[full replay](../verification/aeneas/LinkSelectionReplay.lean) agrees
with the reference choice for each name in a prepared, sound input.
It uses strict GNU binding, keeps earlier weak ties and supplies a
successful displacement callback. This covers a unique definition
winning over a weak one, even with intervening COMMON storage.

The [two Rust policies](../verification/aeneas/LinkBindingStrict.lean)
agree for any callbacks when the global has no unique history and the
incoming binding is ordinary. Replaying [LLD selection](../verification/aeneas/LinkSelectionStrict.lean)
preserves that invariant for each name with no surviving GNU unique
definition. [Both writers](../verification/aeneas/LinkBatchLld.lean)
therefore agree on images whose live symbolic uses have that property.
Unrelated names can still be unique. The stronger result for every
scanned symbol row requires the property for all names.

For a weak section followed by a non-extracted unique definition in
load order, the selector proof shows exactly where the results differ.
GNU selects the new section. LLD keeps the weak section and records
the losing file. The [binding tests](../verification/link_reference_bindings.py)
execute both outcomes and check that the GNU image audit rejects the
LLD result. Other LLD unique histories and displacement side effects
remain outside this replay.

[The cached selector](../verification/aeneas/LinkBindingCommon.lean)
also checks the actual slot update. A new tentative winner clears an
available section slot. A missing slot is harmless. Later tentative
definitions merge size and alignment without clearing another slot.
The proof checks which displacement is reported, including propagation
of callback failures, and protects a previously selected GNU unique
definition. The reference treats a unique definition as a strong one.

[The cache replay](../verification/aeneas/LinkCommonFold.lean)
follows the same interleaved updates with a successful callback and
an arbitrary initial cache. Only COMMON clears are modeled. Ordinary
section writes and the shard's positional history remain outside it.

For a tentative definition the reference records `STT_OBJECT` even
when the ELF type is `STT_COMMON`. Rust remembers the
[first installed type](../verification/aeneas/LinkSelectionKinds.lean)
in the low nibble of `undef_type`. The [typed replay](../verification/aeneas/LinkSelectionRaw.lean)
tracks that byte after every prefix, including a later strong override.
The [cache and target proof](../verification/aeneas/LinkCommonKinds.lean)
shows that normalizing the type leaves the cache clear, duplicate
diagnostic, destination and size unchanged. This does not require
identical type metadata in emitted symbol tables.

[The row reader](../verification/aeneas/LinkBatchKindRows.lean)
takes the binding and type from the same physical ELF byte. Both
translated accessors run before the declaration filter. In
[extraction order](../verification/aeneas/LinkBatchDeclarations.lean)
the scan skips dormant members, keeps command-line assignments,
preserves duplicates and applies the per-file COMDAT masks.
[Allocation](../verification/aeneas/LinkBatchNormalize.lean) gives
the same catalog while the selector still sees the original rows.
[Both writers](../verification/aeneas/LinkBatchKindWriters.lean)
then agree on every initialized section with either source of the
COMMON size, the allocation table or the cached Rust definition.
The reader uses the reference file headers, symbol count and
declaration predicate. The translated Rust supplies the row contents,
name bytes, binding and type.
[Target construction](../verification/aeneas/LinkCommonTarget.lean)
uses the selected symbol ID for an ordinary winner, zero for an absent
weak symbol and the size from the final Rust binding for a COMMON
allocation at its BSS address. [The field proof](../verification/aeneas/LinkCommonRefines.lean)
and [whole-section checks](../verification/aeneas/LinkCommonBatch.lean)
cover both writers for this route.

[COMMON coalescing](../verification/aeneas/LinkSelectionCommon.lean)
uses the same translated maximum and alignment calculation
on every surviving tentative declaration of each allocated name.
Starting at zero, it keeps the largest size and strictest alignment
independently. The decoded input bounds imply that the sizes fit in
64 bits and Rust's saturating alignment rounding preserves each admitted
alignment. The resulting allocation list agrees with the reference,
including the alignment needed for zero-fill storage. Lean selects which
names need storage after ordinary strong definitions take precedence.

The [native block packer](../crates/bald-layout-common-storage/src/lib.rs)
takes a list of retained allocations, their global IDs and a starting
offset in the output section. [The loop proof](../verification/aeneas/LinkStorageLoop.lean)
matches each appended offset to the reference zero-fill contribution
and checks the final cursor and maximum alignment. The caller supplies
the block order and a section base aligned for every request. Earlier
offsets are preserved. If alignment or size addition overflows,
[the failing iteration](../verification/aeneas/LinkStorageStep.lean)
returns an error before publishing its offset.

[The non-TLS loop](../verification/aeneas/LinkStorageValues.lean)
writes the block addresses to the resolution table. Its input slice can
hold values assigned earlier. Other slots keep those values.
[The combined proof](../verification/aeneas/LinkStorageBlock.lean)
runs the packer and this loop with the same offsets. Given distinct
in-range global IDs, the translated lookup used during eager symbol
assignment reads back each piece's reference address. This covers a
contiguous ordinary COMMON block. The choice of block order, table
allocation and interleaving with TLS are outside this proof.

Lean supplies the decoded declarations, name identity, probe order and
candidate tests, including the GNU function exclusion and the restriction
to later members for Fortran COMMON. This is a single-writer model.
Atomic interleavings, native hash shards, speculative extraction, shared
libraries and earlier command-line group expansion are outside it.

The [archive-symbols fixture](../verification/link_reference_selection.py)
forces two rescans. A pull replaces a weak definition while satisfying a
different name. A weak provider then settles another demand and prevents
a later strong definition from being pulled. The unused member also
defines a name referenced only weakly. The same test module exercises a
member that increases one COMMON size and tightens a different COMMON
alignment. A larger unselected member must affect neither symbol. Both
SIZE32 and SIZE64 fields are checked against the selected definitions.
The interleaved case keeps one tentative winner and places two strong
definitions on opposite sides of the first COMMON request for their
names. Stale sizes and a pointer to the wrong winner fail the audit.
Another member is pulled for an ordinary function, loses two COMDAT
groups and keeps a third. The function references all three groups
through relocated pointers and both size widths.

### Reading and resolving a replacement target

[Binding.link_agrees and audit_agrees](../verification/aeneas/LinkTargetRefines.lean)
take another route to the same loaded bytes. The generated
[Bindings::target](../crates/bald-elf-replace-resolve/src/lib.rs) computes
the actual target passed into the translated replacement writer and
the fresh dispatcher. [write_both](../verification/aeneas/LinkTargetWrite.lean)
proves agreement on the entire returned section, including the unchanged
bytes on either side of the field.

* [read_row](../verification/aeneas/LinkTargetRow.lean) runs the generated
  [Symbol::read and string](../crates/bald-elf-replace-elf/src/lib.rs)
  on the symbol and string tables of an accepted input. It recovers all
  six fields from the 24-byte row, including the name offset, and the
  exact bytes before the first NUL. File lengths must fit in `usize`.
* [missing_bytes](../verification/aeneas/LinkTargetPhysical.lean)
  starts from the live RELA record. When there is no winner, the only
  binding premise on the replacement state is that its name lookups
  return no entry. The [reserved-name proof](../verification/aeneas/LinkTargetReserved.lean)
  checks the decision tree in generated Rust on arbitrary byte strings.
  The writer gets an undefined weak target with address and size zero.
  The same module's `absolute_symbol` obtains a winning constant's value
  and size directly from its input row, with no table lookup.
* [zero_fallback and zero_fresh](../verification/aeneas/LinkTargetZero.lean)
  handle relocations using slot zero. The generated replacement resolver
  reports a dropped section when the address array has no base for
  section zero. No replacement store occurs. The fresh dispatcher
  with address and size zero writes the bytes observed through the loader.
* [local_bytes](../verification/aeneas/LinkTargetLocal.lean) starts from
  the local relocation's symbol slot. It needs the corresponding
  address-array entry only for an ordinary section. No name lookup is
  required, and the proof derives the range check from the load map.
* [global_bytes](../verification/aeneas/LinkTargetExports.lean) runs the
  generated readers on both the object and the linked image. The same
  byte string indexes the two symbol rows. With preemption disabled,
  the retained lookup must return that image symbol and pass the data
  bounds test, or the changed binding must carry the same address and
  size. The absolute fast path uses the input's own value and size, so
  those fields must agree with the winner when the use itself is
  absolute. The conclusion relates both writers to the bytes in memory.
* [eligible_row](../verification/aeneas/LinkTargetEligible.lean) runs the
  [Rust image predicate](../crates/bald-elf-replace-image/src/lib.rs)
  on a symbol read from the executable. It accepts exactly the rows at
  or beyond the global boundary. [globals_exact](../verification/aeneas/LinkTargetImage.lean)
  derives presence and absence from the input bindings for every live
  external name, even when a local has identical bytes.
* [indexed_bytes](../verification/aeneas/LinkTargetIndexed.lean) handles
  retained, non-absolute uses with no changed or imported binding.
  The table must return an eligible row with the requested spelling, or
  a miss if none exists. Both resolution and the bytes written follow
  from that contract and the data bounds check. The table construction
  and any adjustments for copied, folded or moved symbols remain outside
  this result.
* [scan_bytes](../verification/aeneas/LinkTargetScan.lean) implements
  the retained lookup by reading the executable. It scans all symbol
  slots, checks eligibility and compares the name bytes using the
  [translated operations](../verification/aeneas/LinkTargetSearch.lean).
  It rejects a second match. For a live non-absolute external use with
  no changes, imports or escaping data, both writers agree with memory,
  even when the weak name is absent. The iteration is in Lean. The proof
  needs no premise about the contents of a symbol map.
* [read_rela](../verification/aeneas/LinkTargetRela.lean) checks the
  Cargo translation of `Rela::read` at every offset, including truncated
  and overflowing reads. The [library model](../verification/aeneas/RelaInput/FunsExternal.lean)
  interprets the unaligned byte copy and `size_of` only for this packed
  type. Lean checks the fields, offsets, size, alignment and target against
  the layout extracted from rustc. The range check and split of `r_info`
  are translated Rust. [read_record](../verification/aeneas/LinkTargetRecord.lean)
  identifies the actual row in its relocation section and recovers the
  signed addend, symbol slot, type and write offset.
* [patch_bytes](../verification/aeneas/LinkTargetApplied.lean) starts at
  that offset in the relocation table. The translated patcher requires
  the original field position, so this single-site result excludes
  reversed legacy arrays. The whole-section replay above performs
  the conversion before dispatch. It reads the input symbol by
  index, scans the executable, calls the generated resolver, installs
  the result in that slot and uses the translated `Rela::resolve` to
  pass the field and target to `apply`. For a non-absolute external use
  in the static case above, the store agrees with the mapped bytes and
  preserves the rest of an arbitrary section buffer. Lean supplies the
  table iteration and constructs the target array for one field.
  An undefined reference can resolve to a retained COMMON allocation.
  For a relocation against an input symbol still marked `SHN_COMMON`,
  the generated resolver declines the repair before writing anything.
* [Source](../verification/aeneas/LinkTargetSource.lean) states the
  remaining correspondence for ordinary successful uses. A local or
  section symbol needs its section base in the address array. For a
  non-preemptible name, the changed or retained entry must hold the
  winner's address and size. The proofs cover priority, visibility flags,
  the data escape test, and fallback from changed to retained symbols.
  [Separate results](../verification/aeneas/LinkTargetImports.lean)
  cover preemptible and fallback imports, escaped data ranges and
  indirect functions. They stop at resolution.

The Lean composition supplies the section, arguments, lookup operations
and escape callback. It copies the returned fields between the separately
translated crates. It does not prove construction of the runtime maps,
intervening stub or GOT edits, or the surrounding object traversal.
Library models cover `memchr` and Option operations. Aeneas translates
the static array of byte slices used for data bounds. The
[data_bound proof](../verification/aeneas/LinkTargetBounds.lean) checks
all nine spellings against the generated array and proves how the test
controls the escape callback for arbitrary input bytes.
The kernel [dependency audit](../verification/aeneas/LinkTargetProofs.lean)
runs in the focused and full jobs.

### Comparing fresh links and repairs

The [shared writer proof](../verification/aeneas/LinkRepairRefines.lean)
covers the eight ordinary 32- and 64-bit relocation kinds. Bald's
replacement writer declines 8- and 16-bit fields. The whole-section
history check requires every live RELA field to be at least four bytes
wide. Literal bytes are exempt. The translated RELA reader, fresh
dispatch route and destination bounds checks also cover the four
narrow codes. The narrow store and repair proofs are for the Lean
writer.

[Fresh.same_buffer](../verification/aeneas/LinkFreshRefines.lean)
proves that the two paths return **the same entire slice** when started
with the same section bytes. The `link_agrees` and `audit_agrees`
theorems in that module also identify the bytes at the loaded address.

The Aeneas job translates [apply](../crates/bald-output-apply-x86-64/src/lib.rs)
and [basic::apply](../crates/bald-output-apply-x86-64/src/basic.rs)
as Lean functions. The proof uses the returned success flag, error
and complete mutated buffer.

* [Values.read](../verification/aeneas/LinkDispatchValues.lean)
  proves how the Rust function
  [symbol_value](../crates/bald-output-apply-merge/src/lib.rs)
  reads the address and flags in either order. A merge-first lookup can
  return the merge marker without indexing the value array. An ordinary
  lookup in the dispatcher uses the returned address. At the symbol
  number taken from the RELA record, the adapter requires the value
  slot to hold the selected address and the flag byte to have MERGE
  and DEFERRED clear. [Values.sample](../verification/aeneas/LinkDispatchValueInput.lean)
  constructs matching tables for any ELF index on a 64-bit host.
  The batch proof constructs both arrays from the selection table.
  The [eager loop proof](../verification/aeneas/LinkSlotLoop.lean)
  covers the ordinary global suffix. Merge fragment caching and deferred
  symbol diagnostics remain outside this comparison.
* [Dispatch.writer](../verification/aeneas/LinkDispatchWrite.lean)
  covers the eight shared relocation codes. An out-of-bounds field returns
  a bounds error, even when its value is out of range. A value that
  fails its range check returns a range error. In both cases the entire
  input slice is preserved.
* [Dispatch.Static](../verification/aeneas/LinkDispatchRefines.lean)
  spells out the assumptions on the input. This is an ordinary link
  with PIE, shared and LLD modes off, no dynamic layout, no unapplied
  places and no branch redirection. The file's entry in the globals
  table exists. The [routing proof](../verification/aeneas/LinkDispatchAux.lean)
  shows that PLT32 leaves the target alone even at address zero.
* [LinkFreshStore](../verification/aeneas/LinkFreshStore.lean) and
  [LinkFreshInstall](../verification/aeneas/LinkFreshInstall.lean)
  establish the width, bounds and range checks, PC-relative arithmetic
  and 32- and 64-bit writes. [LinkFreshOperation](../verification/aeneas/LinkFreshOperation.lean)
  groups those results by relocation code.
* For SIZE, [Sizes.selected](../verification/aeneas/LinkDispatchLookup.lean)
  follows the translated `size_in_place` and `symbol_size` functions. A local
  lookup reads `st_size` from the referring file. A global lookup indexes
  the file's global IDs, the resolution table and, for a section definition,
  the defining object's symbol table. The [winner cases](../verification/aeneas/LinkDispatchSize.lean)
  also cover COMMON, absolute, linker-defined and unresolved weak symbols.
  This requires an existing section header, an empty deletion map and, for
  global references, no defsym aliases and a clear `GF_STATIC_SIZE` bit.
  Missing weak symbols need no discarded dynamic size. The [map interface](../verification/aeneas/ApplyX86/FunsExternal.lean)
  models emptiness by cardinality. The replay discharges the missing-key
  premise with an empty map.
* [Dispatch.atSite](../verification/aeneas/LinkDispatchInput.lean) takes
  the tables and the decoded row. It reads both address and size from the
  tables as needed. `atSite_writes` proves the result for every set of
  tables representing the selected target at that site. The batch run
  supplies one configuration per input object. The single-site lemmas
  also allow arbitrary per-site environments. A [concrete input](../verification/aeneas/LinkDispatchExample.lean)
  demonstrates the global lookup for every symbol number and size.

[LinkFastScalar](../verification/aeneas/LinkFastScalar.lean) checks
the PC32 and PLT32 shortcut in the outer relocation loop. At a site
eligible for scalar writes it uses the translated
[kind test and store](../crates/bald-output-apply-x86-64-section/src/scalar.rs).
PC32 qualifies unconditionally. PLT32 requires a nonzero target and
no branch routes. `scalarChecked` establishes that a short field
takes precedence over a displacement error. Both failures preserve
the buffer. `scalar_agrees` shows that choosing between these helpers
and the full dispatcher gives the same result as the dispatcher on
every supported static site. The section-level eligibility test is in
[ApplySection](../verification/aeneas/ApplySection.lean), which covers the
whole loop against the reference linker's writer.

Formatting, inspection mode and dynamic size bookkeeping are outside the proof.
Handlers for unsupported routes fail in the model if reached. The
[dependency check](../verification/aeneas/LinkDispatchProofs.lean)
covers both generated functions and the proofs of agreement.

## Scope

The input profile covers regular ELF64 little-endian relocatables,
[extended section indices](#extended-section-indices),
ordinary `.text`, `.rodata`, `.data` PROGBITS contributions,
`.bss` NOBITS and dotted subsections, [C identifier names](#named-section-ranges),
[function pointer arrays](#constructor-and-destructor-arrays)
and [split startup routines](#split-startup-routines) on
x86-64, [application-defined names and large data](#script-placement),
local and section-symbol references,
default, internal, hidden and protected global and weak symbols, GNU unique
object definitions, absolute definitions,
global `STT_OBJECT` and `STT_COMMON` tentative definitions,
[ordinary and COMDAT groups](#elf-section-groups), [GNU linkonce](#gnu-linkonce-sections), GNU section retention,
[excluded sections](#excluded-sections), [link-order metadata](#link-order-metadata),
[allocated notes](#allocated-elf-notes), [GNU x86 properties](#gnu-x86-properties),
optional section GC, the frame records
described above, [static C library programs](#static-c-library-programs) and x86-64 RELA types 8, 16, 32, 32S, 64, PC8, PC16,
PC32, PC64, PLT32, SIZE32 and SIZE64. The [narrow field tests](../verification/link_reference_narrow.py)
exercise a short branch into an archive member, signed displacements,
weak and null symbol operands, overflow, repair and stripped audits.
The [range rules](link-layout.md) use the intersection of the GNU ld
and LLD ranges. The linker accepts NONE in ordinary
initialized sections. An undefined strong name used only by a live NONE still
fails resolution, as in GNU ld and the tested LLD 23.1.5 and 23.1.6.
Bald's [LLD compatibility test](../crates/bald/tests/elf/symbols_versions.rs)
allows such a name to remain undefined. Bald in GNU mode rejects it.

The linker requires a defined entry, resolved explicit roots and
[live strong references](#undefined-symbols-and-live-references),
power-of-two alignments up to 2^46, an end address below
2^47 and an ELF program table fitting in 65536 bytes. A zero section
alignment is equivalent to one. COMMON requires a positive alignment.
For mergeable read-only constants, the reference accepts whole
fixed-width units with or without static relocations.
String data must be non-executable, outside TLS and free of relocation
tables. It must contain whole characters of positive width. Each
nonempty sequence must end in an all-zero character.
The producer and audits allow [shared storage](#mergeable-strings-and-constants)
for whole contributions and for [individually referenced entries](#independent-merge-entries).
Every nonempty lazy archive needs a [GNU index](../verification/LinkAr.lean)
or a [BSD ranlib map](#bsd-archives).
A whole archive may omit the index. Each present index must agree with
its own members, even in an unused archive. The [whole-archive proofs](../verification/LinkReferenceWholeProofs.lean)
locate each mandatory member between its neighbors, follow physical
headers through the end of the file, and identify the precise regular
object slot and declarations assigned to that input. By default
a COMMON declaration supplies a name and does not request an archive
upgrade. Script options inside a command-line group remain unsupported.

The proofs use the little-endian integer reader, ABI relocation
codes and decoding of GNU archive filenames. For large section tables
[the compiled field reader](../verification/RelrNumber.lean) reads fields of
four and eight bytes in machine words, and accumulates the bytes of others
directly without allocating a list for each field. Its equality to
the list decoder holds for every offset and field width. They check
the decoded ELF64 directory and symbol slots against the input bytes.
Conformance with the entire ELF ABI, the Linux kernel's execution of
the linked program and correctness of every native link remain outside
the proof. Program execution, comparisons with Bald and GNU ld, and
damage controls test those boundaries. Dynamic linking, extended script semantics,
unwind indexing, TLS and architecture-specific relaxations have
separate contracts. The [history checker](link-certificate.md) still covers behaviors such
as retained entries and publication that a fresh link cannot exercise.

The CI proof runner compiles the results with warnings as errors.
[LinkReferenceProofs](../verification/LinkReferenceProofs.lean) traverses
the dependencies and rejects axioms outside Lean's standard three.
`scripts/check-relr-proof.sh --images` also runs the differential cases.
