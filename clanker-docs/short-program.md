# What a correct program is, in short

[Short.Correct](../verification/ShortProgram.lean) says in a few hundred lines what a linked program has to be once it is
loaded. It is meant to be read. Another stream describes the file in detail, with its headers and tables
([equivalence with Bald](link-reference.md#equivalence-with-bald)), and Lean is to prove that the detailed description
implies this one ([stream 119](lean-linker-roadmap.md#stream-119-a-short-description-of-a-correct-program)).

This page is about static x86-64 programs, at a fixed address or as static PIEs, with or without a C library.
[Another](short-dynamic.md) adds dynamic programs and shared libraries. **It is
tested. [Proofs](#what-is-proved) cover how it reads objects, how it selects files, and that the detailed description implies it for the
output file.**

## In plain words

Given the words of a linker's command and what each path holds, a file is a correct program if the rules for the command select some
files, the kernel accepts the program, no name has two ordinary definitions, and the input sections have some placement for which this holds in memory:

1. **Contents.** Each section in the program has the bytes of its object file, or zeros for `.bss` and COMMON storage, except in relocated
   fields. It is in one piece and aligned. Only the strings and constants of mergeable sections and the unwind
   records can be placed one by one.
2. **References.** Each relocated field leads to the definition that its name has. A strong definition comes before a COMMON one, and that
   before a weak one. Among equals the first file wins, without the COMDAT copies that are left out. A linker can replace an
   instruction only with one from a short table, such as `lea` for a load from the GOT, and the field in it has to be right too.
3. **Nothing that counts is missing.** Everything is there that something in the program refers to, and so are constructors, startup code, notes, and sections with
   `SHF_GNU_RETAIN`. Of a COMDAT group only the first copy counts. Other sections can be missing, also without `--gc-sections`, since the program can't notice that.
4. **Access.** The program can write its writable data and run its code. It can write nothing else, except for data that is all zeros, and constants that a linker puts
   together with written sections of a similar name. RELRO covers no data that stays writable. The stack holds no code, unless an input asks for that or doesn't say.
5. **Identity.** Different data has different addresses. Only equal strings, constants and unwind records can share theirs.
6. **Startup.** Execution starts at the entry symbol. Constructors are in one row without gaps, by priority and then in the order of the command. The
   pieces of `.init` form one function, and so do those of `.fini`. Between them there can only be instructions without an effect. The words of an old
   `.ctors` section are turned around, since such a list runs from its end.
7. **Threads.** The template for thread-local storage holds each thread-local section, initialized ones in its stored part.
8. **Indirect functions.** The startup code fills one word for each with what the resolver returns, and calls go through that word.
   A call or jump through a word of the GOT runs the function the same way if the word has the address of the function's PLT entry.
9. **Unwinding.** From the records that the program registers, and from the search table if there is one, an unwinder that stops in
   a function finds the function's own record, with its handler and rules.
10. **Any address.** All of this holds for a static PIE wherever the kernel puts it. Its startup code adds the address to the words
    that the tables of the dynamic section name (`Image.moved`), and to nothing else.
11. **Names of the linker**, such as `_end`, `__bss_start` or `__start_x`, serve their purpose. Any value that does is right.

The files of a command are selected like this:

- After the name of the linker, the words are read from left to right. An object always takes part. `-lx` is `libx.a` in the first directory of a `-L` before it that has
  it. A small linker script names other files. An option that the description doesn't list has no meaning, so no file is correct for it.
- An archive is searched where it stands: its members are looked at in order, again and again, until none is loaded any more. The archives
  of a group are searched in turn until none of them gives anything.
- A member is loaded if it defines a name that a loaded file, the entry point or `-u` needs and that nothing defines yet. A weak reference needs nothing.
  A member is also loaded for the ordinary definition of a variable that only has COMMON storage so far.
- `--defsym g=f` defines `g` before all files. If no file before it mentions `f`, then `f` counts as needed from there on. Inside a group the option has no meaning here. With `--wrap f`, files that only refer to `f` mean `__wrap_f`, and `__real_f` means `f`.
  If `f` is an indirect function, `--defsym g=f` makes `g` one too, and both names have the same address.

That is GNU ld's way. LLD's is this:

- The members of an archive are remembered where it stands, and of several with one name only the first counts. A file that needs a name loads
  the member at once, also from an archive before it, and then the members that this one needs, one after the other. Groups make no difference.
- The names of `-u` count from the start. Those of the entry point and of `--defsym` load members after all files.
- A shared library takes part where it first stands, also behind `--as-needed`. Its definitions keep later members out, and its strong references load
  members, even if the library is left out in the end. But if an object only has a weak reference to such a name, no later member is loaded for it.
- `--wrap f` changes nothing about this choice, so a reference to `f` can load a member that defines `f`. After all files, if any of them has the name `f`,
  also in an archive, LLD looks for `__wrap_f`, then for `f` if a loaded object refers to `__real_f`, but for neither if `f` is weak.
  LLD also loads members for `f` and `__real_f` that nothing refers to in the end. Bald [leaves it out](compatibility.md#debug-information), and so does the description.
  Then all references to `f` in objects mean `__wrap_f`, and those to `__real_f` mean `f`, also in the file that defines the old name. The new references to `__wrap_f` are weak if `f` was.

A command starts with the name of its linker, which says whose rules hold: GNU ld's for `ld.bfd`, and LLD's for `ld.lld` and `bald`, as in Bald. `--flavor ld.bfd` and `--flavor ld.lld`
change that. A plain `ld` can be GNU ld or Bald, so without `--flavor` no file is correct for it.

### Names of the linker

A program can use some names that no input defines. The linker chooses their values, and linkers differ. These are right:

| Names | Any address that is |
| --- | --- |
| `__ehdr_start`, `__executable_start` | where the ELF header and the program headers are in memory |
| `etext`, `_etext`, `__etext` | at or behind the end of all code |
| `edata`, `_edata`, `__bss_start` | behind all initialized writable data, except large data (`.ldata`), and before `.bss` and COMMON storage. Thread-local data doesn't count |
| `end`, `_end` | at or behind the end of all data |
| `__preinit_array_start`, `__init_array_start`, `__fini_array_start` and their `_end` | the start and the end of the row of these constructors or destructors |
| `__start_x`, `__stop_x` | the start and the end of a row of all sections named `x`, in any order, if some input has one |
| `__rela_iplt_start`, `__rela_iplt_end` | the start and the end of the list of resolvers |
| `_GLOBAL_OFFSET_TABLE_` | anything, as long as all code that counts from it uses the same |
| `_TLS_MODULE_BASE_` | the place from which the code that uses it counts the offsets of thread-local variables: the start or the end of the block |
| `_DYNAMIC` | the start of the dynamic section, or zero without one |

Any other undefined name has to be weak, and its address is zero.

## How to read it

- [ShortObject](../verification/ShortObject.lean) reads object files from their bytes and says which definition a name has.
- [ShortSelect](../verification/ShortSelect.lean) reads archives and the words of the command, and selects the files.
- [ShortProgram](../verification/ShortProgram.lean) has the model of the kernel (`Loads`, `mapped`, `access`), the startup code of
  the C library (`Choices`, `Memory.choose`), a program at a fixed address or at any (`Image.fixed`, `Image.moved`), what a relocation means (`formula`, `Means`, `changes`), and the claim (`Program`, `Correct`).
- [LinkTlsForms](../verification/LinkTlsForms.lean) lists the replacements for thread-local accesses.

`lean --run ClaimSize.lean ShortProgram Short.Correct` counts all that it reaches, without proofs: 1,084 lines of code and 328 of comments. The same count
for `LinkReference.Equivalence.Equivalent` gives about 25,600 lines of code.

## Checking one program

`scripts/check-linked-program.py` answers for one program and the command that made it. Its inputs have to be there still:

```
scripts/check-linked-program.py --driver gcc -static main.o -o prog    # as for the compiler driver
scripts/check-linked-program.py ld.bfd -static crt1.o main.o ... -o prog   # the command of the linker itself
```

| Answer | Exit status | What it means |
| --- | --- | --- |
| `correct` | 0 | The program is correct in the sense of this document. That is proved (`verdict_sound`), so nobody has to trust the checker's search or the Lean linker. |
| `wrong` | 1 | The program breaks conditions of the detailed description, which the line names. That description is stricter in places, so look at the program first. |
| `no answer` | 2 | The checker doesn't know the command or the kind of program, or finds no places for the sections. **This says nothing about the program.** |

A damaged program usually gets `no answer`, too: the search follows the references and stops at the first one that differs. The line says where, as in
`no places found: main.o:(.text): GOT or PLT reference to `main' differs`. So look there next.

It knows static x86-64 programs, at a fixed address or as static PIEs, linked by GNU ld's rules. What remains to be trusted is Lean itself, its compiler, and that this description
says what a correct program is.

## What was tested

[short_program.py](../verification/short_program.py) uses GNU ld, LLD, Bald in GNU mode and the Lean linker. Most parts check LLD's files
for the objects that its `--trace` names, and those of the others for the words that `gcc` passes to the linker. Part `lld` checks the files of LLD and of Bald in LLD mode for these words, by LLD's rules.

- All four make files that the description accepts: a C program with glibc, with and without `--gc-sections`, a C++
  program with exceptions and thread-local strings, with and without a search table, and a small one without libraries. Also a
  C program with `--defsym`, `--wrap`, `.ctors`, thread-local variables of the large code model, `@size`, a negative absolute symbol and CREL relocations, as
  far as each linker supports them.
- Programs that find thread-local variables by calls, by TLS descriptors and by the calls of the large code model, also as static PIEs.
- The same for static PIEs, with and without packed relocations (`-z pack-relative-relocs`), and with up to 6 faults in the tables
  that the startup code reads. The checker tries two load addresses, while the description speaks about all of them.
- `part_proved`: the checker with a proof accepts static programs of all four linkers, also as PIEs, and none of 32 kinds of damaged copies.
- 150 random commands with archives, thin archives, groups, weak and COMMON definitions and COMDAT groups select the same files in the same
  order as GNU ld, and by LLD's rules the same as LLD 18 and 23. Only for `--defsym` LLD 18 has another order. By both rules the Lean linker selects them too.
- `part_wrap`: 200 random commands with `--wrap` select the same files as LLD 23, in the Lean linker too. The description accepts the files that both write if no name is missing, and refuses them without the option.
- 16 faults in the C program and 8 in the unwind information of the C++ program are each refused at the true placement, so some clause
  fails. The test prints which one.
- In the small program, a change to any byte of a section breaks a clause at the true placement, and a change to
  another byte breaks none. A few changed files are right with another placement. An example is a changed distance to
  zero-filled storage that then lies at another free place. These programs run like the original.
- A process has exactly the bytes and the access of the kernel model after `execve`, also at the random address of a static PIE. When `main` starts, each resolver
  has filled its word, the words that move have moved, constants are unchanged, and the pages of RELRO are read-only.

By hand, a program with musl and one from Clang also passed. LLD 18's musl program did not: `musl-gcc -static` passes a dynamic loader too, LLD asks the kernel
for it, and the program crashes. GNU ld and Bald ignore that loader in a static link. The replacements for APX instructions are not tested.

[ShortCheck](../verification/ShortCheck.lean) tests the clauses. It uses tables where the description quantifies over all symbols, and no theorem says
yet that both agree. Its search for a placement follows the references from the entry point. If the search fails, the
file can still be right.

## What is proved

- **Objects** ([object_same](../verification/ShortRelocProofs.lean)): if the Lean linker accepts an object file for x86-64, then
  `readObject` finds the same symbols and COMDAT groups in its bytes. The [sections](../verification/ShortObjectProofs.lean) are the same too (`section_same`).
  So are the [relocations](../verification/ShortRelocProofs.lean), also compact ones (`relocations_same`), and the
  [unwind records](../verification/ShortAlikeProofs.lean) up to the first length of zero (`alike`).
- **Definitions** ([owner_same](../verification/ShortWinProofs.lean)): in a link without libraries, both choose the same definition for each name, or none.
  Each reference then leads to [the same place](../verification/ShortReferProofs.lean) (`meets`), and [the finished link](../verification/ShortSettleProofs.lean)
  keeps this choice (`joined`), for a static link in GNU ld's order without `--defsym`, a script or a version script.
- **Files of a command** ([reference_selects](../verification/ShortSelectProofs.lean)): if the Lean linker's search in GNU ld's order succeeds, `select` loads the same
  files in the same order, for all archives, groups, weak and COMMON definitions and COMDAT groups. How the words of a command become these archives and groups is only tested.

All of them leave out symbol versions in objects, as in `name@VERSION`, placement scripts, and symbol tables whose first row isn't empty. They also leave out definitions in
sections with SHF_EXCLUDE, which linkers drop. The Lean linker acts as if such a name had no definition there, and the short rules don't.

These theorems say that the Lean linker and the description agree. A mistake that both make would stay unnoticed, so the tests against GNU ld still matter.

### LLD archive selection

[Short.Ahead.command_files](../verification/ShortLazyCommand.lean) proves that when the Lean linker's lazy
`SystemLink.resolve` succeeds, `Command.inputs` returns exactly its array of file bytes, in order, including repetitions.
[reference_selects](../verification/ShortLazyProofs.lean) also preserves any label attached to the input pairs,
so even two members with identical bytes can be distinguished. The result concerns selection, before layout or the file check.

The following premises remain.

- The short parser succeeds in LLD mode for a program without `--wrap` or `--defsym`. The reference uses lazy search,
  assigns no names, and has the same entry and early names (`-u`). Its roots are the entry followed by those early names.
- There are no shared inputs in the flattened search. Before selection, the flattened candidates correspond in order
  (`Pools`), with equal bytes, the same always-load flags and [SameObject](../verification/ShortSelectProofs.lean).
  This includes the x86-64 symbol, section, relocation and COMDAT correspondence and exclusions above.
  The command parsers' agreement on these inputs is still a premise.
- Each short object passes `Plain`. Its bytes do not identify a shared object, and for each name with a strong undefined
  reference its first nonlocal undefined row is strong. The short rule reads that first row. A weak row before a strong
  one for the same name in one object can hide the demand.

[The input proof](../verification/ShortLazyInputs.lean) derives the index names and the ordered list of strong demands from the rows.
The search proof relates the first retained offer and each taken bit to the short list of members. Each nested fetch consumes
the budget of a previously untaken member. [Repeating early names](../verification/ShortLazyEarly.lean) after the entry cannot
load anything else. Only a shared library could be filtered out by the [two-pass driver](link-claim.md), so there is no retry here.

[The examples](../verification/ShortLazyExamples.lean) instantiate the theorem on a cycle, skip an unused member and check
a duplicate introduced by a backward reference. `short_program.py --part select` compares strict static links with LLD and
the Lean linker, including first offers, recursive loading, weak references, groups, early and late roots, duplicate and
undefined names. Selection alone need not reject a bad program. The reference rejects duplicates as in `Lazy.run_single`.
The claim still excludes `System.overtaken` in both modes. This result says nothing about Bald's implementation.

### The output file

[Short.links](../verification/ShortLinkProofs.lean) proves for programs without a loader, at a fixed address or as static PIEs: if a file meets the
[detailed description](link-claim.md#what-a-file-has-to-mean) of a link, then it meets this one. The proof starts with the choice of the files from archives, so it joins the
theorems above with those about the output file. For a static PIE it gives one layout that is right at every address where the kernel can put the program.

[asked_correct](../verification/ShortAgreeProofs.lean) says this about the program that a command asks for, as the claim about Bald has it (`System.program`): if a file means that
program, then it is `Correct` for the words of the command. It assumes two things, and a program can test both:

- `agrees`: the Lean linker reads the command as the short rules do. It gets the same objects and archive members in the same order, the same entry symbol, names to look for and `--eh-frame-hdr`,
  and knows which files the command names itself. The command is for GNU ld's rules, without a placement script, definitions such as `--defsym`, version scripts, `--unresolved-symbols`
  and `-z muldefs`, and no object asks for an executable stack.
- `Passed`: the checker found places at which the file meets the detailed description, and the conditions below hold.

[ShortAgreeMain](../verification/ShortAgreeMain.lean) tests `agrees` for a command. All 85 commands of the survey for static programs at a fixed address are read alike, and so are 76 for static PIEs and all 99 random
commands that the Lean linker doesn't refuse. A proof for all commands at once would have to compare two parsers for options and one for linker scripts. Instead
the claim can ask for `agrees`, as it asks that a command is one that it covers. That the parsers find the same files in archives and the same objects is also proved for all inputs
([members_same](../verification/ShortArchiveProofs.lean), [archive_same and read_same](../verification/ShortInputProofs.lean)).

**For a single file there is a shorter way.** [ShortVerdict](../verification/ShortVerdict.lean) is a checker that reads the words of the command by the short rules,
lets the Lean linker plan the link from the objects that they name, and tests all premises. [verdict_sound](../verification/ShortVerdictProofs.lean) proves: if it finds nothing
wrong, then the file is `Correct` for these words. The theorem has no other premise. It takes under two seconds for a static C program, and it accepts 158 of the 166 static
programs at a fixed address that GNU ld and Bald made in the survey below. For the other 8 it finds no places: 4 static Rust programs, and 4 of Bald with Clang's large code model. It uses GNU ld's order for archives, so it doesn't know the answer for some C++ programs of LLD.
For the same commands as static PIEs, it accepts 144 of 148 files of GNU ld and Bald. The other 4 are again of Bald with Clang's large code model.

Everything else that the proof needs is a condition about one file. Nobody has to believe these, since the [checker](link-claim.md#checking-a-file) of the
detailed description tests them on each file (`Case.unusual`, in [ShortConditions](../verification/ShortConditions.lean)). A file that breaks one can still be right. The theorem just says nothing about it.
The first five apply to every output, the others to programs without a loader. The names are those that the checker prints.

| Condition | What it says | Why usual files meet it |
| --- | --- | --- |
| `tidy` | Unwind records in the inputs are ordinary data with only addresses and distances, one behind the other. | Assemblers write them so. |
| `list` | The startup code finds a whole list of records, and nothing changes them. | Linkers put them into one read-only section with an end mark. |
| `table` | The table for the search leads to whole records, and nothing changes it. | Linkers write it from the same records. |
| `once` | No record of the inputs is in the file twice. | Linkers copy each one once. |
| `joined` | If a linker can join a constant with written sections, the name of one of these starts alike. | Linkers join sections by the start of their names, and so does the short rule. |
| `startup` | A program at a fixed address has a list of resolvers for its startup code, which can be empty, with nothing else in it. | Linkers put only resolvers there. |
| `moves` | A static PIE has a dynamic section, only relative relocations and resolvers, in words that it can write, and no alignment above 2<sup>21</sup>. Code that counts from the GOT asks for its address. | Nothing else can be resolved without a loader, and the kernel picks addresses in such steps. |
| `addresses` | The file has no address above 2<sup>46</sup>, and at a fixed address none below 2<sup>16</sup>. A static PIE has no list for startup code, so `__rela_iplt_start` and `__rela_iplt_end` have no address there. | Linkers start at 2<sup>22</sup> or 2<sup>21</sup>, and the kernel refuses very low ones. |
| `libraries` | No shared library is in the link. | A program without a loader can't use one. |
| `entry` | The program starts at a symbol in a section of the inputs. | It is `_start` of the C library. |
| `references` | The kind of a relocation fits its symbol, a name that nothing defines is weak, and what a reference leads to is in the file. In a static PIE, only loads ask for `__rela_iplt_start` and its end. | Compilers choose them so, and linkers report names without a definition. No section or offset comes near 2<sup>62</sup>. |
| `records` | The same for the unwind records in the file. | They refer to code and tables of the same file. |
| `replaced code` | Calls and descriptors for thread-local variables are replaced, and offsets in a section all count from one place. | GNU ld, LLD, Bald and the Lean linker always do that in a static program. |
| `resolvers` | If there are resolvers, some code refers to their list. | The startup code of the C library does. Otherwise nothing would call them. |
| `indirect functions` | An indirect function has one address for the whole program. | Linkers make one PLT entry for each. |
| `names` | No input defines a name that GNU ld's script assigns, such as `_end`, or uses one that only linkers know, such as `__GNU_EH_FRAME_HDR`. COMMON storage is for variables, with an alignment. | These names belong to the linker, and compilers use COMMON only for variables. |
| `constants` | Sections with strings and constants to merge are plain data without relocations. | Compilers mark only such data as mergeable. |
| `types` | Each section for memory has a type, and an old list of constructors (`.ctors`) consists of words. | A section without a type is unused, and each entry is an address. |
| `complete` | No section is missing that has to be there. | Linkers leave out only what `--gc-sections` allows, and empty sections. |
| `tables` | Constructors and similar tables follow the order of the inputs, with the same priorities. | Both descriptions sort them by the same rule. |
| `ends of tables` | A program that asks for the start of a section also asks for its end. | A loop over it needs both. |
| `untouched` | No resolver writes into the headers or between two pieces of `.init`. | A resolver's result goes into a pointer only. |
| `marked` | Only an empty section with unwind records has a symbol. | The C library's startup files mark the start of the list so. |

The checker tried these conditions on 420 commands of GCC, Clang, Rust, Go and musl. For each it looked at the files of GNU ld, LLD and Bald, 1,301 in all.
None breaks a condition. For programs with a loader, only the conditions about unwind records and joined constants apply yet. For 22 files the checker finds no places for the sections, so they don't count as accepted. The checker is too strict there:

| Linker | Files | Not found | Why |
| --- | --- | --- | --- |
| GNU ld | 431 | 9 | 4 static Rust programs ("unknown resolver"), 4 dynamic programs with musl (the type or size of `_fini`), 1 with `-static-libstdc++` (`__cxa_pure_virtual`) |
| LLD | 435 | 4 | 2 with `-Bsymbolic`, 2 static programs with musl (the name of the loader) |
| Bald | 435 | 9 | 4 static Rust programs and 1 with `-static-libstdc++`, as for GNU ld, and 4 of Clang's large code model (an unwind record with 8-byte addresses) |

Five more commands, four of Go and one with OpenMP, are not checked, since the Lean linker doesn't find a file or a definition that they need.

The proof is in these parts: [the memory](../verification/ShortImageProofs.lean) that both see, [relocated fields](../verification/ShortMeaningProofs.lean),
[thread-local accesses](../verification/ShortThreadProofs.lean), [sections in one piece](../verification/ShortProgramProofs.lean),
[the program as a whole](../verification/ShortWholeProofs.lean), [names](../verification/ShortNameProofs.lean), [constructors and `.init`](../verification/ShortRowProofs.lean),
[strings and constants](../verification/ShortEntryProofs.lean), [unwind records](../verification/ShortFrameProofs.lean) and [how an unwinder finds them](../verification/ShortUnwindProofs.lean).
[The layout](../verification/ShortLayoutProofs.lean) puts them together, and [the whole file](../verification/ShortFileProofs.lean) needs only the inputs,
which [the last part](../verification/ShortLinkProofs.lean) supplies.

A program that moves is described at the addresses of its file first, where only the words that the startup code changes know how far it moved. Then
[everything is moved as a whole](../verification/ShortLiftProofs.lean). The replacements for instructions are the same at each address, since the bytes of the file decide them
([changes_once](../verification/ShortSectionProofs.lean)).

Still open are programs with a loader. The proof also found
[faults in this description and gaps in the detailed one](lean-linker-roadmap.md#stream-119-a-short-description-of-a-correct-program).

## What it leaves open

These are free on purpose. Two correct programs can differ in them:

- addresses, and the order of sections apart from constructors and `.init`
- which of several equal strings or constants a reference leads to
- sections that nothing refers to, unused strings, and padding between sections and at the end of unwind records
- the instruction, where the table has several for one purpose
- the offset of a weak thread-local variable that nothing defines. glibc refers to some, tests another name first, and the linkers store different values
- what a call to a weak function does that nothing defines. The code tests its address first
- whether `__rela_iplt_start` and `__rela_iplt_end` have one address or none in a program without such a list
- whether offsets in a block of thread-local variables count from its start or from the thread pointer, where code uses them. In data they
  count from the start, as `__tls_get_addr` needs them

It says nothing about these, so nothing is guaranteed for them:

- debug information, symbol tables, section headers and other parts of the file that aren't loaded
- `.note.gnu.property`, which linkers merge, and the build ID
- whether a link fails, and the text of errors
- what is cut from the end of an unwind record, beyond that it is zeros

Files that need these don't meet the description yet, even if they are right: linker scripts with more than `GROUP` and `INPUT`, `--icf`,
and by LLD's rules `--defsym` for a name of `--wrap`. The proof about a whole command covers GNU ld's rules only. [Another part](short-dynamic.md) covers dynamic programs and shared libraries.

GNU ld searches a group again only if a new undefined name appeared. So it can miss a member with the ordinary definition of a variable that has only COMMON storage
so far. Its manual, Bald, the Lean linker and this description all go on until nothing is loaded any more. But Bald stops like GNU ld if the storage takes the place of a weak definition: for `int v` that is weak in
the first object, and an archive with a member for the ordinary `v` before one that brings COMMON storage for `v`, neither loads the first member. The Lean linker and this description do, so they refuse such a file.

LLD 23 sometimes says nothing about a missing `__wrap_f` or `f`, although `f` has strong references: if a member that `--wrap f` loads at the end has a weak reference to
`__wrap_f`, or if a file defines `__real_f` as weak. The references are zero then. The description refuses such a file, and the Lean linker reports the name. With `-z muldefs`, `--wrap` can make LLD forget that a definition is strong, so that a later one takes its place. The Lean linker keeps the first.

LLD 18 differs from GNU ld and Bald in two ways that the description refuses. It leaves `.ctors` where they are, so nothing runs them. And in
the data of a program it stores `x@dtpoff` as a distance from the thread pointer, where the other linkers count from the start of the block. Compilers only
use that in debug information.

Both linkers make wrong static programs from `--defsym g=f` with an indirect function `f`, and the description refuses them. LLD 23 runs the start of the section that has the resolver of `f` as
the resolver of `g`, so the program crashes unless the resolver is there. At a fixed address, GNU ld 2.42 gives the two names different addresses, so `g == f` is false. Its static PIEs and Bald's programs are right
(part `old` of the test).
