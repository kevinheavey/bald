# What a correct program is, in short

[Short.Correct](../verification/ShortProgram.lean) says in a few hundred lines what a linked program has to be once it is
loaded. It is meant to be read. Another stream describes the file in detail, with its headers and tables
([equivalence with Bald](link-reference.md#equivalence-with-bald)), and Lean is to prove that the detailed description
implies this one ([stream 119](lean-linker-roadmap.md#stream-119-a-short-description-of-a-correct-program)).

This page is about static x86-64 programs, at a fixed address or as static PIEs, with or without a C library.
[Another](short-dynamic.md) adds dynamic programs and shared libraries. **It is
tested. [Proofs](#what-is-proved) cover how it reads objects and selects files, but
not the output file yet.**

## In plain words

Given the words of a linker's command and what each path holds, a file is a correct program if the rules for the command select some
files, the kernel accepts the program, no name has two ordinary definitions, and the input sections have some placement for which this holds in memory:

1. **Contents.** Each section in the program has the bytes of its object file, or zeros for `.bss` and COMMON storage, except in relocated
   fields. It is in one piece and aligned. Only the strings and constants of mergeable sections and the unwind
   records can be placed one by one.
2. **References.** Each relocated field leads to the definition that its name has. A strong definition comes before a COMMON one, and that
   before a weak one. Among equals the first file wins, without the COMDAT copies that are left out. A linker can replace an
   instruction only with one from a short table, such as `lea` for a load from the GOT, and the field in it has to be right too.
3. **Nothing is missing.** Every loaded section is there, except for copies in later COMDAT groups. With
   `--gc-sections` that is only so for sections that something in the program refers to, constructors, startup code, notes, and those with `SHF_GNU_RETAIN`.
4. **Access.** The program can write its writable data and run its code. It can write nothing else, except for data that is all zeros. RELRO covers no data that
   stays writable. The stack holds no code, unless an input asks for that or doesn't say.
5. **Identity.** Different data has different addresses. Only equal strings, constants and unwind records can share theirs.
6. **Startup.** Execution starts at the entry symbol. Constructors are in one row without gaps, by priority and then in the order of the command. The
   pieces of `.init` form one function, and so do those of `.fini`. Between them there can only be instructions without an effect. The words of an old
   `.ctors` section are turned around, since such a list runs from its end.
7. **Threads.** The template for thread-local storage holds each thread-local section, initialized ones in its stored part.
8. **Indirect functions.** The startup code fills one word for each with what the resolver returns, and calls go through that word.
9. **Unwinding.** From the records that the program registers, and from the search table if there is one, an unwinder that stops in
   a function finds the function's own record, with its handler and rules.
10. **Any address.** All of this holds for a static PIE wherever the kernel puts it. Its startup code adds the address to the words
    that the tables of the dynamic section name (`Image.moved`), and to nothing else.
11. **Names of the linker**, such as `_end`, `__bss_start` or `__start_x`, serve their purpose. Any value that does is right.

The files of a command are selected like this:

- The words are read from left to right. An object always takes part. `-lx` is `libx.a` in the first directory of a `-L` before it that has
  it. A small linker script names other files. An option that the description doesn't list has no meaning, so no file is correct for it.
- An archive is searched where it stands: its members are looked at in order, again and again, until none is loaded any more. The archives
  of a group are searched in turn until none of them gives anything.
- A member is loaded if it defines a name that a loaded file or `-u` needs and that nothing defines yet. A weak reference needs nothing.
  A member is also loaded for the ordinary definition of a variable that only has COMMON storage so far.
- `--defsym` defines a name before all files. With `--wrap f`, files that only refer to `f` mean `__wrap_f`, and `__real_f` means `f`.

### Names of the linker

A program can use some names that no input defines. The linker chooses their values, and linkers differ. These are right:

| Names | Any address that is |
| --- | --- |
| `__ehdr_start`, `__executable_start` | where the ELF header and the program headers are in memory |
| `etext`, `_etext`, `__etext` | at or behind the end of all code |
| `edata`, `_edata`, `__bss_start` | behind all initialized writable data and before `.bss` and COMMON storage. Thread-local data doesn't count |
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

`lean --run ClaimSize.lean ShortProgram Short.Correct` counts all that it reaches, without proofs: 914 lines of code and 269 of comments. The same count
for `LinkReference.Equivalence.Equivalent` gives about 25,600 lines of code.

## What was tested

[short_program.py](../verification/short_program.py) uses GNU ld, LLD, Bald in GNU mode and the Lean linker. LLD searches archives by
another rule, so its files are checked for the objects that its `--trace` names. The others are checked for the words that `gcc` passes to the linker.

- All four make files that the description accepts: a C program with glibc, with and without `--gc-sections`, a C++
  program with exceptions and thread-local strings, with and without a search table, and a small one without libraries. Also a
  C program with `--defsym`, `--wrap`, `.ctors`, thread-local variables of the large code model, `@size`, a negative absolute symbol and CREL relocations, as
  far as each linker supports them.
- Programs that find thread-local variables by calls, by TLS descriptors and by the calls of the large code model, also as static PIEs.
- The same for static PIEs, with and without packed relocations (`-z pack-relative-relocs`), and with up to 6 faults in the tables
  that the startup code reads. The checker tries two load addresses, while the description speaks about all of them.
- 150 random commands with archives, thin archives, groups, weak and COMMON definitions and COMDAT groups select the same files in the same
  order as GNU ld.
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

- **Objects** ([decoded_same](../verification/ShortDecodeProofs.lean)): if the Lean linker accepts an object file for x86-64, then
  `readObject` finds the same symbols and COMDAT groups in its bytes. The [sections](../verification/ShortObjectProofs.lean) are the same too (`section_same`).
  Relocations are not proved yet.
- **Files of a command** ([reference_selects](../verification/ShortSelectProofs.lean)): if the Lean linker's search in GNU ld's order succeeds, `select` loads the same
  files in the same order, for all archives, groups, weak and COMMON definitions and COMDAT groups. How the words of a command become these archives and groups is only tested.

Both leave out symbol versions in objects, as in `name@VERSION`, placement scripts, and symbol tables whose first row isn't empty. They also leave out definitions in
sections with SHF_EXCLUDE, which linkers drop. The Lean linker acts as if such a name had no definition there, and the short rules don't.

These theorems say that the Lean linker and the description agree. A mistake that both make would stay unnoticed, so the tests against GNU ld still matter.

### The output file

The proof that the [detailed description](link-claim.md#what-a-file-has-to-mean) implies this one is not finished, so there is no theorem about a whole file yet.
It covers programs at a fixed address so far. These parts are proved:

- [The memory](../verification/ShortImageProofs.lean) that both see is the same, before and after the resolvers have run.
- [Every relocated field](../verification/ShortMeaningProofs.lean) with a value that the detailed description accepts is right here (`field_right`). So are the
  [replaced instructions](../verification/ShortThreadProofs.lean) for thread-local variables (`found_settled`).
- A section that isn't mergeable and holds no unwind records has the right
  [bytes, alignment, access and references](../verification/ShortProgramProofs.lean) (`Whole`).
- [Names](../verification/ShortNameProofs.lean) have the same addresses for both, also strings, COMMON storage and indirect functions (`known_all`). This needs that
  both find the same definition for each name in the inputs, which is not proved yet. The program doesn't write the words from which its code takes addresses.
- [No two things share memory](../verification/ShortWholeProofs.lean), thread-local sections lie in the template, RELRO covers no data that stays writable, and
  COMMON storage is clear.
- [The start](../verification/ShortStartProofs.lean): the entry point, the stack, the words that resolvers fill, and that every section is there that has to be.
- [Constructors and `.init`](../verification/ShortRowProofs.lean) are in rows, in an order that the command allows.
- [Names of the linker](../verification/ShortServeProofs.lean) serve their purpose, also `__start_x` with `__stop_x`.
- [Strings and constants](../verification/ShortEntryProofs.lean) have the right bytes, alignment and access.

Still open are unwind records, and that the relocations, names and words of the command are read alike. Then the parts have to be put together.

The proof also found [faults in this description and gaps in the detailed one](lean-linker-roadmap.md#stream-119-a-short-description-of-a-correct-program). Some
facts will stay as named conditions of the theorem, since the detailed description allows more:

| Condition | Why it is harmless |
| --- | --- |
| Without `--gc-sections`, no section is missing | The detailed description only lets a linker drop sections to which nothing in the program refers, so the program can't notice. |
| The entry symbol is defined | Only a command with an unusual `-e` or without the startup files breaks this, and GNU ld warns about it. |
| If the program has indirect functions, its code refers to the list of resolvers | Only a program without a C library can break this. Then no code calls the resolvers, whatever the linker does. |
| Calls to optional and indirect functions use the relocations for calls, and code refers to strings by a name of their own | Compilers and assemblers write them like that. For other objects the theorem says nothing. |
| A program that refers to `__start_x` or `__stop_x` refers to both | With only one of them, code can't know where the row ends or starts. |
| No resolver writes between two pieces of `.init` or `.fini` | Only padding is there, and a linker has no reason to put a resolver's word into it. The proof just can't rule it out. |
| A static program has its accesses to thread-local variables by calls and descriptors replaced | GNU ld, LLD, Bald and the Lean linker always do that. This description refuses a file that keeps them. |

## What it leaves open

These are free on purpose. Two correct programs can differ in them:

- addresses, and the order of sections apart from constructors and `.init`
- which of several equal strings or constants a reference leads to
- unused strings, and padding between sections and at the end of unwind records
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
and LLD's order of searching archives. [Another part](short-dynamic.md) covers dynamic programs and shared libraries.

LLD 18 differs from GNU ld and Bald in two ways that the description refuses. It leaves `.ctors` where they are, so nothing runs them. And in
the data of a program it stores `x@dtpoff` as a distance from the thread pointer, where the other linkers count from the start of the block. Compilers only
use that in debug information.
