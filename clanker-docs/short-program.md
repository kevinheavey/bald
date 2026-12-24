# What a correct program is, in short

[Short.Correct](../verification/ShortProgram.lean) says in a few hundred lines what a linked program has to be once it is
loaded. It is meant to be read. Another stream describes the file in detail, with its headers and tables
([equivalence with Bald](link-reference.md#equivalence-with-bald)), and Lean is to prove that the detailed description
implies this one ([stream 119](lean-linker-roadmap.md#stream-119-a-short-description-of-a-correct-program)).

So far it covers static x86-64 programs at a fixed address, with or without a C library. **It is tested, but nothing is proved about it.**

## In plain words

Given the selected object files in the order of the link, the entry symbol, and whether the command has `--gc-sections` and
`--eh-frame-hdr`, a file is a correct program if the kernel accepts it, no name has two ordinary definitions, and the input sections
have some placement for which this holds in memory:

1. **Contents.** Each section in the program has the bytes of its object file, or zeros for `.bss` and COMMON storage, except in relocated
   fields. It is in one piece and aligned. Only the strings and constants of mergeable sections and the unwind
   records can be placed one by one.
2. **References.** Each relocated field leads to the definition that its name has. A strong definition comes before a COMMON one, and that
   before a weak one. Among equals the first file wins, without the COMDAT copies that are left out. A linker can replace an
   instruction only with one from a short table, such as `lea` for a load from the GOT, and the field in it has to be right too.
3. **Nothing is missing.** Every loaded section is there, except for copies in later COMDAT groups. With
   `--gc-sections` that is only so for sections that something in the program refers to, constructors, startup code, notes, and those with `SHF_GNU_RETAIN`.
4. **Access.** The program can write its writable data and nothing else, and it can run its code. RELRO covers no data that
   stays writable. The stack holds no code, unless an input asks for that or doesn't say.
5. **Identity.** Different data has different addresses. Only equal strings, constants and unwind records can share theirs.
6. **Startup.** Execution starts at the entry symbol. Constructors are in one row without gaps, by priority and then in the order of the command. The
   pieces of `.init` form one function, and so do those of `.fini`.
7. **Threads.** The template for thread-local storage holds each thread-local section, initialized ones in its stored part.
8. **Indirect functions.** The startup code fills one word for each with what the resolver returns, and calls go through that word.
9. **Unwinding.** From the records that the program registers, and from the search table if there is one, an unwinder that stops in
   a function finds the function's own record, with its handler and rules.
10. **Names of the linker**, such as `_end`, `__bss_start` or `__start_x`, serve their purpose. Any value that does is right.

## How to read it

- [ShortObject](../verification/ShortObject.lean) reads object files from their bytes and says which definition a name has.
- [ShortProgram](../verification/ShortProgram.lean) has the model of the kernel (`Loads`, `mapped`, `access`), the startup code of
  the C library (`Choices`, `started`), what a relocation means (`formula`, `Means`, `changes`), and the claim (`Program`, `Correct`).
- [LinkTlsForms](../verification/LinkTlsForms.lean) lists the replacements for thread-local accesses.

`lean --run ClaimSize.lean ShortProgram Short.Correct` counts all that it reaches, without proofs: 542 lines of code and 173 of comments. The same count
for `LinkReference.Equivalence.Equivalent` gives about 25,600 lines of code.

## What was tested

[short_program.py](../verification/short_program.py) uses GNU ld, LLD, Bald in GNU mode and the Lean linker. The link order comes from
GNU ld's `--trace`, except for LLD, because Bald's prints archive members in the order of the archive.

- All four make files that the description accepts: a C program with glibc, with and without `--gc-sections`, a C++
  program with exceptions and thread-local strings, with and without a search table, and a small one without libraries.
- 16 faults in the C program and 8 in the unwind information of the C++ program are each refused at the true placement, so some clause
  fails. The test prints which one.
- In the small program, a change to any byte of a section breaks a clause at the true placement, and a change to
  another byte breaks none. A few changed files are right with another placement. An example is a changed distance to
  zero-filled storage that then lies at another free place. These programs run like the original.
- A process has exactly the bytes and the access of the kernel model after `execve`. When `main` starts, each resolver
  has filled its word, constants are unchanged, and the pages of RELRO are read-only.

[ShortCheck](../verification/ShortCheck.lean) tests the clauses. It uses tables where the description quantifies over all symbols, and no theorem says
yet that both agree. Its search for a placement follows the references from the entry point. If the search fails, the
file can still be right.

## What it leaves open

These are free on purpose. Two correct programs can differ in them:

- addresses, and the order of sections apart from constructors and `.init`
- which of several equal strings or constants a reference leads to
- unused strings, and padding between sections and at the end of unwind records
- the instruction, where the table has several for one purpose
- the offset of a weak thread-local variable that nothing defines. glibc refers to some, tests another name first, and the linkers store different values
- whether offsets in a block of thread-local variables count from its start or from the thread pointer

It says nothing about these, so nothing is guaranteed for them:

- debug information, symbol tables, section headers and other parts of the file that aren't loaded
- `.note.gnu.property`, which linkers merge, and the build ID
- whether a link fails, and the text of errors
- what is cut from the end of an unwind record, beyond that it is zeros

Files that need these don't meet the description yet, even if they are right: `.ctors`, CREL and APX relocations, thread-local accesses of the large code
model, `--defsym`, `--wrap`, linker scripts, `--icf`, and all position-independent and dynamic output. The list of files is an input, so the
description doesn't say yet which archive members a command selects.
