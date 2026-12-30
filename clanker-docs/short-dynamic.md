# What a correct program with a loader is, in short

[Short.CorrectOutput](../verification/ShortDynamic.lean) extends [the short description of a correct program](short-program.md) to
programs that a dynamic loader starts and to shared libraries, for x86-64. The description of the program's own sections stays the same:
contents, access, constructors, unwinding. New are the names that another file can define.

It reaches 1,544 lines of code and 500 of comments, static programs included.

**It is tested, and only parts are proved.** No theorem says yet that the [detailed description](link-claim.md) implies it or that its checker is sound. Of the clauses of `Dynamic`, `Requests`, `Orders`,
`Exports` and the one about copied variables are proved for a file, up to [conditions that a program tests on it](#what-the-proof-assumes). `runs` isn't proved: that in every process each reference leads to what the
loader finds. Nor are `Starts` and `late` joined with the rest, although single theorems have their parts, and no theorem starts from the words of a command. What is proved so far:

- [ShortDynamicProofs](../verification/ShortDynamicProofs.lean): references to other files leave the objects, sections and groups as they are, and the memory of a file at
  another address is that of the file, apart from the words that the loader fills.
- [ShortReadProofs](../verification/ShortReadProofs.lean): both descriptions read the same tags, entries for the loader and rows of names from a file.
- [ShortHashProofs](../verification/ShortHashProofs.lean): they find the same rows for each name in both kinds of hash tables. A search in a table that the detailed one accepts stays in
  memory and ends.
- [ShortFillProofs](../verification/ShortFillProofs.lean): the detailed description has a symbolic value for each word (`View.word`), such as "what the loader finds for row 5".
  In every process, the word holds just that once the loader is done. Bytes that the loader doesn't write are those of the file.
- [ShortOrderProofs](../verification/ShortOrderProofs.lean): of `Orders`, that entries don't overlap and can be written, the sizes and places of the tables, that no tag repeats, and that all hash
  tables lead to the same rows.
- [ShortLateProofs](../verification/ShortLateProofs.lean): each slot for a late call has the code that the short description asks for, so the loader can fill it in (`Late`).

- [ShortVersionProofs](../verification/ShortVersionProofs.lean): both descriptions read the same versions from the records of DT_VERNEED and DT_VERDEF, and find the same version for a row.
- [ShortExportProofs](../verification/ShortExportProofs.lean): what the row of an exported name says: name, version, binding, visibility, kind, size, and where it leads. GNU ld can give
  a limit of the image such as `end` the type and size of a variable of a library (`Lent`), and a definition without a type or a size, or a weak one, those of the same name elsewhere (`Typed`, `Sized`).
- [ShortScriptProofs](../verification/ShortScriptProofs.lean): both descriptions read the same words and rules from a version script, and give a definition with a plain name the same version. This is
  for scripts of ASCII characters, in GNU mode.
- [ShortOrdersProofs](../verification/ShortOrdersProofs.lean): all of `Orders` (`Loaded.orders`), apart from what `TidyFile` lists because the detailed description doesn't say it: only known tags, no
  DF_TEXTREL, headers of kinds that the loader ignores, and at least one row of names.
- [ShortRequestsProofs](../verification/ShortRequestsProofs.lean): of `Requests`, the path of the loader, DT_NEEDED and the other strings of the dynamic section, the records of versions
  (`records`, `packed`), PT_PHDR if there is one, and for each name that the loader looks for elsewhere, whether it insists on it and who can supply it (`Loaded.requested`).
- [ShortLibraryProofs](../verification/ShortLibraryProofs.lean): both descriptions read the same names and versions from a library of the link (`library_same`). The Lean linker goes by the section
  headers and the short description by the dynamic section, so `Directed` says that these agree.
- [ShortMarksProofs](../verification/ShortMarksProofs.lean): the Lean linker takes a name for one that has to exist exactly if a symbol of an object, the command or a library says so.
- [ShortOfferProofs](../verification/ShortOfferProofs.lean): a library defines the same names for a link in both descriptions, and asks for the same ones (`library_offers`, `library_asks`).
- [ShortSupplierProofs](../verification/ShortSupplierProofs.lean): a name that no object defines comes from the same library in both, the first one that has it, and from the same symbol there (`supplied_same`).
- [ShortNamedProofs](../verification/ShortNamedProofs.lean): the file asks the loader for the name and version of the library's definition (`requested_library`).
- [ShortInsistProofs](../verification/ShortInsistProofs.lean): where the Lean linker takes a name for one that has to exist, a symbol of an object insists on it, or the command (`firm_from`).
  A name and version that the detailed description finds in a library, the short one finds, too (`given_supplied`), and a late call that only a library wants is `Idle` (`late_idle`).
  `RequestObjects` compares the effective names of undefined and COMMON rows, so an input may also have names such as `f@P1` and definitions such as `f@@P2`.
- [ShortRequestNames](../verification/ShortRequestNames.lean) proves the entire `Requests.names` clause (`Loaded.request_names`).
  A defined row is reachable through a hash table. A strong undefined row comes from an object or the command. For a weak row,
  `requested_spelling` shows why checking the bare name and the explicit version suffices. If a library supplies the input name,
  the name belongs to that row's list of spellings. Without a supplier this proof covers only plain names.
  Symbol zero and copies are the two exceptions in the clause.
- [ShortLoaderConditionProofs](../verification/ShortLoaderConditionProofs.lean) derives this clause for a file (`Loaded.names_settled`), and all of `Orders` (`Loaded.orders_checked`).
  It starts from the names that the Lean linker settled (`settleNames`) and the conditions of the detailed description. The search itself says which names a
  library needs, which library supplies a name, and that no object defines it. Only [conditions that a program tests](#what-the-proof-assumes) remain.
- [ShortRequestProofs](../verification/ShortRequestProofs.lean) joins all clauses of `Requests` (`Loaded.requests_`): the loader, the libraries in the order of the command, the names, versions,
  search paths and flags. The linker's choice about optional names (`unasked`, `cleared`) is a parameter, since `runs` has to fit it.
- [ShortLoaderExample](../verification/ShortLoaderExample.lean) has a real file that meets all premises of both theorems at once: a PIE with a loader that calls a function of a
  shared library.
- [ShortSeenProofs](../verification/ShortSeenProofs.lean): both give a name the same visibility, the strictest one that any object asks for (`seen_same`).
- [ShortTextProofs](../verification/ShortTextProofs.lean): the row of an exported name with a plain name has the name, version, binding and visibility that the short description asks for
  (`exported_text`).
- [ShortPresentProofs](../verification/ShortPresentProofs.lean): with that, such a row says all that others have to know about the definition (`Loaded.presents`): its address, kind and size too.
  The hash tables lead to it (`complete_row`).

- [ShortVersionedExports](../verification/ShortVersionedExports.lean) handles `f@V` and `f@@V`. Both export `f` with the hash and text of V.
  Only the first requires a version in a lookup. `Loaded.complete_explicit` gives the hash-table witness of `Exports.complete`
  for a listed, offered definition with ordinary storage, including TLS. It assumes matching raw and selected names,
  a nonempty retained version, agreement on the definition, visibility and placement, and the table, address and TLS bounds
  of `complete_row` and `presents`. It excludes COMMON and indirect functions.
- [ShortRequestExamples](../verification/ShortRequestExamples.lean) checks a strong input reference to `f@P1` in both directions
  and two exports of one provider, `f@P1` and `f@@P2`. The axiom audit imports the examples and both proofs.

- [ShortCompleteProofs](../verification/ShortCompleteProofs.lean) has all clauses of `Exports`: the hash tables lead to the same rows, others find every definition that they have to (`Loaded.complete`)
  and nothing else (`Loaded.honest`), and no name that the file asks for is hidden.
- [ShortLaidProofs](../verification/ShortLaidProofs.lean) gives these rows the layout of the detailed description (`LaidCase.laidout`), and derives `Exports` from tests (`Loaded.exports_checked`).
  For that, [ShortLayoutProofs](../verification/ShortLayoutProofs.lean) only needs that both read the same sections, since the names of a link with libraries can have versions.
- [ShortExportExample](../verification/ShortExportExample.lean) has a real file that meets all premises of `exports_checked` at once: a shared library with a version script, a function that others
  find, one that they don't, a thread-local variable and a constructor.

- [ShortCopyProofs](../verification/ShortCopyProofs.lean) has the clause about copied variables (`Loaded.copied_`). That the copy has the address, size and alignment that the row says, can be read and
  written, stays writable, and is a row that glibc finds all comes from the detailed description. [ShortCopyExample](../verification/ShortCopyExample.lean) has a real program with a copy that meets all premises.

Still open are the step from there to `runs`, and the step from the words of a command.

### What the proof assumes

These are the conditions besides the detailed description. A file that breaks one can still be right, but the theorem says nothing about it.

| Condition | What it says | Why usual files meet it |
| --- | --- | --- |
| `known parts` | The dynamic section only has tags that the short description knows, and no DF_TEXTREL. Headers that the loader ignores are in memory too, and not larger in the file. | Linkers write no others for x86-64. |
| `plain rows` | There is a table of names whose first row can be read, and a hash table. No name that the file asks for has an `@` or is hidden. | Linkers put the version into its own table, and mark only definitions as hidden. |
| `plain versions` | Each version has a number of its own, from 2 on. The name of a version that the file defines isn't empty and is right behind its record. | Linkers count from 2, and write the records so. |
| `optional names` | If the file has an optional request for a name, and an input insists on another version of this name, then no object defines that one. At most one library has it, and the layout gives it no address. | Few programs use two versions of one name. |
| `Agree.dynamicSettings` and `sameVersions` | The loader, soname, run paths and `-z` settings are those of the command, and the short rules know them. The libraries have the same names and versions. | Both read them from the same words and bytes. |
| `objects`, `libraries` and others of `Agree.parts` | The Lean linker and the short rules have the same objects, libraries, names of `-u`, `-shared` and `-z defs`. A command can name a library twice. | Both read them from the same bytes. |
| `Agree.exported` | The Lean linker exports each definition that the short description wants others to find. Both have the same definition, name, version and visibility for it. | Both follow the same rules. A pattern in `extern "C++"` is the exception. |
| `Agree.honest` | Each row that defines a name is for such a definition, for one in a section that takes no memory, for another name of a copied variable, for a limit of the image such as `_end` with the right address, or for a version. | Linkers export nothing else. |
| `Agree.sources` | Both have the same sections of the objects, with the same contents, relocations and groups, and COMMON storage has the size that the objects ask for. The proof leaves out old lists of constructors (`.ctors`). | Both read them from the same bytes, and compilers write `.init_array`. |
| `Agree.addresses` | The conditions `flat`, `complete`, `entries` and `low` of [ShortConditions](../verification/ShortConditions.lean) for programs without a loader. Constants are never written or run, and only the inputs have thread-local data. | The same as there. |
| `Agree.copies` | Both have the same library for a copied variable, which isn't protected there and has the alignment that both read. If the detailed description takes it for constant, the library can't write it. The other names of the variable, with their versions, lead to the copy if others can ask for them. | Both read the same library. Linkers export all names of a copied variable that they or the program can use. |

The checker of the detailed description prints the first three as `unusual`, and [ShortAgreeMain](../verification/ShortAgreeMain.lean) tests the others with `--file`.
For the 535 compiler commands of `link_reference_covered.py --dynamic`, in C, C++ and Rust, the checker accepts 1,453 files of GNU ld, LLD and Bald in GNU mode, and none breaks one of the
first three. The others hold for 908 of the 1,052 files of GNU ld and Bald.
The other 144 files, by reason:

| Files | Reason |
| --- | --- |
| 44 | Patterns in `extern "C++"` in a version script. The claim leaves them out too. |
| 24 | `--exclude-libs`, which only the short rules leave out. Distributions use it for shared libraries, so it would be the first to add. |
| 20 | A `-z` option that the description has no meaning for, such as `muldefs`, `ibt` or `shstk` |
| 11 | The checker of the detailed description finds no places in the file |
| 8 | `-Ttext` and `-Ttext-segment` |
| 4 | `--defsym`. The description has its names in a file of their own, and the proof leaves them out. |
| 4 | `--package-metadata`. The Lean linker has its note in a file of its own. |
| 4 each | `--copy-dt-needed-entries`, `--allow-multiple-definition`, `--error-unresolved-symbols`, `--unresolved-symbols=ignore-in-shared-libs`, `-I` for the loader, and a library that the command names as `libx.so.1` |
| 5 | The Lean linker refuses the command: a shared library in a static link, or link-time optimization |

The survey tries options one by one, so these numbers don't say how often builds use them.

The work on the proof shows where the detailed description is too weak. It accepted these files, which glibc 2.39 can't run or runs wrongly:

- a function of a library that has an address in the program, if its row isn't in the hash table: pointers to it then differ between the two;
- an entry of an unknown kind, or for a row behind the end of the table of names, if no section uses its word;
- an empty DT_JMPREL with DT_PLTREL = DT_REL;
- a name that the file asks for, if its row is local or has a visibility: glibc then takes the row itself and doesn't search;
- a PT_TLS that is far larger than the thread-local sections;
- an exported plain number whose row doesn't say SHN_ABS, in a file that moves: other files find it with the load address added;
- a file without rows of names whose DT_GNU_HASH leads nowhere (only the statement, not the checker);
- a version that no library has, if no entry uses it: glibc checks all of them when it starts the program;
- a program that moves and has no PT_PHDR: glibc takes the load address from there;
- any address in code for an optional name that nothing defines, in a program with a loader;
- the row of a copied variable, or of a function with an address in the program, that is local, hidden or of an unknown binding: glibc skips it, so the library uses its own;
- an address of a function that comes from an entry for calls (R_X86_64_JUMP_SLOT): glibc then skips the address that the program gives the function;
- a name that the file asks for, if the number of its version has the mark for hidden ones: glibc ignores the mark, and the detailed description then sees no version;
- an entry that nothing uses, if the loader can't find its name although the file insists on it: a library has the version, but not for this name; only an older, hidden version of the name
  exists; or no file of the command has the name, and a library only needs it once it calls it;
- the row of an indirect function that a library binds to itself, if it has SHN_ABS: glibc then calls the resolver without the load address.

`Means` lets a file export a limit such as `_end` at any address if the command does not ask for that name. The claim now asks for the right address there, too (`Tells`), as does `Agree.honest`.

Open: other streams are changing the detailed description, and in rare cases this one may then answer differently. Nobody has compared the two yet for
- exported types and sizes that come from a library's symbol of that name, and names that a program may leave unexported because every library has them as the other kind, function or variable ([stream 143](lean-linker-roadmap.md));
- operations on 32 bits with an address from 2 to 4 GiB, loads with relocation 9, and a thread-local access as the last code of a segment ([stream 135](lean-linker-roadmap.md)), which also changes the list of instructions here;
- COMMON storage and a weak variable of a library ([stream 148](lean-linker-roadmap.md)): this description refuses right files of such links until `replacer` follows. The rule is in stream 158 of the roadmap.

The detailed description refuses all others of these now. It also refused right files: one object has a weak reference to an old version `f@P1`, and another needs the default
one of `f`. All linkers then write a weak row for `f@P1`, which it now accepts. The same
holds for a library that exports a constant in a section which linkers divide, as with `-fmerge-all-constants`.
The part `faults` has files for each kind of unused entry that the clause `names` accepts, and glibc opens them.
The short description accepted one kind that the detailed one refuses: a hidden version for a copied variable or for a function
with an address in the program, which a library that asks without a version doesn't find.
[short_against_detailed.py](../verification/short_against_detailed.py) gives damaged files to both checkers and lists those that only the short description refuses.
Some of these are no gaps: the short checker also compares sections that nothing refers to, which both texts let a linker leave out. The short text is stricter
where two versions have one number, or where the unwind record of the PLT is too long.

## The idea

The claim is about **every process** that contains the file and in which the loader finds what the file needs. In each of them, wherever the files are and in whatever
order they are searched, a reference in our sections leads to the address that the loader finds for the name and version. The inputs of
the link decide which name and version that is.

So the description needs no rule of its own for newer libraries, `LD_PRELOAD`, a program that replaces a function of a library, or plugins. These are
all processes with other files, or with the files in another order.

A claim about every such process would say nothing if there were none. The clause `names` prevents that: the file can only insist on a name that a library of the
command or the file itself has, or that a shared library leaves to the program that loads it. There is one exception (`Idle`): GNU ld can keep a late call that no code uses any more, for a name
that only a library needs. The program runs without it unless the loader looks for all names at the start. The checker also looks at the process of the file and the command's own
libraries, and tests that everything is found there.

## In plain words

A program or shared library is right if, for some placement of its sections:

1. **Kernel.** It can be mapped, and a program names the loader that the command asks for.
2. **Names from elsewhere.** A name that no input defines is looked up with the version that the first library of the command has for it. A shared library also
   looks up its own names, since others can replace them. It doesn't do that for hidden and protected names, with `-Bsymbolic`, for names that a
   dynamic list leaves out, or for names that a version script makes local.
3. **References.** Data, words of the GOT and direct accesses hold the address that the loader finds. Calls go to the function that the loader finds for calls, or to code that jumps
   through a word that holds its address. That is another address only if the program gives the function one of its own (4). A call can go to that one too, since the code there goes on to the function. An optional name that nobody defines is zero. A program can also store zero in data for an optional name that no library of the
   command has, although a library that is loaded later could define it.
4. **Addresses given to others.** If a program gives a library's function an address of its own, every file finds that address, and the code there runs the
   function. If it keeps a library's variable in its own memory, the loader copies the right variable in full, aligned, into memory that nothing else uses, and the
   variable's other names lead there too.
5. **Late calls.** If a function is bound at its first call, the code that runs until then gives the loader the number of the right entry. The word stays writable, and the
   loader finds the words of the GOT that it needs for itself.
6. **Exports.** Each hash table leads to each exported name with its version, address, kind, size, binding and visibility, and to nothing else.
   A library exports what visibility and the version script allow. A program exports what its libraries mention ([with a choice](link-claim.md) if they have the name only as the other kind, function or data), and what `-E` or a dynamic list asks for.
7. **Threads.** Each way to find a thread-local variable gives its place: a call of `__tls_get_addr`, a descriptor, or a distance from the thread pointer. A library can use such a distance
   if the loader fills it in and the file says so (DF_STATIC_TLS). A distance that the linker fixed is wrong there, since the library's block can be anywhere.
8. **Constructors and destructors.** The loader is given the functions `_init` and `_fini` and the rows of constructors and destructors, complete and in order.
9. **Requests.** The needed libraries are in the order of the command. One that `--as-needed` made optional can be missing if nothing comes from it. The library's own
   name, the search paths and the flags are those of the command. The loader can read all its tables, headers and records of versions. The file insists on a name only if an input does, and on a version only if a library of the command has it.

## The model of the loader

[ShortLoader](../verification/ShortLoader.lean) follows the ELF specification, its supplement for x86-64, the document about symbol versions, and glibc where these leave something open.

- **Reading** (`nameRow`, `versions`, `gnuRows`, `sysvRows`): names, versions and hash tables, from the addresses in the dynamic section.
- **Finding** (`offering`, `Process.find`): the first file with a definition of the right version, by its hash table. DT_SYMBOLIC puts the library itself first. An entry that only stands for a function of
  another file counts for its address, but not for a call. The source of a copy is never the program itself.
- **Filling** (`Module.filled`, `Module.memory`): what each kind of entry puts into its word.

| Left out | Why this is harmless |
| --- | --- |
| How libraries are found on disk, and their order | The claim holds for every list of files. DT_NEEDED and the search paths are compared with the command. |
| When a word is filled | A late call gets what an immediate one would get. Clause 5 covers the way there. |
| What the resolver of an indirect function returns | It stays a symbol, as in static programs. |
| The order of constructors between files, and the places of thread-local blocks | The loader decides both. The file only has a say through DT_NEEDED. |
| How much memory a segment gets beyond its sections | More than needed does no harm. |
| Unloading, audit modules, prelinking | The file has no say in them. |
| `STB_GNU_UNIQUE` | Such a name has one definition in the whole process. In a list of files, that is the first one. |
| The late descriptors of older versions of glibc | Newer ones fill in descriptors at the start. The tags for this are accepted and not checked. |

**Refused, not ignored:** relocations in read-only memory (DT_TEXTREL), DT_REL, filters, and every other tag or kind of entry that the model doesn't know. Also options and `-z` settings
without a meaning here, patterns in quotes, brackets or `extern "C++"` in a version script, and a dynamic list together with `-Bsymbolic`. For such a command, no file is right.

### Other loaders

The model follows glibc. musl differs in these ways:

- It ignores the version that a reference asks for, and only takes default versions. So the comparison with musl uses files without versions.
- It adds the addend of R_X86_64_JUMP_SLOT and GLOB_DAT, which the specification and glibc ignore. The description asks for zero there.
- It binds all functions at the start.

### What the ABI leaves open

- **Protected functions.** A program at a fixed address can give a protected function of a library an address of its own. The library can still use its own address for it, so the two can differ when they compare them.
  glibc makes them agree if the library asks the loader, as files of GNU ld do. LLD and Bald store the library's own address. Both are right here, and the model uses the library's address.
- In all other cases, two files that take the address of a function get the same one. This also holds if the program took it without a PLT entry, since then all find the
  definition in the library.

## How to read it

1. [ShortLoader](../verification/ShortLoader.lean), about 130 lines of code.
2. [ShortDynamic](../verification/ShortDynamic.lean), from the end: `CorrectOutput`, `DynamicLinks`, `Dynamic`, and the clauses that it names.

`bound` connects it with the static part: it takes the objects of the link and turns each reference that the loader has to resolve into one to a plain number, the address that the loader finds. Then
`Program` says that all references are right, as for a static program.

## What was tested

The parts `loader`, `options`, `languages`, `faults`, `bytes` and `random` of [short_program.py](../verification/short_program.py) use GNU ld, LLD, Bald in GNU mode and the Lean linker.

- **Accepted:** a library and a program that use each other's functions, variables, indirect functions, thread-local variables, two versions of one name, optional names and constructors.
  They are linked in four ways (PIE, fixed address, late binding, packed relocations) and with options that change which names others find. Also C++ and Rust, the latter as program, `cdylib` and `dylib`, and programs from Clang and for musl. All of
  them are checked for the words that the compiler passes to the linker, also those of LLD.
- **Real processes:** the test stops each of these programs, reads which files are where, and compares every word that the loader filled in with the model, in all files of the process. They agree, apart
  from data that the C library changes later. A program with musl agrees too. This includes which definition each name gets, copies, and thread-local offsets.
- **Other processes:** the same holds with a preloaded file that replaces functions and variables, and for a plugin that the program loads itself.
- **Faults:** 45 kinds of damage are refused, at the placement of the good file. For each clause about the file, at least one damaged file is refused by it alone. The test checks that.
- **Random bytes:** a program and a library are copied with one byte changed in what the loader reads. Each copy that the description accepts runs like the original, with late and with immediate binding.
- **LLD's rules:** `part_lazy` judges 900 random commands by LLD's rules, and C++ programs and a library from `g++`. Each file that LLD 23, Bald in LLD mode and the Lean linker make is
  right, or the test names the reason: a fault or limit in this document. `part_missing` compares what the three do with a missing weak name: it is zero in a program that is
  linked without any library, and otherwise the loader looks for it. The Lean linker doesn't follow LLD's `-pie -z dynamic-undefined-weak` without a library, which leaves the name to the loader (`Plan.exempt`).
  `part_named` has the visibility of `--defsym x=y`, which only GNU ld takes from `y`, COMMON storage for a variable that a library has too, and the binding of `__wrap_f`.
  `part_renamed` has 800 random commands with `--wrap` and libraries. All 274 files of the Lean linker are right, and so are 283 of Bald and 153 of LLD. The test names the reason for each of the others. How Bald selects members depends on whether a CPU core runs two threads, so the numbers are from one kind of host; link 614 failed only on the other until Bald checked again whether `__wrap_f` is defined.
- **Random links:** 300 commands for GNU ld with small objects, libraries, versions, visibility, weak and COMMON names, archives and options that change exports. GNU ld links 139 of them. The description
  accepts 101 files, has no meaning for the options of 32, and refuses 6 because of the faults of GNU ld below.
- **COMMON storage and libraries:** 13 orders of storage, a weak definition and two libraries that have the same variable, each with and without `--as-needed`, are linked, run and judged.
  With `--as-needed`, storage makes a linker load a library whose variable has a value. A weak definition behind that library counts again. If the library with the value stands behind another one with
  the name, the storage still gives way, and the loader takes the variable of the first. The description used to refuse the right files in these three cases.
- **Real links, by hand:** the commands of the two surveys in [link_reference_covered.py](../verification/link_reference_covered.py), in C, C++, Rust and Go. With GNU ld, the description accepts 278 of
  280 small and all 127 larger links. The two others are programs that don't start, because of the empty entry below. With Bald it accepts all of them. No link was refused because of `extern "C++"`,
  text relocations or filters.

[ShortCheckDynamic](../verification/ShortCheckDynamic.lean) can't try every process. It takes five in which each name and version has an address of its own: the file's own definitions come first, or
other files define everything before it, and optional names are there or not. In one, the program gives each function an address of its own, and in one all functions of other files are indirect.

These tests found mistakes in the description itself. The comparison with real processes found one in the model: the C library of Ubuntu 24.04 has R_X86_64_JUMP_SLOT entries with an addend, which the model had added.
The changed bytes found program headers at the wrong address, tables without an end, records of versions in another format, copies that the loader skips,
hash tables that lead out of memory, a first symbol that isn't local, and more first values than thread-local variables.
Random links with indirect functions found that a name of `--defsym` for one was taken for an ordinary function.
The proof about version scripts found that comments with `#` were read as text.
The work on the proof found the worst one: the description asked that a call goes to the address of the function, also where a program gives it an address of its own. In such a process, no library that calls
functions of others would have been right. The checker didn't try such a process then.

## Differences between linkers

The description refuses these files, since a program can go wrong:

- **LLD 18, dynamic lists.** In a shared library with `--dynamic-list`, a thread-local variable that the list leaves out gets the number of its file from the loader, but the offset from the
  library itself. If another file defines the name too, the code finds another variable. With `-Bsymbolic` the loader looks into the library first, so that is right.
- **GNU ld 2.42, two names for one copy.** If a library has two strong names for a variable and the program uses one of them, GNU ld only exports that one. The library keeps using
  the old place for the other.
- **GNU ld 2.42, an empty entry for a late call.** Some links leave an entry of kind R_X86_64_NONE in DT_JMPREL. With late binding, glibc stops the program at its start ("unexpected PLT reloc type 0x00").
- **GNU ld 2.42, `--defsym x=y+4`.** It exports `x` as a fixed number (SHN_ABS), so other files don't find it where the program was moved. Bald [differs on purpose](compatibility.md#dynamic-linking-and-symbols).
- **GNU ld 2.42, `__tls_get_addr`.** It can stay in the symbol table as a name that the loader has to find, although nothing uses it any more.
- **LLD, COMMON variables.** If an object has `int v;` in COMMON storage and a library has `v` with a value, LLD keeps the storage of the object, which then starts at zero and has at least the size of the
  library's variable. GNU ld and mold take the variable of the library, and [so does Bald](compatibility.md), also in LLD mode: LLD's way is its bug [#73693](https://github.com/llvm/llvm-project/issues/73693).
  The description and the Lean linker do as Bald, so the description refuses LLD's file.

- **LLD 23, a loader without a dynamic section.** With `--dynamic-linker` but no library, LLD names the loader and writes no dynamic section. glibc's loader crashes with such a program.

With LLD's rules the description also refuses some right files:

- With `--wrap f`, LLD doesn't export `__real_f`, even if a file defines it. It can also load an archive member for `f` or `__real_f` that nothing refers to in the end. Bald does neither.
- With `--wrap f`, LLD doesn't export COMMON storage for `f`, unless a file refers to `__real_f`. It exports every other definition of `f`. The description, Bald and the Lean linker export this one too.
- LLD reads the names of a library one by one. If the library needs a name that an archive before it has, LLD loads this member at once, before it knows what the library defines itself. So it can load more
  members than the description, which takes the library as a whole. The Lean linker does the same as the description.
- For LLD, a hidden reference takes nothing from a library, so a later archive can still supply the name. The description and the Lean linker don't load that member.
- If two sections with equal contents are never referred to, the checker can't tell them apart, and finds "overlapping sections". That can happen with GNU ld's rules too.

Bald had one fault of this kind, which the survey found in static Rust programs: in GNU mode, two names of one indirect function could have different addresses at a fixed address, if code called one of them. All
names have one address now. GNU ld and LLD still give them two if code computes the addresses without the GOT, or if data holds them, so the description refuses such files. The same holds if code takes the address of one name and the file exports another, and with GNU ld if code only calls it. (LLD then keeps the resolver's answer for both, which is right.) glibc doesn't start such a program if a library asks for the other one.

These are left to the linker:

- A program can store zero in data for an optional name that nothing in the link defines, or let the loader look for it.
- With `-Bsymbolic` or a dynamic list, a library's indirect functions and thread-local variables can still be open to others, as with GNU ld.
