# Linking against the installed system

[The linker command](link-reference.md#the-command) takes the arguments
that `gcc`, `g++`, `clang` or `rustc` passes to `ld`. This document covers
the stages it uses for a dynamic Linux executable (PIE or not),
a shared object, a static PIE or a static executable that uses
a C library, on x86-64 and [twelve other machines](#other-machines). They read the installed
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

[A third test](../verification/system_link_scripts.py) links with
[placement scripts](#placement-scripts), and
[a fourth](../verification/system_link_efi.py) builds a UEFI program.

`python3 scripts/check-lean-machines.py` builds the linker and does both for the
other machines with their cross compilers, and runs the programs in QEMU.
It needs the packages and Rust targets that the `machines` job in
`.github/workflows/lean-proofs.yml` installs. `--arch` picks a machine.

## Stages

| Module | Work |
| --- | --- |
| `LinkReferenceSystem`, `LinkReferenceScriptSource` | Read the settings ([option list](link-options.md)) and inputs of a job, including library scripts |
| `LinkReferenceSystemScript`, `SystemLinkScriptRead` | Read placement scripts |
| `SystemLinkInput` | Read objects, shared libraries and archives |
| `LinkReferenceNeeded` | Find [libraries behind other libraries](#libraries-behind-others) |
| `SystemLinkMachine`, `SystemLinkRules` | What the ABI of each machine fixes, and its relocations |
| `SystemLinkTidy` | Finish what RISC-V and LoongArch assemblers leave open |
| `SystemLinkResolve`, `SystemLinkAdjust` | Choose the definition of each name, in input order, then apply options such as `--defsym` |
| `SystemLinkLive`, `SystemLinkFrames` | Drop losing groups, dead sections and their unwind records |
| `SystemLinkTraces` | Join the tables for stack traces, `.sframe` |
| `SystemLinkThunk`, `SystemLinkPowerSave` | Add code that calls need and that no input has |
| `SystemLinkLower`, `SystemLinkEdit` | Make GOT and TLS code of a static PIE direct, and other code changes |
| `SystemLinkReloc` | The formula, width, range and bit positions of a relocation |
| `SystemLinkScan` | Decide on GOT and PLT entries, copies and dynamic relocations |
| `SystemLinkLayout`, `SystemLinkTables`, `SystemLinkImage` | Place sections, build symbol tables and settle addresses |
| `SystemLinkScriptSelect`, `SystemLinkScript`, `SystemLinkSegments` | Place sections by a script instead |
| `SystemLinkPlt`, `SystemLinkWrite` | Write PLT code and all other bytes |
| `SystemLinkUnwind` | The unwinder's search |
| `SystemLinkAudit`, `SystemLinkProofs`, `SystemLinkScriptProofs`, `SystemLinkMachineProofs` | State and check what the bytes mean |
| `SystemLinkMeaning`, `SystemLinkMeaningOwn` | State [what a file has to mean](link-claim.md), whoever wrote it, and check it before the file is used |
| `SystemLinkMeaningFind` | Find the places of the sections in another linker's file for that check |
| `SystemLinkCompare`, `SystemLinkCompareStatic`, `SystemLinkCompareScript`, `SystemLinkCompareStale`, `SystemLinkCompareMoved` | [Compare another linker's file](#comparing-other-linkers) with the plan |
| `SystemLinkCompareThread` | Follow each [thread-local access](link-tls.md#the-same-results-without-a-profile) of a compared file |
| `SystemLinkComparePlain` | The same for [static files of other machines](#static-files-of-other-machines) |
| `SystemLinkSight`, `SystemLinkUnwindInput`, `SystemLinkUnwindFile`, `SystemLinkClasses`, `SystemLinkUnwindBoth` | Find the [unwind information](#in-memory) of the inputs in both files |
| `SystemLinkCompareNear`, `SystemLinkCompareFold` | Its searches in ordered tables, and which sections `--icf` may join |
| `SystemLinkCompareOrder` | Bald's order of archive members in LLD's mode |
| `SystemLinkComparePart` | Which part of a file the command reads |
| `SystemLinkCompareStarts` | The addresses that `-Ttext` and `--section-start` give to sections |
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

- Input bits outside relocated fields are copied unchanged, including the
  operation and registers of an instruction (`byte_exact` states it for bytes),
  zero-filled storage is zero, and no two parts overlap (`spans_apart`).
  Contents have the access and alignment that they ask for.
- Each relocated field holds the value of its ABI formula, or the part of it
  that the instruction has room for, and it fits.
- Wherever the image is loaded, each pointer in the inputs holds the run-time address of its
  symbol plus the addend (`pointer_exact`). The one exception is a weak name
  absent from the link, in read-only storage of a program at a fixed address,
  which stays zero. The same is true of GOT address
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
- The loader looks up no definition that the file binds itself (`Facts.public_local`).
- Each hash table finds exactly the defined rows of a name (`lookup_exact`).
- The RELRO range can be protected and holds no data that stays writable.
- A static PIE has no interpreter and no DT_NEEDED. All its dynamic
  relocations are RELATIVE or IRELATIVE and name no symbol (`alone_closed`).
- A [placement script](#placement-scripts) ran on the finished layout without
  a failure (`scripted_sound`).

The pointer and TLS theorems assume that the loader follows the ELF rules for
bias and symbol search, with the executable first (`Bound`, `Threaded`).

### In memory

[This model](../verification/SystemLinkLoaded.lean) maps the segments of a finished file at any address,
writes every relocation, and binds late functions at their first call in any order. It uses only the
`View`, so it holds for the files of every linker. `read` refuses a file in which two relocations write the
same byte. [The results](../verification/SystemLinkMemoryProofs.lean), after any sequence of first calls, are:

- Sections that the program does not write have their input bytes outside relocated fields (`section_loaded`),
  and each relocated field in them its ABI value (`field_loaded`).
- Zero-filled storage reads as zero (`zero_loaded`).
- Pointers and GOT words hold the address of their symbol (`pointer_loaded`, `slot_loaded`), and thread-local GOT
  entries the module and offsets (`general_loaded`, `thread_loaded`).
- On x86-64, each thread-local access in code computes the address of its variable in the block of the current
  thread, by [every access model](link-tls.md#the-same-results-without-a-profile) (`access_reaches`).
- On x86-64, running a PLT entry leads to the loader's choice of function once that is bound
  (`call_loaded`, `call_goes`). Before that, the slot has its first value (`pending_word`), and the entry leads to
  the loader's code with the module and the number of the function on the stack (`first_call`).
- Only the slots of late functions ever change (`View.settled`), so the RELRO range does not (`relro_stable`).
- Two files that compare equal to one plan have the same value for each reference (`same_memory`), each with
  its own layout, load address and order of calls. This assumes that both loads choose the same definitions (`Agree`).

What the loader's own code does and the program's writes are not part of this model.

**Symbol search.** `SystemLinkRunMain loads FILE --with=LIBRARY... ARGUMENT...` compares a file with our link of
the same command, both loaded with these libraries. [If it passes](../verification/SystemLinkScope.lean), each
reference to a name that only a library defines holds the same address in both (`SameLoads.same_address`), if the loader uses the
breadth-first search (`View.Loader.Follows`). Either both files search themselves first or neither does (`same_priority`).

**Names and versions.** `SystemLinkRunMain names ARGUMENT...` reads our own output with
the reader of the search theorems. [It shows](../verification/SystemLinkNames.lean) that:

- each import asks for its version and names its library (`import_version`)
- each definition can be found, with its version, visibility and binding (`export_version`, `export_binding`)
- a protected definition always binds to itself (`protected_binding`), and no relocation looks up one that
  `-Bsymbolic` has bound (`public_local`)
- the version records are those of the version script (`versions`), and `name@` is hidden without a version (`hidden_global`).

The same command checks what the [dynamic section](../verification/SystemLinkDirectory.lean) tells the loader:

- which functions run at startup and exit, and in which order (`Directory.callbacks`). Each word of their arrays holds
  the address of its function (`function_loaded`).
- where the loader looks for libraries, with DT_RUNPATH or DT_RPATH (`directories`)
- that each hash table finds the defined rows of a name and no others (`Directory.lookup`), and that the packed table
  describes exactly the packed relocations (`packed`)
- that a weak name reads as zero if no module defines it (`Names.weak_zero`)
- the GNU properties of the file (`noted`), merged as GNU ld does: the largest stack request (`stack_request`), markers that one
  file sets for all (`marker_kept`), and those that every file must have (`used_everywhere`, `feature_shared`). LLD and Bald keep only the last kind.

**Two programs with the same libraries.** `SystemLinkRunMain both FILE --with=LIBRARY... ARGUMENT...` compares a program with our link of the same
command. With `--libc`, libc stays outside of the model, so this also covers ordinary C programs. [Then](../verification/SystemLinkBoth.lean):

- the loader finds the same library definition for each reference in both (`Both.same_lookup`)
- both hold copies of the same variables, with the same bytes at the start (`Both.same_copy`)
- both run the same functions at startup and exit, in the same order (`SameStart.same_functions`, `same_routines`)
- with `--resolvers=LIMIT`, both run the same resolvers and get the same functions (`SameResolvers`). Each linker
  sorts relocations in its own way, so the order can differ.

**Two programs with libraries of their own.** `SystemLinkRunMain programs FILE --with=OURS... --against=THEIRS... ARGUMENT...` compares a program
and all of its libraries with our link of the same command, where the other linker may have made its libraries too. A library that is not
named belongs to the system. [Then](../verification/SystemLinkPrograms.lean) both load libraries of the same names in the same order, and:
- each import of the program or of a library finds the same definition (`same_import`, `library_imports`);
- imported and copied variables have the same contents, in each new thread too (`same_bytes`, `same_copy`, `same_thread`);
- the libraries run the same functions at startup and exit, and their array words lead to them (`library_callbacks`, `library_routines`, `library_words`);
- their GNU properties and thread-local variables of their own are the same (`library_properties`, `library_threads`).

This does not compare the code of the libraries. Compare each of them with its own command for that.

**Unwinding out of the PLT.** GNU ld and Bald describe their PLT to unwinders. LLD and our linker don't. `SystemLinkRunMain plt FILE ARGUMENT...` checks
these records in another linker's file. [Then](../verification/SystemLinkPltFrames.lean) an unwinder that stops at any instruction of the PLT finds the
caller, before and after the entry has pushed its number (`late_caller`, `first_caller`, `plain_caller`).

**Libraries of thread-local variables.** `SystemLinkRunMain supply FILE ARGUMENT...` compares a shared object with our link of the same command. [If it
passes](../verification/SystemLinkTlsProvider.lean), both have the same template, and each exported variable has the same offset, first bytes and storage
of its own, without any program that uses it (`SameSupply.same_variable`).

**Copied variables.** `SystemLinkRunMain copies --with=LIBRARY... ARGUMENT...` checks the variables of libraries that a program holds
a copy of. [Each copy](../verification/SystemLinkCopy.lean) starts with the relocated bytes of the library (`Copied.loaded`), every module finds it under
all names of the variable (`aliases`), and different variables do not overlap (`disjoint`).

**Names left to the program.** A shared object can use names that no input defines. `SystemLinkRunMain opens --host=FILE ARGUMENT...`
reads our output together with a program that opens it. [Each such name](../verification/SystemLinkHost.lean) is then found in the program or
a library that it starts with, has the right type, and gives every reference its address (`Opened.binding`). Without `--host`,
the names are plain requests without a version (`Opened.obligation`). With `--indirect`, any of the files can
have indirect functions (`OpenedIndirect.binding`).

**Indirect functions.** `SystemLinkRunMain resolves LIMIT --with=LIBRARY... ARGUMENT...` reads our output with its libraries and
[runs each resolver](../verification/LinkReferenceDynamicResolverExecution.lean) from the bytes of the files. [Then](../verification/SystemLinkResolver.lean):

- the slot of each PLT entry holds what its resolver returned, in the state that the earlier ones left, and
  later calls do not change it (`Ran.slot`). The same holds for functions of a library (`Ran.named`).
- no resolver runs before the file's plain data has been relocated (`Ran.ordered`)
- other modules find an indirect function with its resolver and size (`Ran.published`).

**Programs that run the same way.** [`SystemLinkRunMain`](../verification/SystemLinkRunMain.lean) takes an exit
status, the file of another linker, the libraries of both programs (`--with=` for ours) and the linker command:

```sh
SystemLinkRunMain 42 other/app --with=own/lib.so --against=other/lib.so -pie start.o own/lib.so
```

It compares the file with the plan, then [interprets](../verification/LinkReferenceDynamicChainStep.lean) both programs,
with constructors, calls into libraries, loads and stores. `SameRun` then has these results, for every
choice of which functions have been bound:

- Each reference of the program and of its libraries finds the same definition in both by the loader's
  breadth-first search, and its word holds that address (`SameRun.found`).
- Both make the same calls, loads and stores and stop with the same status (`SameRun.exits`), and neither can
  do anything else (`SameRun.unique`).
- Each byte with a public name has the same value in both when the program starts (`SameRun.startup`) and
  when it stops (`SameRun.final`).

This covers freestanding programs with integer code whose own code is in one section. The interpreter
rejects anything else. It takes the place of the code and the symbol that each call or load needs from the comparison.
With `--leaf`, all calls must be to functions that call nothing. `SameCalls` then says that each call reaches
a function of the same module, name, version and code.
[The test](../verification/system_link_run.py) uses files from all four linkers.

**Instructions that use the GOT.** `SystemLinkRunMain operands FILE ARGUMENT...` looks at each such instruction of the inputs in the file of
another linker. [Either it is still there](../verification/SystemLinkOperands.lean) and takes the address that the loader finds for its symbol
(`Kept.loaded`), or it is a `lea` with the same address (`Direct.loaded`). A conditional move keeps its condition (`Kept.moves`).
A call, or a comparison with the address in the instruction, is counted but not followed.

**First use of thread-local storage.** A thread's first access through a pair in the GOT or a descriptor
[makes a block](../verification/SystemLinkTlsFirst.lean) with the bytes of the library's file (`first_dynamic`). If GNU ld lets old loaders fill in
descriptors late, [its code](../verification/SystemLinkDescriptorStub.lean) passes them the second word of the GOT and changes no register
(`DescriptorStub.enters`). `SystemLinkRunMain plt` checks this code together with the unwind records of the PLT.

**Unwinding.** [`SystemLinkUnwindMain`](../verification/SystemLinkUnwindMain.lean) takes a file of another linker and
the linker command, compares the file with the plan and then looks for the unwind information of the inputs, both there and
in our own link:

```sh
SystemLinkUnwindMain other/app -pie start.o code.o -lstdc++ -lgcc_s -lc
```

[The input reader](../verification/SystemLinkUnwindInput.lean) lists every frame description, exception table and
[class descriptor](../verification/SystemLinkClasses.lean) of the plan by its place in the inputs, without addresses.
[The check](../verification/SystemLinkUnwindFile.lean) finds each of them in the file for the functions that both have. `SameUnwind` then
has these results, at any load address and after any first calls:

- Stopped at any instruction of a function, the unwinder finds its record in both files, and both records give the same rule for the
  caller's registers. For each thrown C++ type both find the same handler, landing pad or cleanup, and in each phase of a
  panic Rust's routine gives the same reply (`SameUnwind.stops`).
- Both records lead to the same personality routine and the same types, by the address that each loader has for them
  (`SameUnwind.handlers`). A type of the C++ library is the one with the name, library and version of the inputs (`pickedImport`).
- The classes and the conversions between them are the same (`SameUnwind.conversions`). The descriptors in memory lead from
  the thrown object to the base that the handler receives, also through virtual bases (`pickedClass`).
- Every other row of the search table is for a function of some input, with its bytes and its instructions, or for code that the
  linker made for calls to other modules (`retainedHelper`).

`Meets` states what this assumes of the loader. For classes of a library, it also assumes that no other module replaces them (`Chosen`).
The programs have to be built for position-independent code, as `g++`, `clang++` and `rustc` do by default. A table of another
language, such as C's cleanups, is compared but not decoded, and the command says how many there are. A class
whose base is in a library stays out of the graph. [The test](../verification/system_link_unwind.py) uses C++ and Rust
programs and libraries from GNU ld, LLD, Bald and the Lean linker, and refuses damaged copies.

These choices are inputs to the theorem, not conclusions. Tests cover
them by comparing programs with the other linkers:

- which archive members and as-needed libraries enter the link, and which
  of several definitions wins
- which sections `--gc-sections` removes
- which names a version script or dynamic list matches
- what the program does with the machine code of PLT entries

### Which inputs it has

These results start at the command line and hold for every image that `prepare` returns.
[`settleNames_exact`](../verification/SystemLinkPrepareProofs.lean) covers files and names,
[`prepare_sections`](../verification/SystemLinkPrepareProofs.lean) sections, and
[`SystemLinkChosenProofs`](../verification/SystemLinkChosenProofs.lean) what follows for the finished file.

- **Files.** Each file of the link had a reason when it was read ([`Reason`](../verification/SystemLinkSelectProofs.lean)).
  An archive member supplies a name that is still missing. A library has a new SONAME, and is either wanted in any case
  or supplies a missing name. The search follows GNU ld's order (`Settles`) or
  [LLD's](../verification/SystemLinkLazyProofs.lean) (`Rules`), and both leave no choice. When GNU ld's search leaves
  a group, nothing in it is wanted any more.
- **Archives.** Candidates are [the ELF members of the archive](../verification/SystemLinkArchiveProofs.lean), in its order.
  Their bytes are those of the member, also in thin and nested archives.
- **Libraries.** DT_NEEDED lists the chosen libraries in [the order of the command line](../verification/SystemLinkSelectProofs.lean), without
  repetition (`needed_chosen`, `arrange_sorted`), even if only a later pass over a group needs one. Bald's loop over the libraries
  [keeps the same ones](../verification/SystemLinkRetentionProofs.lean) if it gets the same use bits.
  In LLD's order, collecting sections also drops a library that the command names only with --as-needed, unless
  [a section that stays needs one of its names](../verification/SystemLinkPrepareProofs.lean) (`Remains`).
- **Definitions.** [The best definition owns a name](../verification/SystemLinkWinnerProofs.lean): first a script's, then a strong one, then
  tentative storage, a weak one and a library's. Among equals the first file wins. The exception is a library's strong variable with an
  initial value, which takes the place of tentative storage unless that is hidden. A name that neither a script nor an object defines comes from
  [the first loaded library that has it](../verification/SystemLinkProviderProofs.lean), whatever kind of definition that is.
- **Tentative definitions.** Their storage has the greatest size and alignment that any object asks for, and holds zeros at the
  start (`common_loaded`). It also grows to the size of a library's variable that has only zeros, and for LLD of any definition in a library.
  In GNU ld's order, a weak variable of an earlier library takes its place if a section that stays [needs a copy](claim-stages.md#selection) of it (`Fate.Lends`).
- **Sections.** Collection keeps [exactly the sections that are needed](../verification/SystemLinkLiveProofs.lean) (`Kept`), unchanged and in
  input order. The unwind records of a function stay exactly if its code does, and
  [keep their bytes and order](../verification/SystemLinkFrameProofs.lean).
- **Weak imports.** An import is weak in the file exactly if no object needs it (`import_binding`). If the loader finds nothing for it,
  its GOT entry is zero ([`Names.weak_zero`](../verification/SystemLinkDirectory.lean)).
- **Exports.** The file defines its exports and copies of library data, and nothing else. A program publishes exactly
  what an option asks for and the definitions whose names a library knows (`exported_program`). In GNU mode it does not count if each library only has a function of the name and the program data, or the other way around.
  [`program_around`](../verification/SystemLinkAroundProofs.lean) says [which libraries count](#libraries-behind-others).
- **Open names of libraries.** Each strong name that a library leaves undefined has a definition, if its dependencies are at hand
  ([`complete_exact`](../verification/SystemLinkBehindProofs.lean)).

### Libraries behind others

A program also loads the libraries that its libraries need. The two linkers treat them differently, and
`--flavor` decides:

- **GNU ld** follows DT_NEEDED to files that the command does not name, or that `--as-needed` drops. What it finds can define
  names that other libraries leave open, and the program exports its own definitions of any name that they mention.
  With `--allow-shlib-undefined` or for a shared object, it does not look for them.
- **LLD** never looks for other files. But every library of the command counts for both purposes, even one that `--as-needed` drops.

Neither linker adds such a library to DT_NEEDED or takes a definition from it for an object. In LLD's mode, a weak reference to a name of
a library that `--as-needed` drops stays null, even if a later library has the name.

[The search](../verification/LinkReferenceNeeded.lean) goes through the directories of `-rpath-link`, `-rpath` and the DT_RUNPATH or
DT_RPATH of the library that needs the other one, then through the usual directories. `-L` does not count. A file that is no library for
this machine is passed over. [`libraries_exact`](../verification/LinkReferenceNeededProofs.lean) proves that each library found
is in the first usable file for its name, and that no file has the names that stay open.

A name with a version only matches that version, for a library as for an object: if a library asks for `x@V`, the
program's plain `x` neither satisfies it nor is exported for it. For GNU ld a definition `x@@V` answers to
both `x` and `x@V`. For LLD, an archive lists it only as `x`, the program exports it only if a library knows `x`,
and the export has no version unless a version script defines it.

[The test](../verification/link_dynamic_behind.py) compares programs with those of GNU ld and LLD. It covers chains
of libraries, search paths, and 360 combinations of a library that asks for a version and a program that defines the name.

Differences from GNU ld:

- It also reads `/etc/ld.so.conf`, LD_LIBRARY_PATH and LD_RUN_PATH.
- If it does not find a library, it warns and then refuses the program if a name is still open. We don't check a library
  with a missing dependency, as in LLD.
- It avoids a library whose own dependencies have another version than those of the link, if there is another file.
- To find `x@@V` in an archive, it looks for `x@V` first and stops if a library has that one. It then refuses the
  program although the member defines `x`, and we link it.

### Where each relocation comes from

Nothing in the output is without a cause:

- [Each GOT entry, PLT entry, copy and dynamic relocation](../verification/SystemLinkOrigin.lean) of a plan has a relocation of an input
  section that asks for it (`Plan.Traced.cause`), or it is for an indirect function that the file exports. The loader finds no other relocation
  in the finished file (`request_caused`). This holds for every machine.
- For a dynamic x86-64 link without code folding, [that section is one of an input object](../verification/SystemLinkOriginFiles.lean), and the
  relocation has only moved together with an unwind record or an old table of constructors.
- [The object](../verification/LinkReferenceSystemOrigin.lean) is a file that the command read, or a member of an archive, and the relocation is
  a row of a relocation table in its bytes (`uses_disk`).

In the file of another linker, the loader also writes in an input section only where a relocation of that section is
([`write_listed`](../verification/SystemLinkOriginBoth.lean)), and looks up only names that a relocation of the inputs asks for, with the same
library and version (`OnlyAsked`).

[`LinkReferenceSystemGraphMain`](../verification/LinkReferenceSystemGraphMain.lean) checks this for a program and all its libraries. It takes a
JSON list of the recorded commands with the files that they read, providers first, and links each command itself with its own earlier outputs
and once more with those of the other linker. Both lead to the same choice of libraries, the programs load alike, and no library may come
from outside the list:

```sh
python3 verification/system_link_graph.py "$LEAN_PATH/LinkReferenceSystemGraphMain" --linker target/debug/bald-elf
```

## Comparing other linkers

`LinkReferenceCompare FILE ARGUMENT...` checks whether an x86-64 file from
another linker means the same as our own link of the same command. `FILE` comes
first, then the linker arguments. It writes nothing. There are no profiles, so
it takes the commands of `gcc` and `clang` unchanged. For a file from LLD, or from Bald in LLD's mode, put
`--flavor=ld.lld` first if the link has archives or uses `--gc-sections`. LLD can choose other members, and another order.
[Another checker](link-debug-check.md) compares debug information, symbols and the build ID.
The exit status is 0 for a right file, 1 for a wrong one, and 2 without an answer, for example because of an option that
we do not support. `scripts/build-link-checkers.sh DIRECTORY` builds this program and the one for [recorded links](link-capture.md).

`LinkReferenceCompare --each FILE... -- ARGUMENT...` compares several files with one plan, and prints
a line for each: `same` or `refused`, then the description or the error. Planning takes most of the
time, so a test with many damaged copies of one file should use this, through `refuse_copies` or
`verdicts` in [the helpers](../verification/link_reference_tools.py). They also give it the good file, which it must accept.

[The comparison](../verification/SystemLinkCompare.lean) plans the link and
reads the other file as the loader does. It works on files without section
headers. It finds input sections by following the file from its exports, entry
point and initializers through every reference. Each section may be anywhere,
but must have one address, its alignment and access, and its input bytes
outside relocated fields. Each reference must reach

- the same offset in the same input section, or an equal merged constant, or
- a GOT word, pointer or PLT entry that the loader fills with the same name,
  library and version.

With `--eh-frame-hdr`, each compared function must also have its frame record in the
search table. Its exception table and personality routine are references like any
others. Records that a linker makes for its PLT must describe the code there.

Constructors, and tables between `__start_` and `__stop_`, must have the order of our link. With `--flavor=ld.lld` they can also
have [Bald's order of archive members](../verification/SystemLinkCompareOrder.lean), which [differs from LLD's](output-order-policy.md#requirements).
LLD and Bald join sections of one name even if only some are writable, and so does the comparison there.
A file must have one of the two orders throughout. The pieces of a table with `SHF_LINK_ORDER` instead have the order in which
the file has the sections that they belong to. The command compares with Bald's only after LLD's has failed, and then reports both errors.

Without a script our layout does not follow `-Ttext`, `-Tdata`, `-Tbss` and `--section-start` [here](../verification/SystemLinkCompareStarts.lean).
The section headers must give the section that address, and it must hold the input sections that were compared.
Without section headers the answer is `unsupported`. If nothing defines the entry symbol, a file from GNU ld must start at its first code.

For `R_X86_64_SIZE32` and `SIZE64`, a static field must hold the selected symbol's size plus the addend
in four or eight bytes. No loader write may touch it. A dynamic field needs a writable site and a RELA
entry of the same type, symbol name, version and full addend. The initial bytes there are immaterial.
[`size32_loaded`](../verification/SystemLinkLoaded.lean) gives the low 32 bits of the size chosen by the loader
plus the addend. The comparison does not predict which definition interposition will select.
The reference linker still refuses a shared link that needs a size at run time.

On x86-64 the comparison reads RELA and packed RELR. An additional `DT_REL` table can only be inert.
It needs all three tags, a mapped range, `DT_RELENT = 16`, a whole number of records (possibly zero),
zero `r_info` in each, and absent or zero `DT_RELCOUNT`. Active entries and nonzero counts give
`unsupported`. Incomplete, duplicate, malformed or unmapped tables fail validation. A nonempty PLT
table must use RELA. The whole-link claim and the short specification still exclude REL tags.
The implicit addends on i386 and ARM and the handling of input object sections are separate.

A thread-local access is compared by the address that it computes. A linker can
keep its instructions, load the offset from the GOT instead, or put the offset
in the code. Only the replacements that the ABI and known linkers use are
accepted, together with the call that belongs to them. Module numbers, offsets
and descriptors that the loader stores must be for the same symbol. The output says how many accesses it followed to
their entry or offset. The theorems about code cover only these.

A PLT entry may use its own slot or a shared GOT word. If the slot is bound
lazily, its first value must lead to the loader with that slot's relocation.
GNU ld's code for lazy descriptors, which older versions of glibc use, is checked
in the same way.
Loads, calls and arithmetic through the GOT may have been relaxed, with the same registers.
An exported indirect function may have the address of its PLT entry, or be left to the loader. Code that counts
from the start of the GOT, as the medium and large code models do, has to find that start first.
A variable copied from a library needs a copy relocation of the library's size and version, and each name that the
file exports for it must have the address of the copy. The libraries,
name, search paths, interpreter, symbolic binding, time of binding, loader flags such as
NODELETE, and processor features must agree.
Each export must have its type, binding, visibility, size and version, and the loader must find
it in every hash table. The program must export every name that the library has for a copied variable,
or the library would keep using its own copy. Weak names can be missing, as GNU ld leaves out those that the program
does not use. If the library uses such a name itself, the comparison misses that. Its size can also be that of a jump left by a [moved function](#moved-functions). `_init` and `_fini` must have the same pieces in the same order.

What the program can write after startup must stay writable. If the command has `-z relro` and no script, or the
file has any protection, the rest must become read-only: sections such as `.data.rel.ro`, the
dynamic section, and GOT words other than those of lazy calls. With `-z norelro` nothing may.

The loader may only write the relocated fields of a section, and no two sections
may overlap. This matters for private storage, whose place is known only from
the references under test.

**Folded functions.** The plan never folds, so that it covers any choice that another
linker makes. With `--icf`, sections that nothing writes after relocation may
share an address if both are equal to the bytes there. At most one of them may have an
address that the program can compare: with `safe` that is any symbol in Clang's
address-significance table, any symbol of an object without one, and any export.
With `all` it is only data and the names after `--keep-unique`.

**Sections that nothing refers to.** A section that no reference leads to cannot
change what the program does, so its absence is not an error. The output lists such
sections. Other programs may look for some, and the user can ask for others. Notes, sections
with `SHF_GNU_RETAIN` and names after `-u` therefore have to be in the file. They are found by
their contents, outside all other sections, and notes in a note segment.
`__start_` and `__stop_` names lead to all input sections between them. `_end` and similar names must
lie on the right side of every compared section.

The theorems say what a successful comparison means:

- `same_value`: a reference has the same value as our own pointer or GOT entry
  for the symbol, whatever the loader chooses, as long as both loads find one
  definition for one name, library and version.
- `same_reference`: two files that both compare equal to one plan agree in each
  reference, including the module and offsets of thread-local ones.
- `found_finds` and `equivalent`: each thread-local access computes the address of its variable, and two files that compare
  equal to one plan use [the same variable](link-tls.md#the-same-results-without-a-profile).
- `loaded_byte`: the other bytes of a section are the input bytes in memory
  too, whichever functions have been bound.
- `sections_apart`: compared sections do not share memory, apart from folded ones.
- `required_found`: each section that has to be kept was compared.
- `moved_function`: a call to the old address of a moved function reaches the
  function, with registers and memory unchanged.
- `one_address`: everything that needs the address of a function gets the same one.
- `frame_found`: an unwinder stopped anywhere in a function finds the function's
  frame record. The record has the input's bytes outside relocated fields, or
  the same instructions if GNU ld trimmed its padding.

A missing optional function has to be a null pointer, also in a file that can be anywhere.

An error that starts with `unsupported` means that the comparison has no rule for something, so
the file can still be right. [Recorded links](link-capture.md) are compared in the same way.

To compare a program together with its libraries, compare each file with its own
command. Each then asks for and defines the same names and versions, so the loader makes the same choices in
the whole group. [This test](../verification/link_dynamic_scope.py) does so for a library that two others use,
and [this one](../verification/link_dynamic_mixed_publication.py) for copies and IFUNCs.

Not compared:

- Which kinds of hash table there are, as long as each one is right.
- Other sections that nothing leads to, and their frame records. Rust's `.rustc` is the exception, because the
  compiler reads the metadata of a library there.
- Which of two equal pieces of code a call leads to, unless something else shows where they are.
- What says how a file was made: section headers and symbols, which [another checker](link-debug-check.md) reads, and
  relaxation or protection that the options turn off.
- Imports that no relocation asks for, such as `__tls_get_addr` after all its calls are relaxed.
- Bytes that never run, such as the padding of a PLT entry, padding between
  variables, and words that the loader overwrites.
- GNU properties other than processor features. At most, a loader refuses a file because of them.
- Other machines, except for [static files](#static-files-of-other-machines), and LLD's conversion of `.ctors`.
- The order of sections that `--symbol-ordering-file`, or `--shuffle-sections` in the other linker, changes.

[The test](../verification/system_link_compare.py) compares GNU ld, LLD and Bald
on the programs of `system_link.py`, on shared libraries, and on every model of
thread-local access from GCC and Clang. It also takes a Rust release program and folded
functions. It then damages
calls, code, slots, relocations, permissions, search paths, unwind tables,
retained sections and thread-local requests, and
expects each to be rejected.

[Another test](../verification/system_link_compare_contract.py) covers what the [removed Rust validator](translation-validation.md) promised for
executables and shared libraries: symbol versions, export lists,
copy relocations, IFUNCs, `--wrap`, weak hooks, common symbols, `-Bsymbolic`, the medium and large code
models, XRay, an object with 66,000 sections, and C++ and Rust libraries. It changes one bit at a time in the symbols, versions and
relocations of these files, and expects each change that a loader can notice to be rejected.

The flavor also decides whether garbage collection keeps a section that describes another one, such as
XRay's maps, only because the program names the section's start. GNU ld keeps it. LLD and Bald keep
only the parts that describe live code.

With `--shuffle-sections`, the comparison looks for an order in which the pieces fill the
section between `__start_` and `__stop_` symbols.

The time grows with the size of the program. In small links most of it goes into our own
plan of the link. In [a large one](lean-comparison-speed.md#names-in-hash-tables) the comparison itself takes about as long. On four cores of a cloud machine, one comparison took:

| Program | References | Time | Memory |
| --- | --- | --- | --- |
| Rust hello world | 7 thousand | 0.4 s | 90 MB |
| Ninja 1.12.1, C++ release | 9 thousand | 1 s | 80 MB |
| ripgrep 14.1.1, release | 99 thousand | 3 s | 270 MB |
| ripgrep 14.1.1, debug | 209 thousand | 7 s | 400 MB |
| Bald, development build | 4.4 million | 117 s | 7.0 GB |

Larger ones are among [the seven Mold workloads](translation-validation.md#the-seven-mold-workloads).

### Static files

No loader reads a static executable, so there are no exports, tags or symbol names
to start from. The comparison follows the entry point. [The startup code](../verification/SystemLinkCompareStatic.lean)
leads to everything else through symbols, and each has to be right:

- `__init_array_start` and its relatives must bound all pieces of the array, in the order of the plan.
  Without an array, both ends must be equal.
- `__rela_iplt_start` and `__rela_iplt_end` must bound the IRELATIVE relocations. Words are read as
  these relocations leave them.
- All pieces of `.init` and `.fini` must follow each other, as in dynamic files.
- `crtbeginT.o` registers `.eh_frame` from its own place on. Records of later input files may not lie before it.
  No two records may describe the same code, and a zero word has to end them.
- A missing optional symbol must be a null pointer.

The last three need places in the file before there is a reference to follow. The section
headers suggest them, so a static file needs its headers. A wrong header only causes a rejection.

An unwinder searches the registered records first. If a moved function has left an empty record at the same address,
this search can fail. It then uses `.eh_frame_hdr`, which Bald adds to such files, so
the comparison does too.

`LinkReferenceCompare` also takes static PIEs, and freestanding programs that `--audit` accepts.
[The test](../verification/system_link_compare_static.py) links C and C++ programs with IFUNCs,
constructors, thread-local storage and exceptions. It damages each of the tables above, and
compares files with inputs that have lost a constructor or an IFUNC.
[Another test](../verification/system_link_compare_damage.py) has the damaged files of the removed Rust validator, for
glibc, musl, C++, exceptions, script searches and placement scripts. It also compares the static programs of `system_link.py`.

The order of archive members decides the order of constructors, and LLD's differs from GNU ld's.
Add `--flavor=ld.lld` to compare a file from LLD, or from Bald, which follows LLD.
LLD keeps the loader that `musl-gcc -static` names, and the program then crashes. Such a
file is rejected. Pass `-Wl,--no-dynamic-linker`.

### Names of a placement script

[Names that a script defines](../verification/SystemLinkCompareScript.lean) may have other addresses than
in our link, but must say the same about the input sections. Each must be next to the same section or data statement,
with every compared section on the same side of it. Two names must have the same sections between them, at the
same distances. If functions have moved, code does not count. A name that is not an address must have our value.

### Program headers

The kernel and startup code read these. Each header must have one place in memory and in the file,
and the stack must be executable if ours is, as GNU ld makes it for an object that asks. If an object has no
`.note.GNU-stack`, GNU ld can also make it executable or leave out `PT_GNU_STACK`. The whole pages in `PT_GNU_RELRO` must be
writable memory, without any section that has to stay writable.

### Leftovers

Nothing in the inputs leads to what an old link may have left in a file, so
[these checks](../verification/SystemLinkCompareStale.lean) start from the file:

- It may export only names and versions that our link exports, and the untyped symbols and version names that GNU ld adds.
  It may define only versions that the version script or an input has.
- A name or version that it asks for must be one of ours, weak, or defined by a library of the
  command. An unused request for a library function does no harm while the library has it.
- The loader calls the resolver of each IFUNC relocation, so each must be one of the inputs.
- All of a section between `__start_` and `__stop_` symbols must be there, and nothing else.
- Compared sections must be on the right side of `_etext`, `_edata`, `__bss_start` and `_end`. If the file only exports
  these names, they must not cut through a variable.
- GCC's startup files walk `.tm_clone_table`, `.ctors` and `.dtors`, so these have all pieces at the distances of our link.

### Moved functions

When an incremental link gives a function a new place, it leaves a jump at the old
address for calls. Pointers, GOT slots and the dynamic symbol are changed to the new one.
[The comparison](../verification/SystemLinkCompareMoved.lean) needs only the current
inputs for this, not the earlier links:

- A reference to code may lead to `jmp` or `endbr64; jmp` instead, if nothing can write to
  these bytes. The section is then compared where the jump leads. A chain of
  jumps is refused, as Bald always updates the old one.
- Everything that takes the address of a function must get the same one, old or new. Calls
  may go to either.
- The jump may not overlap a compared section or another jump. If a frame record covers it, that must
  describe a function entry, or be the function's old one, which starts at the old address and changes
  nothing before the end of the jump. Bald leaves that where an unchanged file's copy of an inline function gives way.
- With indirect branch tracking, an old address that is taken needs ENDBR64. A PLT
  entry needs it only if its address is taken, since Bald adds entries without it for direct calls.

If the function itself starts with a jump, its unwind record or the bytes around it
tell the two apart.

The offsets in a `switch` table do not count as addresses. An entry holds the target plus its own
distance from the start of the table, and that sum can be the start of the next function by chance. If it names
the section and not a symbol, nothing tells it from a pointer.

Retired code and unwind records need no evidence. Every reference is followed, so
nothing leads to old code, and `frame_found` holds for each compared function
whatever else the search table lists. `dladdr` and backtraces can name a moved
function differently, which is not compared.

[The test](../verification/system_link_compare_moved.py) edits static and dynamic programs and libraries through Bald, and
compares each file with the current and neighboring versions of the inputs. It also damages the
jumps and an old frame record, changes one of two equal pointers, and compares files from all four linkers with inputs that have lost an
export, a library function, a resolver or a table entry.

### Random histories

[`check-relinked-elf.py`](../scripts/check-relinked-elf.py) lets the relink fuzzer use the comparison
for [long random histories](../scripts/README.md#relink-fuzzing). It also compares the file
from before each edit. If that prints something else than the current one, it has to be rejected.

`--shuffle-sections` leaves the order of the pieces of a table open. An older file with another
order prints something else and can still be right, so nothing is demanded of it in such links.
`-z start-stop-gc` with `--gc-sections` is not checked.

On 2026-12-23, 1,084 histories of 40 edits each ran on static, PIE and shared programs in the modes of
GNU ld and LLD, with and without `--incremental`, and on probed programs with it. All links were accepted,
and 14,860 older files were rejected, each for a difference and none as unsupported. Two histories first failed because
the script demanded a rejection with `--shuffle-sections`, and pass without that demand. No bug in Bald was found. Shorter
runs before had found a false rejection of `switch` tables, which the test above now covers.

### Static files of other machines

For i386, ARM and the other machines `LinkReferenceCompare` takes static programs
without thread-local storage, records in `.eh_frame` or tables of addresses, such as freestanding
ones. All that a linker chooses for them is the place of each section.
[The comparison](../verification/SystemLinkComparePlain.lean) puts our own plan at the addresses
of the file and applies [the audit of our own output](#what-a-successful-link-means). So the same
facts hold for the other linker's file: each section has its input bytes and access,
and each field the value of its ABI formula. Symbols and references only suggest
where a section is.

It also requires that each named symbol of the inputs has its value, size and type, and that there
are no others. The unwind table of ARM must mean the same for every address, so
linkers may join equal entries. Constants that another linker has merged, veneers and
sections that nothing leads to are `unsupported`. Padding, `.ARM.attributes` and
unused program headers are not checked, as they change nothing for the program.

[The test](../verification/system_link_compare_plain.py) compares files of GNU ld, LLD, Bald and the Lean linker for i386,
and for all eight combinations of ARM and Thumb code in three objects. It changes each byte of
the headers, code, data and symbols that matters, and expects a rejection. It also compares files
that Bald has patched.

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

`System.takes` in [LinkReferenceSystem](../verification/LinkReferenceSystem.lean)
sends each static x86-64 link here, unless it has a [placement script](#placement-scripts), relocatable output or an option that only the
[other static stages](link-reference.md#from-inputs-to-output) know. For other processors and scripts, `System.suits` decides: a link comes here if one of
its inputs, or a member of an archive, defines an indirect function or has general unwind records or weak TLS references, or if the
other stages cannot read the script. `LinkReferenceMain` uses the other stages for all links that they know.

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

## Placement scripts

`-T` works for every kind of output. GNU ld's default scripts, as printed by
`ld.bfd --verbose`, link programs and shared objects in CI, and so does
the UEFI script of gnu-efi. A script can use `PHDRS`, `MEMORY`, `AT`, `INSERT`,
`PROVIDE`, `ONLY_IF_RO`, the `DATA_SEGMENT_*` functions and data statements.
Expressions, selectors and memory banks have the same readers as in the
[static stages](link-reference.md#script-placement).

A freestanding static executable stays with those static stages if they can
read its script. Everything else comes here. `freestanding` in
[LinkReferenceSystemScript](../verification/LinkReferenceSystemScript.lean) decides.

### How a script runs

[SystemLinkScriptSelect](../verification/SystemLinkScriptSelect.lean) gives
each input section to the first description that matches it. Sections
that the linker makes have the names that GNU ld uses, such as `.got`
or `.rela.iplt`. An unnamed one goes next to a similar one.

[SystemLinkScript](../verification/SystemLinkScript.lean) then carries out the
statements from the start. An expression can read a symbol, size or address that
comes later, so it repeats the run with the results of the last one until
they stay the same. `Final.Holds` says that a run on the finished layout
gives this layout again and that no statement fails. It follows that

- each `ASSERT` between sections held where it stands (`asserted`),
- each symbol got the value of its expression (`assigned`), and relocations
  use the final value (`script_symbol`),
- each section is at its load address in the physical addresses of the
  segments (`load_exact`), and
- data statements and fill patterns are in the file (`literal_exact`).

[SystemLinkSegments](../verification/SystemLinkSegments.lean) makes the
program headers, from `PHDRS` or by GNU ld's rules. Which description
takes a section is an input to the theorems. Tests compare it.

As in GNU ld:

- A script without ENTRY starts the program at `start`, or at the first code if there is no such name. GNU ld's own script names `_start`, also if INSERT adds to it.
- Zero-filled thread-local storage takes no memory, but its alignment moves the location counter, as in GNU ld.

### Differences from GNU ld

- The RELRO part of a default script ends at a page boundary, so the loader can
  protect all of it. GNU ld also puts the first words of `.got.plt` inside.
- In a PIE, `end + 4` is still an address and moves with the program. GNU ld
  makes it absolute outside of a section. `ABSOLUTE(...)` does not
  move. GNU ld adds the load address to a GOT entry for an absolute symbol.
- Zero-filled memory joins the segment before it even if its load address
  differs. GNU ld starts a segment on the same page, and then Linux clears
  the data there.
- `NOLOAD` takes a section with contents only if they are zero.
- `.dynsym` and `.dynstr` need output sections of their own, because other
  linkers find the symbols by section header.
- `OVERLAY` is an error. Members share addresses, and a loader would map
  them over each other.

### Addresses on the command line

`-Ttext`, `-Tdata`, `-Tbss` and `--section-start` set the address of an output section. They replace the address in the
script. A link without a script uses [our own default script](../verification/LinkReferenceSystemScript.lean) then, in the
order of GNU ld's. So the sections behind the chosen one follow it, up to the next chosen one, and the names in the script get
values that fit. As in GNU ld:

- A section that the script does not name goes behind all others if it has an address of its own. No other section follows it, so
  a reset vector at the top of memory does not take the data with it.
- A name that no section has is ignored, and the last address for a name counts. In LLD's mode `-Ttext` wins over
  `--section-start=.text`, whichever comes last, as in LLD.
- Overlapping sections are an error. Sections with different permissions on one page share a segment, which has all of them.
- If the script reads `SIZEOF_HEADERS`, as the default one does, the headers are loaded. If no section is left on their page, they get
  the page in front of the first section. Below address zero there is none, so `-Ttext=0` leaves them out.
- Segments are in the order of their addresses, also for scripts that go down.

Other differences only move things. We start a section at the first address that suits its contents, as LLD does, and GNU ld
at the given address, with padding. LLD places the sections without an address behind those with one, and its headers stay at the image
base. We use the order of GNU ld in both modes. LLD 22 refuses an address below the image base, which is 0x200000 by default. LLD 18, Bald and we
take it. GNU ld refuses to move `.tdata` away from `.tbss`, and we don't.

### Without pages

`-n` (`--nmagic`) and `-N` (`--omagic`) are for boot code, which no loader maps page by page. Neither loads the headers, nor protects
RELRO, and the file has no padding for pages. These links use the default script above, or that of the command.

| | `-n` | `-N` |
|---|---|---|
| Code and read-only data | One segment, not writable | One writable segment with the data |
| Data | On another page, but next in the file | Right behind |
| With a script | The sections stay where it puts them | Also, but code is writable, and sections less than a page apart share a segment |

Both search only for archives from there on, as after `-Bstatic`. In GNU ld's mode, the last of `-n`, `-N` and `--no-omagic`
counts, and in LLD's `-N` wins. `--no-omagic` does not bring libraries back.

The linkers differ in how `-n` is mapped, and we follow none of them exactly. GNU ld makes one segment that is writable and executable, although its
manual calls the text read-only. LLD makes one for each permission, on the same page, so Linux cannot start the program. Ours keep the permissions
of LLD, and the pages of GNU ld. File offsets agree with addresses modulo 4 KiB, as in Bald, so Linux starts a program even with `-Ttext`, but the
alignment in the program header is only that of the sections.

A dynamic program is an error in both modes, as in GNU ld, because its loader reads the headers. LLD writes one, and it crashes. A static glibc also reads them, so
it cannot be linked with these options here or in GNU ld.

[The test](../verification/system_link_placed.py) compares all four linkers. The theorems about a script (`asserted`, `assigned`) speak of the
script with these addresses in it. `Asks` leaves out links with these options.

### Linux

A kernel for x86-64 links with its own `vmlinux.lds` and boots. The image has
the same load segments and symbol names as GNU ld's. This was checked with Linux 6.12.123
and is not in CI, because it needs a kernel build tree and QEMU:

```sh
for c in 64BIT PRINTK TTY SERIAL_8250 SERIAL_8250_CONSOLE BLK_DEV_INITRD RD_GZIP BINFMT_ELF SMP \
         MULTIUSER FUTEX PROC_FS HYPERVISOR_GUEST PARAVIRT PVH KALLSYMS MODULES JUMP_LABEL BUG; do
    echo CONFIG_$c=y
done > ../config
make O=../build KCONFIG_ALLCONFIG=../config tinyconfig
make O=../build -j"$(nproc)" vmlinux
python3 verification/system_link_kernel.py "$LEAN_PATH/LinkReferenceLinker" --build ../build --qemu qemu-system-x86_64
```

The kernel needed three rules that programs do not. Sums in relocations wrap at 64 bits,
since its addresses are at the top of the address space. `FLAGS` in `PHDRS` can
take away access that a section asks for. And `.got.plt` is
left out of a fixed-address program that does not use it.

## Other machines

| Words | Machines |
| --- | --- |
| 64 bits, little-endian | AArch64, RISC-V, LoongArch64, PowerPC64 (ELFv2) |
| 64 bits, big-endian | s390x, SPARC V9 |
| 32 bits, little-endian | i386, x32, ARM (EABI version 5, with Thumb), SH-4 |
| 32 bits, big-endian | PowerPC (secure PLT), m68k |

All use the same stages and theorems. The machine comes from `-m`, a script or the first
input, and files for two machines never mix. A static program for the first row comes here
if it has thread-local storage, an indirect function or a C library. Others keep the
[older stages](link-arch.md), which know relaxation and overlays.

[`Relr.Elf.Format`](../verification/ElfFormat.lean) says how wide words are and which byte comes
first. Everything that reads or writes ELF takes it, and addresses count modulo 2^32 or 2^64.
Compiled code parses a literal of 2^32 or more from its text at each use, so the readers of
relocations and symbols take such numbers from constants.
i386 and ARM keep addends in the relocated field (`Machine.inPlace`): the reader takes them
out, so that the later stages see the same relocations as elsewhere. SH-4 does so for
whole words, and adds the addend of the relocation.

A relocation of an instruction is a list of parts: which bits of the value go
where. The writer fills them in, and the audit compares each part and all
other bits. [`SystemLinkMachineProofs`](../verification/SystemLinkMachineProofs.lean)
shows that the parts of a rule never overlap (`rules_tidy`), and that the pairs
of instructions which build an address add up to it (`pair_exact` of each machine).

Some work depends on the machine:

- RISC-V and LoongArch objects have padding for the worst case, and distances
  between labels as chains of relocations. `SystemLinkTidy` cuts
  the padding and computes the distances for each object alone, which needs no
  address, as sections start aligned. `cut_exact` says that every other byte
  stays, at the place that symbols move to. Code is never shortened.
- In an executable, a TLS descriptor of its own variable becomes the offset
  from the thread pointer. On LoongArch, one of a library's variable becomes a
  load from the GOT, as glibc before 2.40 cannot process descriptors there. The
  general and local-dynamic models call `__tls_get_addr` in every kind of
  program, which works without relaxation.
- A PowerPC call that can leave the module restores the TOC pointer afterwards.
  Calls between Power10 code without a TOC pointer and older code go through
  a thunk. So does every call on PowerPC or AArch64 if the program has more
  code than a branch can span. Thunks are ordinary sections with relocations, so
  the audit covers them.
- PowerPC functions such as `_savegpr0_20`, which GCC calls with `-Os`, come from
  the linker unless an input has them.
- `--fix-cortex-a53-843419`, which Debian's GCC passes, moves code so that the
  fragile sequence never starts in the last two words of a page. The audit
  looks for it in the finished code. LLD and GNU ld patch the instruction.
- With lazy binding, the loaders of PowerPC and LoongArch do not expect IRELATIVE
  entries among the PLT relocations, so they are in `.rela.dyn`.
- A direct call of a weak function that no input defines goes to the next instruction. Its
  own address, zero, can be out of reach.
- A function that uses more registers than usual (`.variant_pcs`, `.variant_cc`)
  gets the dynamic tag that makes the loader bind it early.
- The address of a Thumb function has its lowest bit set, in every table and field that
  can be jumped through. A call becomes `BL` or `BLX` after the state of its target. A plain branch cannot
  switch, so it goes through a veneer. One before the ARM entry of the PLT switches for Thumb code.
- `.ARM.exidx` follows the order of the code, with a CANTUNWIND entry after
  code that has none, and the audit checks that it is sorted.
- The static C libraries of i386, x32, s390x and SPARC have no `__tls_get_addr`, so thread-local accesses of static
  programs become direct. An i386 descriptor keeps its addend in its second word.
- Functions of SH-4 and SPARC are bound when the program starts, whatever `-z lazy` says. To bind them
  later, SH-4 needs registers of the caller, and the loader of SPARC changes the PLT code.
- 32-bit PowerPC code has a register for the `.got2` section of its own file, which other linkers' PLT code
  uses. Ours finds its slot from its own address, so all files share it. Long calls load the slot by its distance from `.got2`.
- A PLT entry of SPARC loads a GOT entry, as the loader calls resolvers wrongly for a jump slot with an
  addend. It only gets such a slot, with the distance from its code, if its address stands for the function.
- The first GOT word is the address of `.dynamic`, which static PIEs of s390x need to start.

Known differences from the other linkers: LLD 18 links some of the RISC-V and
LoongArch tests wrongly, so they need LLD 23. LLD 23 does not read the `-mlongcall` or
`-fno-plt` code of PowerPC, lacks `_savefpr_20` and its siblings, and rejects the
static LoongArch `libstdc++`. With `--no-relax`, GNU ld 2.42 and LLD 23 fail on
LoongArch objects made for relaxation, or their programs crash.
On s390x, GNU ld 2.42 gives a PIE a wrong address for its own indirect function, and the static PIEs of LLD 23 crash.
LLD does not link m68k and SH-4, nor most x32 and SPARC programs of GCC. `WRONG` and `NO_LLD` in
[the test](../verification/system_link_arch.py) list these cases.

QEMU runs programs of all machines but x32, which needs a kernel. Debian's knows x32 with
`syscall.x32=y`. On another kernel the test only links and audits them.

## Behavior worth knowing

- On x86-64 without a placement script, the linker checks its file against [the claim](link-claim.md) (`emit`). The error "the output does not mean what the command
  says" is a fault of this linker, or the inputs contradict themselves, for example with two relocations for one instruction.
- A hidden symbol that a library needs is an error, as in GNU ld. LLD links it, and so does `--flavor ld.lld`.
- An indirect function that a program exports is published as its PLT entry, so
  every module sees one address. GNU ld gives it two in a PIE.
- All names of one indirect function have the address of one PLT entry, so they compare equal. GNU ld and LLD give two names different
  addresses in some programs at a fixed address.
- For a name with a version, only the version script node of that version
  can make it local, as in GNU ld. LLD lets the version in the name win.
- A program publishes a definition with a version if a library defines the name
  at that version, as in GNU ld. A library's old version of a name does not stop an archive
  from defining the plain name, although it does in GNU ld.
- The [output stage](link-output.md) joins sections that are not loaded, for
  example `.comment`, probe notes and the `.rustc` metadata of a Rust `dylib`.
- The request for a copied variable names its longest alias, as the loader copies no more than
  that name covers. LLD can ask by a shorter one, which the comparison refuses. A name that an
  earlier library also defines stays with that library, as in GNU ld.
- `.preinit_array` is an error in a shared library, as in GNU ld, since nothing would run it.
  `--flavor ld.lld` accepts it.
- An archive member that initializes a tentative definition is loaded, as in GNU ld.
  With `--flavor ld.lld` the tentative definition stays.
- `--defsym x=y` gives `x` the visibility of `y`, as in GNU ld. With `--flavor ld.lld` only the objects decide how visible `x` is.
- `--defsym x=y` asks for `y` where the option stands, unless a file before it mentions `y`, as in GNU ld and Bald. So archives before it don't give a
  member for `y`. In a group, the first round asks for `y` at the option's place, as in GNU ld and Bald.
- `--as-needed` keeps a library when it defines a name that is strongly
  referenced at that point, or initializes a tentative definition, as in GNU ld.
  A reference to a hidden or protected name doesn't count, since no library can satisfy it.
- If nothing defines `__tls_get_addr`, a program does without it. Its accesses to thread-local variables take the forms for
  its own variables or read an offset from the GOT, as the other linkers do in every program (`Lower.shed`).
- GNU ld gives a program at a fixed address no loader if it needs no library, also if `--as-needed` drops all of them.
- After `--allow-multiple-definition`, a strong definition that loses to an earlier one doesn't restrict the visibility, as in GNU ld.
  With `--flavor ld.lld` it does.
- `--image-base` (GNU ld: `-Ttext-segment`) also counts for a shared object and a PIE. If a PIE starts at another address than zero, by this option, a script, or `-n`
  and `-N`, whose base is 0x400000, it is a file of type EXEC in GNU mode, as with GNU ld and Bald. The kernel then puts it at that address. In LLD mode it can still move.
  A static PIE with `--image-base` is an error: glibc's startup code takes the address of its first byte for the distance that it moved, so the program crashes with every linker.
- `_end`, `_edata` and `__bss_start` are the ends of the image even if an object or `--defsym` defines them, as in GNU ld.
  With `--flavor ld.lld` the definition stays.
- [Names of the layout](../verification/SystemLinkResolve.lean) (`OutputForm.names`) win over a library that defines them too. `__start_x` and `__stop_x`
  are then exported as protected, and `_end`, `etext` and the like as ordinary names. In a shared object of GNU ld, the names of the startup
  tables and `__executable_start` are ordinary ones, which a library can define, and so is `__rela_iplt_start` in all that moves.
  `__GNU_EH_FRAME_HDR` is always the linker's, as in Bald if there are unwind records.
- A definition in a section that is not loaded counts, but no code can refer to it. One in a section with SHF_EXCLUDE does not count.
- For GNU ld, `--dynamic-list-data` and `-Bsymbolic-functions` only look at the symbols that have a type for data, and thread-local
  names stay open to other modules if a dynamic list names others.
- A section with `SHF_LINK_ORDER` that describes a section of a dropped COMDAT group leaves the link with it, as in Bald, and
  so do its definitions. LLD refuses the link. GNU ld lets such a definition win, exports it with a meaningless address and
  refuses references to it.
- GNU ld leaves an exported indirect function of a shared object to other modules with any `-Bsymbolic` option or dynamic list, unless it is
  protected. LLD does so for `-Bsymbolic-functions`.
  GNU ld and Bald still bind its GOT word to the file itself if no code calls it through the PLT. The comparisons accept either.
- `--flavor ld.lld` searches [in LLD's order](../verification/SystemLinkLazy.lean).
  An archive offers its members when it is read, and a strong reference before
  or after it takes one at once. A library stays if any object needs it. A test
  compares all orders of an object, two archives and a library with both linkers.
  A library takes part when it is read, also behind `--as-needed`: a member that only its references load stays, even if the library is left out in the end.
  With `--wrap`, the files are chosen by their old names, as in LLD ([the rule](short-program.md#in-plain-words)). Then the references in objects get the new names. A reference to `__wrap_f` is weak if `f` was, and the visibility of the reference stays with `f`.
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
  [its dependencies are at hand](#libraries-behind-others).
- `.ctors` and `.dtors` become `.init_array` and `.fini_array`, as in GNU ld.
- On x86-64, only a static PIE relaxes TLS and GOT accesses. Elsewhere that only costs speed.
- An input section with the name of a linker-made one, such as `.got` or
  `.interp`, is an error.

## Limits

These fail with an error, except where noted.

- LTO objects that still need compiling, and compressed allocated sections.
- `-r` and `--icf` on 32-bit or big-endian machines, and `--emit-relocs` on anything but x86-64.
- PowerPC small data (`_SDA_BASE_`) and the older PLT that is written by the loader, `R_386_TLS_IE_32` and
  `R_386_TLS_LE_32`, which only old compilers use, and `SPECIAL` in scripts.
- A PIE for SH-4, as the C library's own startup file has absolute addresses in its code.
- The [options out of scope](link-options.md#out-of-scope).
- A shared library in a program without a loader, as with `--no-dynamic-linker`. Our options count such a program as static, so it has no tables for the loader.
- A shared library after `-static --dynamic-linker=/x -Bdynamic` without `-pie`. The Lean linker takes `-static` as asking for a static program, though GNU ld, LLD and Bald
  then make a dynamic one. No compiler driver passes such a command as far as we know.
- A loaded field that uses the symbol of a mergeable section for a place behind its end, on x86-64. LLD and Bald refuse `.quad .rodata.c+17` with 16 bytes, too. GNU ld 2.42 warns and uses the end.
  Code such as `mov .rodata.c+17(%rip),%eax` has the addend 13, so the other linkers see nothing wrong and link it.
- An x86-64 program whose only thread-local variable has no contents and is aligned to 8 MiB takes 16 MiB in the file, because every segment gets that alignment. It is right. LLD's takes 8 MiB and GNU ld's 5 KiB.
- `-O 1` in two words. GNU ld and Bald take the next word as the value of `-O`. In one word, as compiler drivers pass it, it works.
- `.riscv.attributes` and `.ARM.attributes` are dropped without an error. Only tools such as `objdump` read them.
