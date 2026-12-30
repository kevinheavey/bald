# What a PE link preserves

`PeLinkMeaning*` under `verification/` states what a finished `.exe` or `.dll` has to
keep of the files it was linked from. A proved checker decides it for x64, i386 and ARM64
files from any linker, given the linker's command. [The claim about whole links](pe-link-claim.md) builds on it. The [image checker](link-pe-image.md) sees
only the finished file, so it cannot tell that a call goes to the wrong function. This one can.

## Run it

The command takes the file, the linker's name and its arguments. It runs in the directory of the link:

```sh
export LEAN_PATH=$(mktemp -d)
(cd verification && python3 ../scripts/compile-lean.py --deps PeLinkMeaningCheck --exe PeLinkMeaningReplay)
lld-link /entry:start /out:out.exe main.obj kernel32.lib
"$LEAN_PATH/PeLinkMeaningReplay" out.exe lld-link /entry:start /out:out.exe main.obj kernel32.lib
```

The name decides how the arguments are read and which library members are loaded: `lld-link`, `ld.lld`,
or GNU's `ld`. The command prints how many sections and imports it followed, or `outside` with the reason if [the claim](pe-link-claim.md#which-links) is not about the link. An option or input that it does
not know is an error that says so.

Three tests run in `scripts/check-lean-formats.py --format pe`:

- [`pe_link_programs.py`](pe-link-programs.md) checks every link of its programs by LLD, GNU ld, Bald and the
  Lean linker.
- [`pe_link_meaning.py`](../verification/pe_link_meaning.py) changes small programs for each machine, by hand and by flipping
  single bits. Each change must be refused, as must a program from before an edit, and a good program with other inputs. Some of
  Bald's links are patches of the last one.
- [`pe_link_pdb.py`](../verification/pe_link_pdb.py) does the same with debug information and changes the PDB.
  With `--places FILE` the checker also writes where each input section is, and
  [`bald-validate-pdb`](../crates/bald-validate-pdb/README.md) compares that with the PDB.

[`verify-pe-app.py`](../scripts/verify-pe-app.py) checks a C++ gzip after each of a series of edits, with LLD and Bald, and runs it
under Wine. `deep-validation.yml` does this at night. The [relink fuzzer](pe-relink-histories.md) can check every link.

## The statement

A link puts each `Thing` that the program uses at an address: a section of an object file, an
import slot, a jump through one, or something that the linker makes. [`Preserves`](../verification/PeLinkMeaning.lean)
says that one choice of addresses (`Image`) explains the whole file:

- At the address of each section memory holds its bytes, except in relocated fields. A field holds what its relocation
  gives for the address of the definition that its symbol resolves to, and base relocations cover
  exactly the fields that depend on where the image is loaded.
- Memory allows what the section needs, and its alignment is right. No two things share storage, except equal constants
  and functions if the link folds them. Nobody can write to code unless the inputs or `/merge` ask for it.
- Each import slot has the library and name that the import library gives. Delayed imports go through the
  helper with the right descriptor.
- The entry point, exports, load configuration, thread-local storage and name of a DLL are the ones that were asked for.
- Each function that has exception rows in the inputs has them in the file, and no other code has any.
- Lists that the C runtime walks, such as `.CRT$XCA` to `.CRT$XCZ`, `.ctors` and `.tls$`, have all their members
  in order, with nothing but zeros between those of `.CRT`.
- MinGW's list of pseudo relocations corrects each field that needs it, once.
- The exception handlers of i386 objects are allowed to run.
- Resources are the same as a tree of types, names and languages, with the same contents.
- Machine, base, subsystem with its version, stack, heap, protections and whether the program can use addresses above 2 GiB are the ones that the command asks for.

[`check`](../verification/PeLinkMeaningCheck.lean) returns a proof of `Preserves` with each file that it accepts.
`PeLinkMeaningFind` finds the addresses by following the file from its entry point, exports and directories. It is not trusted.
Neither reads symbol tables or debug information, so stripped files are no different.

## What is left free

- Order, padding, and things that nothing leads to. They may be kept or removed, and are not checked if kept.
- Bald's incremental links leave a jump at the old address of each function that moved. Every pointer to the
  function must be the address of that jump, so that pointers stay equal. A call may skip it. References by the name of the
  section, such as jump tables, lead to the new place.
- Branches of ARM64 can go through a stub if they are too far.
- The import address table in the file. Windows fills it from the other table before the program starts.
  Letters in the names of DLLs may change case.
- Import hints, if the import library has none.
- The stack size may be LLD's default, GNU ld may choose the base of a DLL, and flags without an effect are ignored. A program for x64 that cannot
  use addresses above 2 GiB may have the base 0x400000, as Bald gives it. Unless the command names a version of Windows, it can be an older one than LLD's.
- More alignment of thread-local storage than needed.
- What linkers [leave out in rare cases](pe-link-claim.md#where-linkers-leave-something-out): a few directories, and code pages of resources.

## Behavior worth knowing

- `/order` moves the sections of a table whose group it names ahead of the others of the same name, also across files (`rankOf`). LLD 23.1.5 and Bald agree on what counts: a
  symbol that leads no group is skipped with a warning, a name that is listed twice counts where it is last, and the name after it can share its place. LLD then sorts `.CRT$X...` once more with
  a comparison that is no order (`sortCRTSectionChunks` compares only sections of one file). With `b2` and `a2` listed it writes `b2`, `a1`, `a2`, `b1`. Bald keeps to the file, and the claim calls LLD's file wrong there.
- GNU ld goes through libraries in the order of the command, and through a group until nothing more is needed. LLD
  asks libraries as each name comes up. They choose different members of `libstdc++.a`, so the checker has
  both ways. Bald does as the linker does whose name it is called by.
- GNU ld searches libraries until it has a strong definition of a name that something needs, going past objects and members
  that define it weakly. It sees only what the index lists, and Windows libraries list each name once. LLD takes the first.
- A section with a name of its own, such as `.fuzz` or `.CRT$XCU`, is a table: its parts are in order and next to each
  other. With `/incremental` or `--incremental` there may be zeros in between, and library members may be in any order
  unless the C runtime uses the table. Bald's patches leave both, and Microsoft's linker pads such tables too.
- LLD makes an output section for each name and set of attributes, and moves each as a whole for `/merge`. So the parts of a table with one set of attributes are next to each other, and a writable
  part of a read-only `.fuzz` is elsewhere (`Link.kind`). GNU ld goes by the name alone, so executable and discardable parts are in between there. The claim asks for those only if something refers to
  them. `.CRT` is one table everywhere. So are `.tls`, `.ctors` and `.dtors` in the claim and in Bald, since threads and startup code only look in one place. LLD splits those too, and the claim calls such files wrong.
- LLD aligns common symbols by their size, up to 32 bytes. GNU ld stops at 16 for x64 and 4 for i386. An `-aligncomm`
  directive can ask for more.
- The name `link` stands for Microsoft's linker, whose defaults Bald has under its own name. Its `/incremental` keeps
  unused sections, and `/opt:ref` folds equal ones unless `/opt:noicf` is given. LLD ignores both rules.
- If several files have a weak definition of a name, GNU ld takes the first. LLD's MinGW driver does too, but replaces a null one by one that defines something.
  `lld-link` and Microsoft's linker refuse them unless they mean the same symbol.
- `-u name` makes GNU ld load a library member even if objects have only weak references to the name. LLD
  leaves those zero.
- Debian strips `libstdc++.a`, so its COMDAT `.pdata$` sections have no symbol. LLD then drops them, and a program loses 417
  of 849 rows. Exceptions cannot pass through those functions. The checker tolerates
  this only for such sections and prints how many rows are lost. The test requires none from the others.
- GNU ld adds base relocations to offsets into thread-local storage. If the image moves, they are wrong. The
  corpus lists those two programs as `REFUSED`.
- LLD and Bald give `__guard_flags` the value 0x100 in a link without control-flow guard.

## What is assumed

- Which library members are loaded, and which of several weak or COMDAT definitions wins. The tests compare this
  with the linkers. The index of a library is not read, only its members.
- The [readers](link-pe.md) of objects and libraries, as far as they are not proved.
- An input's code has a relocation wherever it depends on an address.

`/guard`, compiled resource files (`.res`) and LTO are errors.
Symbols, types and line numbers in debug information are not compared.
