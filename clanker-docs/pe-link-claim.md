# The claim about a whole PE link

[PeLinkClaim](../verification/PeLinkClaim.lean) says what it means that a linker is correct for Windows programs and DLLs, from the
command line and the files on the disk to the finished file. It is proved for the [Lean linker](pe-linker.md) (`reference_equivalent`), on
every command and without exceptions. Nobody has proved it for Bald yet. [The stages](#stages) divide that work, and
[the first](#the-headers-stage) is proved of Bald's Rust. [Stream 142](lean-linker-roadmap.md#stream-142-the-claim-for-pecoff) works on it.

## What it says

A linker is a function from the files and a `Call` to a file, or nothing if it refuses. A `Call` is the name that the linker is called by, the
directories in `LIB` and the arguments. For each command that [the claim is about](#which-links):

- **It accepts** what the Lean linker links. A proof about Bald can name exceptions (`excused`). None is known.
- **It refuses** files that contradict each other (`Gathered.clashes`): two definitions of a name of which neither gives way, or a file for
  another processor.
- **Each file that it writes is right** (`Right`), whether or not the Lean linker takes the command.

`Right` has two parts:

- Windows accepts the file (`Sound` of [the image checker](link-pe-image.md) and `RuntimeFacts` of [the runtime tables](pe-runtime.md)).
- With some choice of addresses the file has the contents of its inputs ([`Preserves`](pe-link-meaning.md#the-statement)), and it imports nothing that
  no input asks for (`Invites`). Windows does not start a program if an imported name is missing, even an unused one.

The general form is in [CoreLinkClaim](../verification/CoreLinkClaim.lean), which knows nothing of PE: `Subject.EquivalentIf` has the three parts, and
`Pipeline.join` proves them from the stages.

## Can a wrong file pass?

`Right` asks for some choice of addresses (`Image`) that explains the file. These theorems in
[PeLinkStages](../verification/PeLinkStages.lean) say that a choice which leaves things out doesn't help:

- `Right.needs`: whatever the entry point, the exports and the directories of the C runtime lead to (`Link.Needs`) has an address in every right file, and
  with it its own bytes.
- `undefined_refused`: no file is right if the program needs a name that nothing defines, so a linker that meets the claim refuses it.

Work on the claim closed these gaps in `Preserves` and its checker:

- Nothing forbade an import that no input asks for.
- The version of Windows and IMAGE_FILE_LARGE_ADDRESS_AWARE could be anything.
- Until 2026-12-29 the members of a table (`Link.Listed`, `Link.Ranked`) could have names and sizes of anyone's choice. Only their file and number were compared with the inputs. So a
  file with `.CRT` or `.tls` in the wrong order was right too, for invented names. Now each has to be a member of the table that the inputs give
  (`Member.Among`), so nothing else can be in between either. The checker always took those.

[pe_link_claim.py](../verification/pe_link_claim.py) tests the import, and [pe_link_meaning.py](../verification/pe_link_meaning.py)
changes files by hand and by single bits.

## Which links

The claim is about commands that [the checker](pe-link-meaning.md) can read, for x64, i386 and ARM64. `Gathered.beyond` leaves out:

- **LLD's rules:** nothing defines a name, one file needs it and another can do without it (a weak reference). LLD and Bald then link, and give the
  first file a null address or whatever its field can hold. No such program is right.
- **GNU ld's rules:** a file needs a name that has only a weak definition in another file. GNU ld calls that undefined. Bald and the Lean linker take the definition.
- **All rules, x64:** a direct call or jump goes to a name that a file defines as the number zero, and the image is too far away for that (its base is 2 GiB or more). LLD,
  GNU ld and Bald all write the low 32 bits of the distance, and the call goes nowhere useful. The Lean linker refuses. Any other field that can't hold its value is an error. The check doesn't
  know which sections stay, so a link is also outside if `--gc-sections` drops the call. No program of the corpus and no random link has such a call.
- **Exports of plain numbers** (`Gathered.anchored`): an export table only has addresses, which move with the DLL, so the number is right only as long as the DLL stays at its base. That
  concerns exports that were asked for, and under the name `ld` [those that nobody asked for](#exports-that-are-asked-for-twice). Numbers below the base are not left out, except on i386, where addresses wrap around.
- **Names that the linker sets** (`Gathered.taken`): a file defines one of `__data_start__`, `__data_end__`, `__bss_start__` and `__bss_end__`, or for `ld` another bound of its script (`__IAT_start__`,
  `___tls_start__`, `___crt_xc_start__`) or a value of its headers (`__subsystem__`, `__dll__`). LLD, GNU ld and Bald let their own value count, and the Lean linker has none.
- **LLD's rules, `--kill-at`** (`Gathered.tied`): two definitions that nobody asked for get one name. LLD takes the one that its hash table has first, Bald and the Lean linker go by the names.

Not covered, because the checker refuses to read them: `/guard`, `.res` files, LTO, `/force`, `-r`, linker scripts and other options
that it does not know. Also outside, because `Right` says nothing about them:

- the import library, the PDB and the map file. Only the Lean linker's import library has [a theorem](pe-linker.md#what-is-proved).
- symbols, types and line numbers for debuggers
- on i386 with MinGW, whether the call frame records (`.eh_frame`) of all functions are there. On x64 and ARM64 the exception rows are covered.
- whether memory that inputs mark as shared between processes is
- links that patch an older file. `Preserves` allows what such patches leave behind, but the claim has no older file. They need an argument
  of their own, as [for ELF](lean-linker-roadmap.md#stream-11-incremental-equivalence).

### Names of linkers

How far do the command lines share one statement? The statement is the same. Only what a command selects depends on the name, in these ways:

| Called | Arguments | Libraries | Several weak definitions of a name |
| --- | --- | --- | --- |
| `lld-link` | Windows | ask again as names come up | an error, unless they are the same symbol. The first with `/lldmingw` |
| `link` | Windows, with the defaults of Microsoft's linker | the same | the same, but only between aliases |
| `ld.lld` | GNU | the same. `-u` counts when all files are read | the first, but one that defines something replaces a null one |
| `ld` | GNU | in order, and groups until nothing more is needed | the first |

Bald takes after the linker whose name it has.

**Names that the linker defines.** For LLD and Bald these don't count as defined while files are loaded, so a library is asked for `__CTOR_LIST__` or `__ImageBase`
too. Its member can bring other things, such as a constructor. A definition in a file is no duplicate and counts instead of the linker's. Only the lists that
`ld.lld` makes (`Resolved.lists`) and [the bounds of `.data` and `.bss`](#which-links) always mean its own. `owned` in [pe_link_claim.py](../verification/pe_link_claim.py) checks this.

GNU `ld` asks libraries for its lists and the bounds of its script too, but not for `__ImageBase`, `__image_base__` and the other names for the headers, which it has before it reads any file
(`Resolved.headers`). Its own value counts for all of these without a word, whatever a file defines. Two files that define one of them are still a duplicate. `--defsym` can only change names
for the headers. Until 2026-12-30 Bald as `ld` asked libraries for all of them and let the file's definition count, and the claim refused a file that defines `__ImageBase`. `owned` and `scripted`
in pe_link_claim.py and `names_of_the_linker_replace_the_ones_of_files` in [mingw_gnu.rs](../crates/bald/tests/pe/mingw_gnu.rs) check it now. If the image has no `.bss` for `__bss_start__`,
GNU `ld` refuses the link, and Bald takes the file's definition. On i386 LLD gives `__bss_start__` and the other three a value too, though C code there means `___bss_start__`. Bald doesn't do that.

**Default libraries.** A `/nodefaultlib:NAME` in an object counts from where it stands: a library that an earlier file or word has asked for is read all the same
(`ObjectFile.libraries`, checked by `banned` in [pe_link_claim.py](../verification/pe_link_claim.py)). On the command line it counts for the whole link.

**A late definition.** `lld-link main.obj foo.lib later.obj`: a member of `foo.lib` is loaded for a name that `later.obj` also defines. LLD reports a
duplicate ([#31950](https://github.com/llvm/llvm-project/issues/31950)). Bald leaves the member out, and so the claim does (`Resolved.choose`), for all names but `ld`. If something
else needs the member too, all linkers refuse. If both definitions are in COMDAT groups, or are the same number, there is no duplicate, and the member stays.

**Copies of a COMDAT group.** `Claim.join` says which of two copies stays when their groups follow different rules:

- **GNU `ld`** keeps the first copy whatever the rules are, and only warns if they differ. It refuses a second copy if one of them is `one_only`.
- **LLD** refuses two different rules, but takes `any` with `largest`, and with MinGW `any` with `same_size`. A larger copy that wins against another rule has the rule `largest` from
  then on, and one that stays keeps its own. So the order of three copies can matter. It compares only the contents for `same_contents`, not the checksums.

A section that loses takes its other names along (`ObjectFile.losers`). If a later copy wins, those of the first one stay, and a name that both have is a duplicate.
`copies` in [pe_link_claim.py](../verification/pe_link_claim.py) compares LLD, GNU `ld`, Bald and the Lean linker on all pairs of rules and on three copies.
Until 2026-12-30 the Lean linker took the larger copy as `ld` too, and refused many of these links. Nobody has compared this with Microsoft's linker.

### Exports that are asked for twice

If options, definition files and objects ask for several exports by one name, only one counts. [PeLinkMerging](../verification/PeLinkMerging.lean) has the rules, for the claim and for the Lean linker:

- **LLD and `link`:** The first counts, and objects come before the command line. The command line replaces what an object says of the same symbol. A name
  in another DLL replaces a symbol. The last is Bald's rule and that of Microsoft's linker, by what Bald's authors wrote. LLD 23 keeps the symbol, so the claim calls its file wrong there.
- **GNU `ld`:** A request that repeats name, target and number changes nothing, whatever flags it has. All others count together: the first target by its spelling, the last number and every flag. The command line comes before the objects. It can't read numbers in directives, nor what comes after them, and exports the name without. The claim refuses `name == other`, with which GNU `ld` exports `other`.
- **`--export-all-symbols`** doesn't add an export whose name was asked for. LLD forgets what only an object says of a name that it exports anyway.
- **Definitions that nobody named** are exported unless they belong to the runtime, by a rule for LLD and one for GNU `ld`
  ([PeLinkReserved](../verification/PeLinkReserved.lean)). GNU `ld` exports what `libwinpthread.a` defines, and LLD doesn't. Until 2026-12-29 the claim had a list of its own. It
  called every C++ DLL wrong that was linked with `-static` and named no exports, since all linkers export what `libgcc_eh.a` defines. It also missed tentative definitions
  and wanted the `_head_` names of import libraries. `unnamed` in [pe_link_claim.py](../verification/pe_link_claim.py) tests this.
  - A runtime library goes by its name before the first dot for GNU `ld`, and before the last one for LLD. GNU `ld` leaves out members with the name of a startup file (`crt2.o`) in any
    library.
  - LLD exports everything that members of `--whole-archive` libraries define, also of the runtime.
  - `--exclude-libs` is GNU `ld`'s alone. It takes exact file names, or `ALL` in upper or lower case. Only GNU `ld` splits `--exclude-symbols` at colons.
  - **Absolute symbols:** LLD doesn't export them. GNU `ld` does, with an address that is their value only if the DLL stays at its base. Bald as `ld`
    [leaves out those whose value is no address of the DLL](compatibility.md#dlls-and-exports), and exports the others as GNU `ld` does: all on i386, where addresses wrap around, and on x64 those
    above a base below 4 GiB. No choice is right for these, so [the claim leaves such links out](#which-links), which `number` in pe_link_claim.py tests. It calls GNU `ld`'s file wrong if the value is no
    address of the DLL. Until 2026-12-30 it called the others wrong too.
  - Bald leaves out names like `__os_arm64x_…`, which linkers define for ARM64EC. LLD exports them, so the claim calls its file wrong if a program has such a name.

  The claim had the first three wrong until 2026-12-30, and Bald the ones of GNU `ld`. `shared` in pe_link_claim.py now compares GNU `ld`, LLD, Bald and the Lean linker on every name that the rules
  know and on names like them.
- **`--kill-at`** cuts names (`cut`), and several exports can then get one name, such as `f@4` and `f@8`. **LLD** cuts at the first `@` before it merges the requests, and only on
  i386. **GNU `ld`** cuts at the last `@` for every machine, after merging. It exports the first by the spelling of the names before, so `x` counts and not `x@4`. The claim uses
  this order for LLD's definitions that nobody named too (`cutNamed`). LLD's own order there is that of a hash table, so [the claim leaves a link out if two such
  functions share a name](#which-links). GNU `ld` leaves some names twice if three or more are the same, which the claim refuses. It also joins their numbers and flags: `f@4 @5` and `f@8 @7`
  become `f @7` for the function `f@4`. **Bald and the claim keep `f @5`**, a mistake that is left.
  Names of C++ stay whole, although LLD cuts them. Until 2026-12-30 the claim let a plain name win with LLD, always cut at the first `@`, and asked for every one of several definitions with
  one name, which no file can have. Bald went by the order of a hash table. `cut` in [pe_link_claim.py](../verification/pe_link_claim.py) tests this.
- **The DLL's name** in the export table is that of the file. Only GNU `ld` takes the one after `LIBRARY`, if both are given.

[pe_link_exports.py](../verification/pe_link_exports.py) compares Bald with the claim on random DLLs. On 2026-12-29 the claim followed none of these rules, and called right files of Bald, LLD and GNU ld wrong.

### Calls that never run

GCC compiles `if (f) return f(1);` with a weak `f` to a direct `call f` on x64. If nothing defines `f`, the call never runs, and address zero is out
of its reach. LLD, GNU ld and Bald write the low 32 bits of the distance, and `Field.Holds` accepts exactly these, only in a direct call or jump. The target of such a call
isn't part of the claim. `lea` and `mov` of the name must still hold the right value, since the test of the address depends on it. The Lean linker follows the same rule (`Plan.rule`).
Whether something defines `f` counts for the whole link. GNU `ld` doesn't take a weak definition for a weak reference that comes first, so then even the file with the definition calls null.
Bald refused that until 2026-12-30.
If a file defines the name as zero, the call could run, so [the claim leaves such a link out](#which-links). On i386 every distance fits.

On ARM64, LLD and Bald send such a call to a stub. Bald's jumps to address zero. LLD's has an `adrp`, whose distance LLD cuts to 8 GiB, so for the base 0x140000000 it would jump to 0x200000000.
The claim accepts a call to either stub (`Output.quits`), and still wants the right kind of instruction. A call that reaches address zero can go there directly. The Lean linker adds Bald's stub
(`ObjectFile.sendIdle`). Until 2026-12-30 it and the claim refused these links. `far_calls` in pe_link_meaning.py tests them. Clang doesn't write such calls, and no ARM64 GCC was at hand to see what it does.

### Where linkers leave something out

In these cases Bald does the same as the linker whose name it has, and the claim doesn't ask for more. Each frees only what the row says, and
`directories` and `resources` in [pe_link_claim.py](../verification/pe_link_claim.py) have a program for each.

| Case | What isn't claimed |
| --- | --- |
| No loaded file defines `_tls_used` (`Link.threadless`). It doesn't matter if a library has it in a member that nothing asks for. LLD and GNU ld don't load that either | That thread-local data are in a template. There is no directory for one, so **such a program can't use its thread-local variables**. If a loaded file does define `_tls_used`, the directory has to be there and right |
| A program's own `_tls_used` leaves out sections before the start or behind the end that its first two fields name (`Link.within`). The inputs and `Link.before` decide that, not addresses in the file | That these sections are in the template. No linker makes them work. `pe_link_programs.py` requires that nothing in the corpus is left out |
| `_load_config_used` is only a weak or alternate name for something else (`Link.unconfigured`) | That the load configuration is there, and with it the list of i386 exception handlers |
| The load configuration of an i386 program has no field for the list of exception handlers (`Link.unlisted`): it is older than the list, or has zero there | That the handlers are in a list. As far as we know Windows then allows every handler, but **no run on Windows confirms this**. If the field is there, the list has to have them |
| The link is called `ld` (`Link.unconfigured`) | The same. GNU ld never writes a load configuration |
| Resources in links that aren't called `ld` | Their code page. LLD writes 0, and no use of the field by Windows is known. GNU ld keeps it, and so must a link called `ld` |

If a load configuration is written all the same, it has to be right. A link is outside the claim if `_tls_used` leads to no
thread-local data although the inputs have some (`Link.untemplated`).

**Offsets of thread-local data** count from the start of the template (`Output.origin`), since code adds them to the thread's copy. That makes a difference if `/merge` puts `.tls`
into another section: Bald's program works, LLD counts from that section, and the claim calls its file wrong.

**String tables.** Resources come in blocks of 16 strings, and several files can have strings of one block. Called `ld`, the block has to have all of them, each in its place, and no others
(`Link.Joined`). Two different strings with one number are an error in Bald. GNU ld 2.41.90 writes a file that Windows can't search, and the claim calls it wrong. The other names refuse
any resource that comes twice.

### Rules that nobody has checked

No copy of `link.exe` was available. These rules for the name `link` come from its documentation or from what Bald's authors wrote about it, and **no run of the program confirms them**. The tests
compare only Bald and the Lean linker there, which have the same source, so they would not show an error.

| Rule | Where | From |
| --- | --- | --- |
| `/debug` turns off `/opt:ref` and `/opt:icf` | `parseOptions` | Documentation of `/OPT` and `/DEBUG`. LLD does the same, and that is tested |
| `/incremental` turns them off too, unless `/opt` asks for them | `parseOptions` | Bald. By the documentation of `/OPT`, `/opt:ref` and incremental links exclude each other |
| Two weak definitions of a name: an alias wins over a dependency that is not one, and two aliases have to be for the same symbol | `WeakRule.alias` | Bald. The documentation of the format names the kinds, but not which wins |
| A member that is loaded for a name which a later object defines is left out | `Resolved.choose` | Bald and LLD's bug report |
| An export that a name in another DLL replaces | `Merged.add` | Bald |
| Everything else is as for `lld-link` | | Assumed |

The last row is known to be wrong in one place: by its documentation, `link.exe` starts its search for a name in the library that asks for it, where LLD and Bald take the first library that has it
([#193627](https://github.com/llvm/llvm-project/issues/193627)). Bald follows LLD on purpose, so the claim does. "`link`" in the claim therefore means Bald under that name, not a promise to match the program.

## Tests

On 2026-12-29 with LLD 23.1.5, GNU ld 2.41.90, Bald and the Lean linker, all files that Bald, LLD and the Lean linker wrote for a command in the claim were right:

| Links | Result |
| --- | --- |
| [The corpus](pe-link-programs.md): C, C++ and Rust for all three machines, 99 programs, Bald with both layouts | All right, also those of GNU ld apart from the two in `REFUSED` |
| 80 of its programs with random options | All right |
| Random DLLs of `pe_link_exports.py`, by Bald and the Lean linker | 1,200 links: 987 right, 213 refused by both |
| Random links of `pe_link_claim.py`: weak names, COMDAT groups, common symbols, libraries, groups, constructors, DLLs | 1,200 links: 1,109 right, 73 refused by all, 18 outside |

The random links found these faults, all on the side of the Lean linker or the checker:

- Called `ld`, the Lean linker loaded library members in LLD's order, and five programs of the corpus were not right for that name.
- It took the first of several weak definitions under every name.
- It refused C++ for i386 if a call frame record led to a copy of a group that lost.
- The checker let GNU ld go back to earlier libraries once more, asked for `-u` too early in `ld.lld`, and took `/opt:ref` with `/debug` for a link that doesn't fold.

Checking its own files showed that the checker didn't know `--kill-at`, sizes in definition files, exports that two options name, or `__fastcall` functions among them.

In GNU ld's own files they found that it exports the import descriptors of libraries, keeps exception rows of functions
that it dropped, and writes a meaningless distance if a null address is out of reach. The test doesn't compare those.

## Checking a file

[`PeLinkMeaningReplay`](pe-link-meaning.md#run-it) checks a file against the claim. It says `outside` and why if the claim is not about the command.
`audit` returns a proof that a file which passes is right. It gets the addresses from a search that isn't trusted, so an error can also mean that the search failed.
The Lean linker does the same check before it writes a file. That takes one more second in a static C++ program that took one.

## Stages

[PeLinkStages](../verification/PeLinkStages.lean) cuts `Right` into conditions. `right_iff` proves that a file is right **exactly** if they all hold.
So no stage has to show more than the claim needs, and each file that the checker accepts meets all of them. That is their test on Bald's links.

| Stage | Statement | About |
| --- | --- | --- |
| Selection | `Call.load`, `Gathered.clashes` | Files, definitions, options from files |
| Liveness | `Keeps` | Everything that kept things need is kept, and whole lists of the C runtime |
| Places | `Places` | Addresses that are aligned and apart, and the order in tables such as `.CRT` |
| Contents | `Contents` | Sections with their fields filled in, and their access |
| Base relocations | `Rebased` | Exactly the fields that move with the image |
| Corrections | `Corrected` | The list for data of DLLs in MinGW programs |
| Imports | `Imported` | Slots, jumps, delayed loading |
| Exceptions | `Excepted` | Rows, handlers of i386, and that nothing else uses the memory of sections |
| Tables | `Tabled` | Lists of functions, thread-local storage, the load configuration |
| Exports | `Exported` | |
| Resources | `Resourced` | |
| Headers | `Fronted` | What the command asks for, the entry point, code that nobody can write to |
| Well-formed | `Formed` | Windows accepts the file |

`Pipeline.join` proves the claim for a linker with four steps (select, mark, place, write) from what each step owes (`Pipeline.Correct`). `Meanings` says
what the linker's records stand for, and whoever proves a stage about Bald fills it in. `stages_hold` shows that all assumptions of `join`
can hold at once, for steps made up from the Lean linker. That says nothing about Bald's.

### Bald's records

[PeLinkBald](../verification/PeLinkBald.lean) says how Bald's records are read in the words of the claim. It has two kinds of record in plain types, so that a proof
of one step needs nothing of another but what these say:

- `Selected` is what reading and selection decide: the place of each file in Bald's list of objects, what it read there, and what each name means
  after weak and alternate names (a `Sense`). `Selected.Fits` says that this is the claim's `Link`. Reading and selection owe it (streams 145 and 144).
- `Assigned` is what the layout gives out: the addresses of sections, tentative storage, import slots, jumps and names of the linker's own, and the list of corrections.
  `Assigned.Fits` says that these are the claim's `Image`. Places owes it, and imports for the slots (stream 143). The writers use it.

`Selected.to` and `Assigned.meant` say what Bald computes a relocated field for: an address, a number, or a slot whose value is added at startup. `target_meant` proves that this is
what the claim's `Link.target` asks for. So a proof about fields only has to show that `resolve_target` returns `meant`. `bald` makes the `Meanings` of `Pipeline.join` from the two.

Bald's sections, slots, jumps and the targets of its relocations were compared with this on 2026-12-29, with a build of Bald that prints them: all 97 programs of the corpus
fit, as do 711 random links of `pe_link_claim.py` for all four names. The target of a relocation there is what `resolve_target` returns, and each name had the same one in every object.
The dump doesn't have what Bald chose as a `Sense`, only the address that this leads to.

Things to know:

- `Selected` counts rows of symbols as the claim does, without auxiliary records. The numbers in Bald's relocations count them.
- Bald can leave out a pointer to data of a DLL (`.refptr`), since the import slot does as well. `Assigned.part` then has the address of the slot.
- Import records and the linker's own files have no place in the list. Bald finds slots and jumps by the name of the symbol.
- The claim gives the tentative definition that counts a section of its own, after those of the file. Bald keeps its address apart (`Assigned.common`).
- The hint of an import is where the loader looks for its name first, and the file has to have the one of the library. The helper that loads a delayed DLL looks for the name alone.
  LLD and Bald then leave the hint out, so there it may also be 0 (`sameSource`).
- In an import library of the older kind the slots are sections of its objects, and the claim calls them `Thing.slot`.
- `Fits` is about fresh links (`Assigned.Fits.fresh`). Patched files have jumps where functions were.

### What stays

[PeWalkStage](../verification/aeneas/PeWalkStage.lean) proves the stage `Keeps` of the walk in [bald-pe-section-gc](../crates/bald-pe-section-gc/src/walk.rs)
(`walk_keeps`), under the assumptions below. `kept` is the least that the roots lead to, and the proof says that Bald has reached all of it.
Bald keeps more: call frame records, debug information, or everything without `/opt:ref`. Some of that names functions that are gone, so the claim's
image has no address for it. The layers:

- [PeLinkKept](../verification/PeLinkKept.lean), plain Lean: `Marked` says by Bald's records what stays. If that leads only to what stays (`Closed`) and has the
  roots (`Roots`), the stage follows (`Marked.keeps`). Exception rows and resources count as reached but have no place of their own (`Link.remade`).
- [PeLinkWalked](../verification/PeLinkWalked.lean), plain Lean: the graph of the walk (`Walked`), and `Marked` from a closed walk.
- [PeWalkRun](../verification/aeneas/PeWalkRun.lean): when the jobs of a scope have ended, the marks are closed (`scope_exact`), for the translated `visit` and
  `expand` and any number of workers. What a worker hears from the marks is arbitrary, except that a mark is found set only if a worker set it or
  it was set before. That is enough, so the proof needs no order of the steps. [PeWalkRows](../verification/aeneas/PeWalkRows.lean) proves the list of associated sections.
- [PeWalkStart](../verification/aeneas/PeWalkStart.lean): what the walk starts with, by [start.rs](../crates/bald-pe-section-gc/src/start.rs). `sections` gives each
  section of an object that has no COMDAT role or, for GNU `ld`, a name that its scripts keep. `queue` adds the sections of names, and `fixed` has those
  that every link asks for. [PeKeepNames](../verification/aeneas/PeKeepNames.lean) proves that Bald's list of names for GNU `ld` has all of the claim's (`scriptKeeps`).
- [PeLinkLookup](../verification/PeLinkLookup.lean), plain Lean: the search for a name in the walk's tables (`Lookup.Finds`). It finds the section that the
  link means (`Lookup.agrees`) if each row is right. [PeBindSearch](../verification/aeneas/PeBindSearch.lean) proves that `Bindings::resolve` does this
  search, and [PeNameChains](../verification/aeneas/PeNameChains.lean) that it finds the end of any chain of names, also of a long one, whose ends it remembers.
- [PeLinkFallback](../verification/PeLinkFallback.lean), plain Lean: a weak name means what its fallback means (`Weakly.same`). So the rows for weak names are right if
  each has the fallback of the definition that counts (`Lookup.weak_rows`). [PeWeakClaim](../verification/aeneas/PeWeakClaim.lean) proves this of the table that
  `bald_pe_weak::Selection` makes (`weak_table`), if the aliases of a name are the weak definitions that the claim has of it (`Tells`).
  [PeWeakGnu](../verification/aeneas/PeWeakGnu.lean) does so for links called `ld`, where the first alias of a name counts (`insert_groups_gnu`, `weak_table_gnu`). It leaves out links
  with objects from link-time optimization or automatic imports. [PeWeakHeard](../verification/aeneas/PeWeakHeard.lean) proves that condition (`heard_tells`), if
  the aliases of each object are the weak rows that the Lean linker reads there (`Shown`) and Bald has the objects in the order of the link (`Lined`).
- [PeLinkChosen](../verification/PeLinkChosen.lean), plain Lean: for a name that nothing defines, the Lean linker's choice is the contest between its weak definitions in
  the order of the files (`Resolved.Built.weighs`), and the winner leads to its fallback by name (`weakly_chosen`). The files that it makes for `/alternatename` take part.
- [PeLinkAlternate](../verification/PeLinkAlternate.lean), plain Lean: if a name in use is in none of the walk's other tables, the Lean linker gave it an alternate name, and Bald's
  row leads on to a name that means the same. So `Lookup.Fits` holds for all rows if Bald has read what the files say (`Lookup.Hears.fits`). This needs that each object of a link
  comes from the command or is one that the Lean linker makes, which [PeLinkOrigins](../verification/PeLinkOrigins.lean) proves (`Resolved.choose_origins`).
  [PeAlternateRows](../verification/aeneas/PeAlternateRows.lean) proves that `drop_dead_pointers` keeps the rows that this takes (`keeps_pairs`).
- [PeBindRows](../verification/aeneas/PeBindRows.lean): what `retain_reachable` puts in those tables. A symbol defines its name in a section only if selection kept
  that and the symbol doesn't lead a copy that was replaced (`define_exact`). Of several definitions the first in a section counts (`add_exact`,
  `section_exact`). The table of imports has the names of all records (`imported_exact`), and an alternate name of a pointer stays only if it leads to
  something that is defined (`drop_exact`, `known_exact`).
- [PeWalkRoles](../verification/aeneas/PeWalkRoles.lean): the role that `bald_pe_comdat::roles` gives each section of an object (`roles_exact`). One that is no COMDAT
  has none. One whose definition names a parent goes with that. One without a leader, such as `.pdata$F` from GCC, goes with the first `.text$F`. So what
  a section goes with in the claim, it goes with for Bald (`Right.parent`).
- [PeLed](../verification/aeneas/PeLed.lean): a definition without a leader, as assemblers write them for unwind information. `led` gives the section a group with
  its own name if no symbol of the object leads it (`unled_follows`), so that the suffix of the name can say what function it goes with. That holds after any
  number of definitions, with the table of leaders that `led` makes once (`table_exact`).

[PeWalkExample](../verification/aeneas/PeWalkExample.lean) shows that all assumptions hold together: it runs the translated code for the link of two objects in
[PeWalkLink](../verification/aeneas/PeWalkLink.lean), with an entry point, a call into the other object, a weak name, a function in a group with its exception row and
unwind data, and a list of the C runtime in both. [PeWalkTotal](../verification/aeneas/PeWalkTotal.lean) gives the scope for any small graph, with one worker.

What it assumes:

- **Rayon and atomics:** a scope runs each of its jobs to the end, and of those that set a mark, one alone hears that it is new. `Walk::take`,
  `Shared` and `Spawner` connect the proved functions with them, and are read, not proved.
- **Parts of the start** (`Began`, `Asks`): `retain_reachable` calls `sections` for each object and `queue` for all names, with those of `fixed`, the exports and
  `/include` among them. The driver puts the function that loads DLLs late there. For ARM64EC, which the claim doesn't have, the walk runs again
  for the entry thunks.
- **Rows of names** (`Lookup.Hears`): the walk looks names up in tables of its own, before the link gives them their meaning. They have to have what the objects and
  import records say of each name, and each pair of `/alternatename`. The definitions of a name that count have to be in one section, the one that it means
  (`first_right`). `NameMap` has to add the definitions of a name in input order, and a symbol's ID has to stand for its name. For GNU `ld`, each name that is imported automatically has to have a weak row.
- **Reading** (`Reads`, `Fits`, `Known`): the objects, symbols and roles are those of the files.
- **Roles** (`Read`, `Suffixed`): Bald notes the definitions that the Lean linker reads, which `CoffGroups` proves in most cases. LTO
  selected nothing. For a definition that has no leader in the claim, no symbol leads the section for Bald either (`Alone` in `PeLed`). The name of a function leads to its first `.text$` section. In 384 real links that was so for
  all 113,727 sections in question (2026-12-30).
- **Selection** (`Graded`, `Whole` and `chosen`, `company`, `functions` of `walk_keeps`): the copies that count are the same, and a copy that lost still goes with the
  same section. Nothing refers to a local symbol of such a copy. This is only about lists of the C runtime that are in use and rows of functions that
  stay: Bald drops others whole, such as the tables of control flow guard.
- **Places for names** (`Planned`): slots, jumps, pointers and tentative storage for the names in use.
- **Inputs** (`Apart`, `Rowed`, `Means`): no code needs the place of exception rows or resources, rows are written with addresses of sections, and what is
  used is defined. Bald reports undefined names after the walk.

A patched Bald printed its start, marks, roles, names and tables on 2026-12-30, for the 236 real links of the corpus and 914 random ones. The assumptions about the
start, marks, tables, exception rows and inputs held in all of them, and so did `Lookup.Fits`: for about 37,000 names in the real links that mean a section, 48 of which are
found through others. In the random ones it was 455 of 5,400. Not compared are the numbers of `Reads`.

**`ld --gc-sections` keeps less.** GNU ld drops a section that nothing refers to, also if it belongs to a table that the program made itself, such as `.fuzz$b`
beside a used `.fuzz$a`. Bald does the same under the name `ld`. The claim wanted all members or none until 2026-12-29, and so called GNU ld's own
file wrong. Now a member has to stay there if something refers to it, or if GNU ld's scripts keep it (`scriptKeeps`: the `KEEP` patterns of
i386pep and i386pe, from `ld --verbose` of 2.41.90). For other names, and without the option, the claim is as strict as before.
[pe_link_meaning.py](../verification/pe_link_meaning.py) tests each pattern.

### The headers stage

`headers_stage` in [PeHeaderStage](../verification/aeneas/PeHeaderStage.lean) proves `Fronted` of `write_headers`, for every machine, DOS program and number of sections. It
builds on `headers_exact`, which says where a loader finds each field. Two assumptions remain for other stages:

- `Means`: the options, sections and entry point that the writer gets are those of the command. Reading arguments, places and definitions owe that.
  [PeFrontExample](../verification/aeneas/PeFrontExample.lean) shows that all assumptions hold together, for a program that Bald linked.
- `Finished`: afterwards Bald only changes the time, the place of the symbol table, the checksum and long section names. That comes from reading
  `bald_pe_coff_symtab::append` and `image::finish`, not from a proof. The headers from the writer were compared with those of the finished file on 2026-12-29:
  no other byte differed in the corpus and 281 random links.

It says nothing about whether the writer succeeds, which `writing` in `Pipeline.Correct` asks for.

Other stages need two more facts about the headers. Both are proved of `write_headers`:

- [`directory_read`](../verification/aeneas/PeDirectories.lean): a loader finds each data directory as the writer got it, or empty if it has size zero. The one of the address slots is left out.
- [`regions_read`](../verification/aeneas/PeSections.lean): the regions are the planned output sections in the order that the writer got, with the planned address, size and place in the file.

### From the command to the headers

[PeLinkHeadings](../verification/PeLinkHeadings.lean) has what a command, a definition file and `.drectve` ask of the headers in plain types (`Headings`): sizes, versions, base,
machine, subsystem and the switches. It is proved for `lld-link` and `link.exe` from both sides:

- **The Lean linker.** `line`, `defined`, `all_said` and `finished` follow its job through the options, the definition file and the objects. `ends` says what the job has when the
  addresses are given out, and `Ends.asked` that headers written from these settings are what the claim asks for.
- **Bald.** `command_exact` in [PeOptions](../verification/aeneas/PeOptions.lean): each option that the Lean linker takes does the same to Bald's `PeArgs`, in any order and number.
  A size that is too large stays an error unless a later option replaces it (`Sized`). `settled` in [PeSettle](../verification/aeneas/PeSettle.lean): `bald_pe_image_settings::settle`
  joins them with the file and the objects as LLD does. `asked_for` puts both together and gives most option fields of `Means`.

What it takes for granted, so what is left:

- The loop in `bald-args-pe-options` that cuts an argument into its name and value and calls `option` or `choice`.
- That `ImageSettings` has what the objects say (`Said`), and `DefinitionFile` what the file says (`Filed`).
- The options of `ld.lld` and GNU ld.
- The subsystem that `lld-link` finds from the names of functions if nothing gives it.
- `/fixed` with `/dynamicbase` is refused, and `/appcontainer`, `/driver:wdm` and `/integritycheck` are not given.

[pe_link_headers.py](../verification/pe_link_headers.py) tests all of it with random options, definition files and directives for all four names. LLD, GNU ld, Bald and the Lean linker have to take
the same commands, and the checker has to accept each file. It found rules that the Lean linker or the checker had wrong, such as which of a definition file, `.drectve` and the command wins, and none in Bald.

### Reading an object

`object_exact` in [CoffReads](../verification/aeneas/CoffReads.lean) is about the three steps of [`CoffObject::parse`](../crates/bald-coff/src/lib.rs), for ordinary objects and for those with 32-bit section
numbers (`/bigobj`): if both Bald and `readObject` accept a file of less than 4 GiB, they have read the same (`Object`).
[CoffObjectExample](../verification/aeneas/CoffObjectExample.lean) runs both on a small one with a long section name, a relocation, an auxiliary record and a declared section.

- **Header:** the same machine and number of sections.
- **Symbols** (`Known`): each symbol of the Lean linker is at its row in Bald's table, with the same value, section and storage class, and `symbol_name` gives its name ([CoffSpelled](../verification/aeneas/CoffSpelled.lean)). The rows between them are marked as auxiliary.
  [PeLinkChain](../verification/PeLinkChain.lean) has the rows as a list.
- **Index** (`Object.index`, [CoffIndex](../verification/aeneas/CoffIndex.lean)): Bald's index lists the external symbols, the undefined ones that need a definition, and the weak ones, and says whether there is common storage.
  That is what selection and liveness look at. If a symbol declares a section, as in Microsoft's import libraries, Bald makes the index again later, with the same result (`index_again`).
- **Sections** (`Section`): the same name, also a long one from the string table, flags, alignment, size and contents, and Bald's iterator gives the relocations of the Lean linker in order.
- **Declared sections:** a symbol of class 104 without a section gets an empty one after those of the file, in both. The proof showed that the Lean linker gave all of them four-byte alignment. LLD and Bald only
  add the bits for that to the flags, so `0xc0400040` gives 64 bytes. The Lean linker does this now, and `declarations` in [pe_link_meaning.py](../verification/pe_link_meaning.py) tests it.
  LLD refuses to use a declared section whose name starts with a slash, and the Lean linker refuses such an object. Bald accepts it.

- **COMDAT groups** ([CoffGroups](../verification/aeneas/CoffGroups.lean)): Bald's list of definitions has an entry for each section with a group, in the order of the file, with the same selection and the same
  checksum or parent (`Says`). If the next symbol is in the section, it leads the group in both. Otherwise Bald looks for a leader when it chooses, which is not part of this.
  [PeLinkGroups](../verification/PeLinkGroups.lean) says which row the Lean linker takes. If a symbol declares a section, Bald makes the list later from the finished symbols, and
  [CoffAgain](../verification/aeneas/CoffAgain.lean) proves that it is the same.
- **Features** ([CoffFeatures](../verification/aeneas/CoffFeatures.lean)): `CoffObject::features` has the value of `@feat.00`. If there are several, the last absolute one counts, as in LLD. Bald joined all of them.
- **Weak symbols** ([CoffWeak](../verification/aeneas/CoffWeak.lean)): the same fallback and the same way to look for the name.

Bald counts a definition only if its value and type are zero, as compilers write it, and the Lean linker doesn't look at either. `groups` says so.

What is left before `Selected.Fits.same` follows:

- The lists of exception handlers and of `/guard:cf`, which [bald-pe-security](../crates/bald-pe-security/src/lib.rs) reads for its tables.
- Files of 4 GiB and more, which the proof leaves out.

### Reading a library

An import library has a short record for each function of its DLL. `import_exact` in [ShortImport](../verification/aeneas/ShortImport.lean) says that Bald reads one as the Lean linker does, if both accept it: machine, library,
symbol, whether it is code or data, and the name or number that the program asks the DLL for. Bald reads an ARM64EC record by its plain name, which the Lean linker doesn't know.

`member_exact` in [ArchiveTables](../verification/aeneas/ArchiveTables.lean) is about one header of an archive that isn't thin: both take it for a table of the archive itself or for a member with the same bytes, and go on
at the same place. It asks that the header is as tools write it, padded with spaces and without the long names of BSD tools. It says nothing of a size that isn't plain digits with spaces behind them, which `spelled_size` reads. `contents_exact` in [ArchiveContents](../verification/aeneas/ArchiveContents.lean) says that both
take a member for an object, or both for an import record.

What is left:

- The loop over the headers in `bald_coff_archive::walk`, which also reads the symbol index, and thin archives.
- The options of a `.drectve` section that ask for libraries.
- Definition files. The Lean linker reads them as LLD does, by rules of their own (below), and tests compare them.
- `-export` in the objects of a MinGW link, which Bald reads with other code.

### Reading `.drectve`

An object can ask for exports, libraries and more in the text of a `.drectve` section. `options_exact` in [DirectiveReads](../verification/aeneas/DirectiveReads.lean) says that `bald_coff_directives` finds the options in a text that the
Lean linker finds, in the same order and each with the same name and value. It asks nothing of the text. [DirectiveTokens](../verification/aeneas/DirectiveTokens.lean) does one word: Bald goes over whole runs of bytes and copies
a word only if quotation marks need it, and the Lean linker goes one character at a time. The proof is about Bald's plain search for the end of a run. A test compares the one with SSE2 to it.

Bald looks for some kinds of options in every object, so it keeps a table with the kind of each. `kind_exact` in [DirectiveNames](../verification/aeneas/DirectiveNames.lean) says that a name means the option with that name in lower case, as
in the Lean linker, and `lookup_exact` that a search gives the place and kind of each option that was asked for, in order.

`request_exact` in [ExportWords](../verification/aeneas/ExportWords.lean) is about the value of `/export`: if both take it, they agree on the name, the symbol or the name in another DLL that it stands for, the ordinal, whether it has only that, and
`DATA`, `CONSTANT` and `PRIVATE`. The Lean linker takes no `EXPORTAS`. Ordinals can have the prefixes of C there, `@010` is 8 ([OrdinalWords](../verification/aeneas/OrdinalWords.lean)). In a definition file that is so for GNU ld, and LLD reads 10.

[DirectiveValues](../verification/aeneas/DirectiveValues.lean) is about other values. `/alternatename`, `/merge` and `/failifmismatch` take `A=B`. `pair_exact` says that `key_value` finds the same two sides as the Lean linker, or that both find none:
the first equals sign counts, and neither side may be empty. `alignment_exact` says that Bald takes each `/aligncomm` that the Lean linker takes, for the same name and alignment, if the name does not start with a quotation mark. The Lean linker takes no
logarithm above 30, for which LLD shifts out of its number. The Lean linker refuses `/section`. The libraries that objects ask for are not proved yet.

If an object has several such sections, LLD obeys only the last and GNU ld only the first (`ObjectFile.words`). `options_exact` in [CoffOptions](../verification/aeneas/CoffOptions.lean) says that Bald
keeps the options of all of them in order and uses those of the last: it makes one list for each text that the Lean linker has. A section that only a symbol declares does not count. Bald took it for the last one, so that the
options of the object were lost. What Bald does under GNU ld's name is tested, not proved.

### Definition files

[PeLinkDefinition](../verification/PeLinkDefinition.lean) reads a module definition file (`.def`) as LLD does, and `Definition.parse` as GNU ld does. The two have different rules, and the Lean linker used GNU ld's for both.
Under LLD's, a quotation mark in the middle of a word belongs to the word, an ordinal is decimal and has 16 bits, `==` gives a name that only the import library has, and the words of the file are case-sensitive.
The Lean linker refuses what it does not support: `EXPORTAS`, `==`, and a second `NAME` or `LIBRARY`, after which LLD gives the DLL and its import library different names.

The test `definitions` of [pe_link_meaning.py](../verification/pe_link_meaning.py) compares it with LLD and Bald. Bald refused a `VERSION` with nothing after the dot, which is 1.0 for `1.`, and took `a.b=a.b` for a name in another DLL
instead of a symbol. Both are corrected.

### Base relocations

[PeLinkRebase](../verification/PeLinkRebase.lean) reduces the stage to the list of places that Bald collects while it writes the file. `rebased` says that the stage holds if:

- `Selected.Fits` and `Assigned.Fits` hold, [as above](#balds-records).
- `Collected`: the list has every field whose value moves with the image, with its type, and none that doesn't move.
- `Covered`: every section with fields belongs to an object in Bald's list or is a pointer that Bald makes. Reading and selection owe it.
- A loader finds what is in the list. [`loader_finds_sites`](../verification/aeneas/BaseBlocks.lean) and [`build_reloc_refines`](../verification/aeneas/BaseSort.lean) prove it of the writer.

`collected` gets the second one from smaller parts: each section adds what its fields need, everything else in the list is elsewhere (slots, jumps, tables), and `Lone`, which says that no two fields
at one address disagree. Places that overlap are only those that ICF has folded.

`swept_collected` joins the sections: the list is right if Bald goes through all sections whose fields count, one copy of each that ICF has folded, and each adds `Link.adds` for its fields.
`Sweeps` says what that takes. Bald also writes sections that the claim gives no address: exception rows, and what nothing needs in a link without `/opt:ref`. So `Sweeps.agree`
only asks that Bald computes the same as the claim where both have a field. `swept_agree` gives it for sections with an address.
`section_filled` in [FieldSection](../verification/aeneas/FieldSection.lean) proves of one section that it adds `Link.adds`. Three parts of the way through all sections are proved, in [KeptSections](../verification/aeneas/KeptSections.lean) and [SectionLoop](../verification/aeneas/SectionLoop.lean):
- `kept_gives`: `Placements::kept` gives the sections that the image keeps, each once and with its place. They ascend (`sections_ascend`).
- `jobs_visited`: `object_jobs` goes through what the image keeps of an object, in order. It hands on each section once, unless the section is folded or has no bytes in the file.
- `lists_joined`: `concat` puts the lists of the workers one after the other.

Still open: `relocations::apply` around them.

A patched Bald printed the sections that it writes on 2026-12-30. `Sweeps` held for the 236 real links of the corpus and 995 random ones. Of 293,762 sections in the real ones the claim gives
187,251 no address, and none of their fields was at the place of another. The comparison showed that a file that itself defines `__CTOR_LIST__` or a bound of the correction list
used its own empty one in Bald, where LLD and GNU ld give it the linker's. That is fixed.

**What a section adds** is the loop in [`apply_fields`](../crates/bald-pe-fast-reloc/src/fields.rs), which `apply_section` calls. [FieldLoop](../verification/aeneas/FieldLoop.lean) proves of it:

- Each relocation is done once and in order, by a short form or by the caller (`fields_each`). This also serves the stage of contents.
- The list grows by what the relocations need, if the caller's `find`, `short` and `apply` do what they should for one relocation (`fields_moves`).

The caller is `Fields` in [relocations.rs](../crates/bald-pe-image-relocations/src/relocations.rs). [It gives each relocation the plan of its symbol and type](#one-field). Still to prove, the first by
[stream 146](lean-linker-roadmap.md#stream-146-pe-contents):

- `apply` adds the base relocation of its field, [as is proved](#one-field) (`moves`), unless the name is discarded or the target needs a thunk.
- `apply` in relocations.rs goes through exactly the sections that are in the file, at their addresses, and joins their lists.

**What else is in the list:**

- For DLLs that are loaded late, [their own places](../verification/aeneas/DelayLists.lean) (`moved_adds`).
- The address in each i386 jump (`write_imports`), and pointers of local imports that hold an address in the image (`LocalImports::write`). Neither is proved. Both wait for
  [stream 157](lean-linker-roadmap.md), since Aeneas can't translate all of these functions yet. The claim counts such pointers as fields, and `cell_adds` in PeLinkRebase says what they need.

`aside_elsewhere` in PeLinkRebase gives what `swept_collected` asks of the rest of the list, if no section of an input lies where the layout puts jumps, slots and tables.

A patched Bald printed its list on 2026-12-29. `Collected`, `Covered` and `Lone` held for all programs of the corpus and 381 random links, and the loader found the same places.

A pointer for `__imp_NAME` where the name is a plain number, or is weak and nothing defines it, must stay as it is. LLD relocates it, and Bald did too until 2026-12-29.
The claim is only about the plain numbers there: with a weak name `Gathered.beyond` leaves the link out, since the pointer needs a definition.

### Corrections

`corrected` in the same file says that this stage holds if `Corrects` does: the list for MinGW's startup code (`Assigned.corrections`) has every use of a DLL's data that its file doesn't know to be such, with the slot
and the width, no field twice, and its two names lead to it.

- [CorrectionRows](../verification/aeneas/CorrectionRows.lean) proves that [`write_corrections`](../crates/bald-pe-fast-reloc/src/corrections.rs) writes the version of the format and then all of its rows in order.
  `corrections_read` in PeLinkRebase proves that the startup code reads those words back as the rows.
- `Link.Made` finds the list if the program uses both of its names, `__RUNTIME_PSEUDO_RELOC_LIST__` and `__RUNTIME_PSEUDO_RELOC_LIST_END__`, as MinGW's startup code does. A program that uses only one can't go
  through the list, so then there must be nothing to correct. Until 2026-12-30 the claim called every such file wrong. `owned` in pe_link_claim.py has programs with one name and with both.
- Not proved: that `reserve` and `write` of [`bald_pe_pseudo_reloc::Table`](../crates/bald-pe-pseudo-reloc/src/lib.rs) give it each use once, with the right slot and address.

### Exception rows

Bald copies the row sections (`.pdata`) next to each other, fills in their fields and then sorts the whole table. So such a section has no address in the claim's
`Image`, and [PeLinkRowed](../verification/PeLinkRowed.lean) reduces the stage to the table before the sort (`excepted`). It assumes:

- `Places` and `Formed`, and that the link is fresh.
- `Rowed`: the table has a row for each function that has an address and a row in its object, with the addresses that the relocations there ask for. Any other row is
  for the code that loads a delayed DLL. Contents, places and liveness owe that together.
- `Clear`: import slots, corrections, base relocations outside of input fields and the linker's own functions are apart from all sections of the inputs.
  `Laid.clear` in [PeLinkApart](../verification/PeLinkApart.lean) proves it from the layout if Bald has a place of their own for each of these (`Laid.Holds`).
  `Laid.clear_added` in [PeLinkHeld](../verification/PeLinkHeld.lean) takes for slots and functions that they are inside a table or code of the linker (`Laid.Table`), or that the slot is a section of a member
  of an older import library (`Laid.Member`). Such a section has to be writable, as in the libraries of MinGW and llvm-mingw.
  [DelayHeld](../verification/aeneas/DelayHeld.lean) proves the first for the slots of all DLLs and for the pointers of late DLLs that move with the image, if the layout has places of their own for the parts of Bald's plans.
- `Link.Ruled`: the inputs relocate rows with the image-relative type only. The Lean linker refuses others.
- `Handled` for i386, which follows from [the table of handlers](#tables-of-the-c-runtime).

`exceptions_stage` in [PeExceptionStage](../verification/aeneas/PeExceptionStage.lean) proves the stage for x64 and ARM64 from `Rowed` and `Clear` for the table that
[`exceptions::write`](../crates/bald-pe-image-metadata/src/exceptions.rs) gets. `write_sorts` in [ExceptionSort](../verification/aeneas/ExceptionSort.lean) says what this function does:
it always returns, sorts the rows by address and changes nothing else, whatever the schedule of the sort. The proof is about links that keep no order from an earlier one (`reuse`).
Reading the headers gives the rest (`Finished`): the directory and the section are where the function was told, and nothing writes to the table later.

**`Rowed`** follows from what Bald keeps, where it puts row sections and what it writes there (`RowTable.rowed` in [PeLinkRowsKept](../verification/PeLinkRowsKept.lean),
`table_rowed` for the bytes that `exceptions::write` gets). `RowTable` is owed by Bald's code:

- Each row section that stays is somewhere in the table, whole, and nothing else is but the linker's own rows. The places owe it.
- Each of its fields has the number for what Bald takes it to lead to, as [the contents](#contents) say of any field, and no sum leaves the range of addresses.

A row section stays exactly if one of its functions does: that comes from [what is marked](#what-stays) (`Marked.Roots`, `Marked.Closed`), so rows lead only to what has an address. `strip` can remove the
symbols that name a COMDAT group, as in Debian's `libstdc++.a`. LLD drops the rows of such groups. Bald and GNU ld keep them, and `loose` asks for that, since the roots don't.

`Link.RowsTidy` says what row sections of the inputs look like: whole rows, one relocation for each number at most, none at another place, and one for the start of each function. All 37,230 row sections of
the 182,449 objects for x64 and ARM64 on the machine of this proof are like that (MinGW, LLVM-MinGW, Rust and the corpus, 2026-12-29).

On 2026-12-29 a check of the finished files found `Rowed` true for all 186 files of the corpus for x64 and ARM64, 93 with each layout.

### Tables of the C runtime

[PeLinkTabled](../verification/PeLinkTabled.lean) reduces parts of the stage to Bald's records:

- `tables_listed`: the lists of functions are right if `Places` holds and any gap in a list is zero (`Link.Blank`).
- `directed`: the directory for `_tls_used` or `_load_config_used` is right if it is what Bald's own meaning of the name gives. It takes `Selected.Fits`, `Assigned.Fits`, `Keeps` and `Places`.
- `handled` in [PeLinkHandled](../verification/PeLinkHandled.lean): Windows accepts every exception handler of an i386 program (`Handled`) if the table of handlers is right (`Registered`): it has the address of each
  handler that is in the image, and the load configuration leads to it. That is for a load configuration with a field for the list. Without one, `Handled` only asks that Windows finds no list.

- `threaded_stage` in [PeLinkThreaded](../verification/PeLinkThreaded.lean): thread-local data are in the template (`Threaded`). It takes the stages of liveness, places and contents, and
  the directory. The loader reads the two ends that the fields of `_tls_used` ask for (`lead_word`), and the order of the table puts every section between them.
  It assumes that the alignment in the directory is enough, that parts have addresses above zero (`positive`), and that the image fits the address space (`room`).
  [PeLinkMembers](../verification/PeLinkMembers.lean) says which sections are members of a table (`tables_mem`).

- `enough` in [PeTlsStage](../verification/aeneas/PeTlsStage.lean): it is, for each section that [`largest`](../crates/bald-pe-tls-alignment/src/lib.rs) counted, if `characteristics` wrote the
  field. Full links and relinks use the same two functions. In full links [`placed`](../crates/bald-pe-tls-alignment/src/lib.rs) looks for the sections of an object, and `enough_placed` says that it leaves out
  no thread-local section that is in the image. `enough_written` in [ThreadEnough](../verification/aeneas/ThreadEnough.lean) says it for the writer itself, `set_tls_alignment`, and all objects. It assumes that the
  directory is inside the initialized bytes of its section (`Room`), which `tls_directory` checks first. That the flag for objects with such sections (`SectionFamilies::TLS`) is right is read off the code.

- `registered` in [GuardStage](../verification/aeneas/GuardStage.lean): `Registered` holds for the table that [bald-pe-guard-rows](../crates/bald-pe-guard-rows/src/lib.rs) makes. It has every address
  that the entries of the objects resolved to, in order and once each (`add_all`, `finish_sorts`), and the file stores it (`store_rows`). It assumes that

  - `resolved`: the entry for each handler resolves to the handler's address. `handlers_found` in [PeLinkRegistered](../verification/PeLinkRegistered.lean) gets it from the entries for the symbols that
    objects register. For a symbol that goes by its name, `target_rva` in [`Security`](../crates/bald-pe-security/src/lib.rs) runs `guard::search`, and what that returns is
    the address (`search_right` in [GuardSearch](../verification/aeneas/GuardSearch.lean)). It runs before weak names are published, so it finds their local fallbacks itself. Assumed are `Tables.Fits` for
    those tables, that a symbol's own section has its place, and that the search misses no name with a meaning.
    On 2026-12-29 Bald and LLD listed the same addresses for handlers that are local, in another object, weak, renamed by `/alternatename` (also through a weak name), in a COMDAT group that
    two objects have, imported, or removed as unused.
  - `config`: the two fields of the load configuration have the address and the number of rows. The contents owe that, for the names `___safe_se_handler_table` and `___safe_se_handler_count`.
  - `asked`: the header doesn't say that the program has no handlers.

### Places

[PeLinkPlaced](../verification/PeLinkPlaced.lean) reduces `Places` and `Assigned.Fits` to one plain description of Bald's layout, `Laid`: the address and size of each output section, and
for each thing the output section and the offset there. `Laid.placed` assumes:

- `Selected.Fits`, and that the claim's `Link` keeps what has a place (`keeps`).
- `Sound`: everything lies in its output section at a multiple of its alignment, apart from everything else with a size, unless ICF gave two equal read-only sections one place.
- `Needs`: a place has the size of the section and is at least as aligned, only read-only sections share one, and a pointer to data of a DLL that is left out has the address of the slot that it stands for.
- `Kinds`: local pointers and tentative definitions have a section of their own in the claim. `kinds` in [PeLinkKinds](../verification/PeLinkKinds.lean) proves it from how the claim gives them their sections
  (`lowered`) and from its walk, which makes one pointer for a name at most (`settle_makes`). It assumes that Bald reads as many sections of a file as the claim, that no file that was read looks like such a pointer,
  and that the first file is the linker's own.
- `Lined`: the order in tables such as `.CRT`.

A key (`Key`) is a section, tentative storage, a local pointer, a table of the linker, or a section whose bytes don't stay together, such as exception rows. The last two have a place
that nothing else may use, but no `Thing` of the claim stands for them. Slots and jumps come from their tables.

[PeLinkRoom](../verification/PeLinkRoom.lean) has the layout before addresses are known, `Packed`. `Step` lists all that Bald does to it, and `placed` gives the stage: sound offsets, any number of such steps, then addresses.
Each function of Bald only has to be shown to be such a step. The theorems about single functions say what `Step` asks for:

| What Bald does | Step | Theorem |
| --- | --- | --- |
| `offsets_by_output` gives the offsets | the start | [`packed_sound`](../verification/aeneas/PeOffsetsSound.lean), from what discovery owes (`Discovered`). `laid_at` also says that neighbors in the list are neighbors in the file, which `Lined` needs |
| `offsets_in_turn` gives them one by one, for ARM64EC and for an `.idata` in GNU mode | `give`, once for each | [`in_turn`](../verification/aeneas/PeOffsetsTurn.lean), `Turns.steps` |
| `OutSec::append`: common symbols, import thunks, the debug directory, tables in `.rdata` | `give` | [`append_ok`](../verification/aeneas/PeAppend.lean), `Behind.give` |
| `OutSec::append_section`: `/merge`, directories that go to `.rdata`, lists of constructors | `merge` | `section_ok`, `Behind.merge` |
| `OutSec::insert`: import descriptors and slots in the middle of `.idata`, the word in front of a list of constructors, ARM64 range thunks, data ahead of zero storage | `shift`, then `put` | `insert_ok`, `Between.step`, `Between.put` |
| `pack` in `repack_native`, for a section whose new place is worse aligned | `repack` | [`pack_ok`](../verification/aeneas/PePack.lean), `Packs.step` |
| `arrange`: GNU mode sorts native and generated import descriptors, which have one size | `exchange` | [`deal_ok`](../verification/aeneas/PeDeal.lean): the descriptors and their places stay the same, only who has which changes |
| ICF: a copy gets the place of its class's most aligned member | `fold` | [`folds_ok`](../verification/aeneas/PeFolds.lean): it is in the same class and at least as aligned. Assumed: that `strongest` finds the largest alignment of each class (`Strongest`). Threads write to the same words there, which Lean's translation has no meaning for. That both are read-only and of one size is read from the Rust: `eligible` takes no writable section, and classes start with one digest of size, attributes and contents each (`digest` in [bald-pe-icf-candidates](../crates/bald-pe-icf-candidates/src/lib.rs)), and are only split later. Equal digests are taken to mean equal sections |
| `place_in_order` and `place_empty` give the addresses | the end | [`addresses_ok`](../verification/aeneas/PeAddresses.lean) |

Not proved either ([stream 147](lean-linker-roadmap.md#stream-147-pe-places) says what each waits for, and in which order to go on):

- That the driver does nothing else to a section.
- That the threads that write offsets and folded places keep to the contract: each section has one writer, and those without one stay. Given that, [PeWritten](../verification/aeneas/PeWritten.lean) proves that each contribution is
  where its offset says (`Placed.each`), and each folded section where the other one is (`Copied.each`). [PeSlots](../verification/aeneas/PeSlots.lean) proves how Bald finds the placement of a section: it counts the bits before it.
- That it moves the offset of each thing there the way the step says. `Placements::shift`, `join` and `send` do ([PeMoves](../verification/aeneas/PeMoves.lean)): import descriptors, lists of constructors, and `/merge`, one or
  many at once (`Trail.merge`: following all merges at once is the same as one after another). `spread` moves up what is behind each of several breaks, for ARM64 range thunks and the pages of
  ARM64EC code (`far_last`: one more break is one more `shift`). `relocate` gives each thing the place that `repack_native` packed for it.
  [PeSpots](../verification/aeneas/PeSpots.lean) says the same of the number of each section, in the form that the claim's steps have (`shift_place` and so on).
  [PeSteps](../verification/aeneas/PeSteps.lean) puts the objects together: `layout` is the claim's `Packed` for the placements of all objects and for all else that has a place, and each call for all objects is a
  `Step` or several (`shift_step`, `join_step`, `Follows.send`, `spread_all`, `relocate_step`, `fold_steps`), if the sizes of the output sections and the places of all else change along with it.
  Left, until the Aeneas fork can translate them: `destination`, which follows the merges of a section (`send_place` takes its result as given, `trails`), and `shift_but`, which moves zero storage behind new data, but for
  empty sections that mark the end of a table. The first matches an element of a table of options, the second changes what is behind a `zip` that starts with an immutable iterator.
- That discovery goes through the sections of each object by number, and that the lists of the objects are joined in order. Then no section is there twice, and whatever sorts the list keeps it so (`all_ordered`, `once` in
  [PeListed](../verification/aeneas/PeListed.lean)). Each section asks for at least its size and for a multiple of its alignment, as the claim reads them, also if an incremental link leaves room to grow
  (`needs_ok`, `same_align` in [PeNeeds](../verification/aeneas/PeNeeds.lean)). An output section gets the alignment of its contributions with their offsets (`laid_aligned`, `Put.fits`).
- The order in tables. `Rows.lined` in [PeLinkLined](../verification/PeLinkLined.lean) gives `Lined` if Bald's list has the sections of one kind in a table (`Link.seat`) by name and then by file, nothing else in between, and each right behind the one before
  (`laid_at` has that for the offsets). [PeNameSort](../verification/aeneas/PeNameSort.lean) proves the first: `sort_names` is one stable sort by output section, key, whole name and import rank
  (`sort_names_ok`), and that is the order of the names' bytes, also with the groups that GNU mode gives `.CRT` (`names_ordered`). Sections of one name keep the order that discovery gave them.
  [PeOutputNames](../verification/aeneas/PeOutputNames.lean) proves the keys that discovery makes: outside the sections with a standard name such as `.text`, and but for `.tls$AAA` in GNU mode, a key is the name's own, or in GNU mode
  has the number of the list in place of the first byte of `.CRT$` (`keyed_ok`). [PeListed](../verification/aeneas/PeListed.lean): of each object, it lists every kept section once, by number, but for folded ones, and notes the key of
  each long name (`add_ok`, `Lists.ordered`), if its loop goes through the sections by number. [PeRanked](../verification/aeneas/PeRanked.lean): an order file and the
  call graph sort only runs of one output section and name (`ranked_ok`), so the names keep their places (`Ranked.shared_same`), and a table whose sections have equal ranks stays as it is (`Ranked.same`). The call graph ranks only
  code. An order file does change the order in tables, and the claim reads it (`Link.rank`). Left: that the lists of the objects are joined in order, and that merging keeps neighbors.

Layouts by a linker script are outside the claim.

On 2026-12-29 a build of Bald that prints its places was compared with these assumptions (branch `claude/stream-147-dump`): `Sound`, `Needs`, `Rows`, and that sections are aligned and apart. They held for all programs of the
corpus, 1,125 random links and 128 more with common symbols, merges, ICF, local pointers and aligned lists of constructors.

Things to know about the Rust:

- GNU `ld`'s script has the sections of one name together in `.text` and `.data` where Bald until 2026-12-30 mixed some with those of other files in GNU mode: `.jcr`, `.data2`, `.gcc_exc` and `.glue_7*`. A program walks the list in
  `.jcr` up to a null pointer. The keys in `gnu_placement` keep each name apart now.
- For GNU ld the claim has `.tls$AAA` ahead of `.tls`, as in the script (`Link.earlier`). A `.tls$b` comes after `.tls$ZZZ`.
- An empty section can be a marker, such as `.CRT$XCA`. With `/merge:.CRT=.rdata` its offset can equal that of the list behind it, so `repack_native` keeps empty ones ahead, in the order of their names. Until 2026-12-29 a marker
  from a later object ended up behind the first entry of the list.
- An empty output section also gets an address that is a multiple of its alignment, even past a page. LLD refuses such links (#65855).
- A list of constructors that asks for more than the alignment of a pointer starts right ahead of its first entry, not at the start of the section (`RuntimeList`). Until 2026-12-29 its entries lost their alignment.
- Sections sort by a number first, then those of one number by whole names, and only where a name is longer than its number (`sort_groups`). [`sort_by_few`](../crates/bald-bucket-sort/src/few.rs)
  does the first sort without comparing, since there are few different numbers. It gives what any stable sort by them gives ([`sort_by_few_stable`](../verification/aeneas/SortFew.lean)).
  Before 2026-12-29 there were three sorts, one of them by whole names in each comparison. This one takes 10% fewer instructions for a whole static C++ link.
- The address of a section is cheaper to compute than to look up from the last link, so a relink computes it.

### Contents

[PeLinkContents](../verification/PeLinkContents.lean) reduces the stage to what the writers do for each part (`contents`). It assumes:

- `Selected.Fits` and `Assigned.Fits`, [as above](#balds-records), and the stages of liveness and places. So everything that a field leads to has an address.
- `Covered`, as for base relocations: fields are for symbols of their file.
- `Wrote`, for each part: the file has what the writer left there (`Landed`), and the writer went through the fields one after another (`Filled`) and gave each
  the number for what Bald takes it to lead to (`Computed`). What is proved of [`Filled`](#one-field) and of [`Landed`](#a-section-in-the-file) is below.
- `Tidy`, which is about the input: no two fields share a byte, and each relocation type is known.

`Filled` is about the bytes right after the relocations are applied. Bald sorts `.pdata` later, so its parts have no address in `Assigned`, and stream 149 takes `Filled.each` for the rows.

Bald finds a name by a search through seven tables: definitions, numbers, import slots, weak names, jumps and alternate names. [PeLinkNames](../verification/PeLinkNames.lean)
has this search (`Finds`), what each row must mean (`Tables.Fits`), and that it then finds what the name means (`Tables.Fits.finds`).

**Proved about Bald's Rust:** `resolve_target` returns what `Assigned.meant` says, if a relocation has a meaning (`target_right` in
[ResolveMeant](../verification/aeneas/ResolveMeant.lean)). It assumes that Bald's record of the symbol says what the file does (`Symbols`), and that the tables of addresses are right
(`Placed`) for each symbol that a loaded section names.

#### One field

[relocations.rs](../crates/bald-pe-image-relocations/src/relocations.rs) keeps one plan for each symbol and type of a section, and writes every field from its plan. Proved of the Rust:

- `plan` keeps the target that it gets, and gives a short form only for an address in a program for x64 (`plan_run` in [PlanRun](../verification/aeneas/PlanRun.lean)).
- `write` stores the field by the short form, the common form of GNU ld, its narrow types or the general writer, with the numbers of the plan (`write_run` in [WriteRun](../verification/aeneas/WriteRun.lean)).
- Together: **the field gets the number that the table of the Lean linker has for the target, no other byte changes, and the list grows by the base relocation that goes with it**
  (`field_fills` in [FieldWrite](../verification/aeneas/FieldWrite.lean)). A [call that never runs](#calls-that-never-run) may instead get the lowest bits of its distance.
- **Each relocation of a section is done once and in order, from the plan of its own symbol and type** (`section_did` in [FieldSteps](../verification/aeneas/FieldSteps.lean)). A section starts without
  plans, whatever the worker did before (`start_good`).
- **So the section is filled as the claim asks, and its list grows by exactly what its fields need** (`section_filled` and `section_wrote` in [FieldSection](../verification/aeneas/FieldSection.lean)),
  if each relocation is `Ready`.

`ready_of` says when that holds:

- Bald's record of the relocation is the claim's (`Fixup`): type, offset and no addend. Its symbol gets a plan, which is for what the symbol means (`meant` in
  [FieldMeant](../verification/aeneas/FieldMeant.lean), from `target_right` above).
- For the types that depend on an output section, `target_section` gives the section of the claim, with offsets that count from the thread-local template where the target is in it
  (`sections_right` in [FieldHome](../verification/aeneas/FieldHome.lean)). It takes from the layout that the file has each section where Bald has it, under its number (`Laid`). `counted` in FieldExample applies it to a field. SECTION and SECREL to a number have a rule of their own under the name `ld`, and are left out there.
- The program is for x64 or i386, since ARM64 has thunks for branches that are too far (`unrouted` in [FieldRouted](../verification/aeneas/FieldRouted.lean)).
- MinGW's startup code corrects no narrow field. Any other error of the writer stays one (`refused_no` in [FieldRefused](../verification/aeneas/FieldRefused.lean)).
- A call that Bald takes for one that never runs is one.

#### Bytes that no section covers

Gaps between sections, and the storage at the end of one, have to be zero in the file. [PeLinkEdited](../verification/PeLinkEdited.lean) derives that from the ranges that the writers touch (`Edited`): any other byte
is as the file began, so a gap holds zeros (`shows_zeros`). Bald's file begins with zeros, and traps in the code sections and nowhere else (`trapped` in [TrapFill](../verification/aeneas/TrapFill.lean)).
Around a list of constructors it writes one pointer at each end (`pointers` in [SentinelFill](../verification/aeneas/SentinelFill.lean)), and the debug directory only gets its own bytes and those of its record (`directory` in
[DebugFill](../verification/aeneas/DebugFill.lean)), if the entries come first in its plan. The five parts for late DLLs are where the layout has them, with the bytes of the
plan (`late_written` in [LateFill](../verification/aeneas/LateFill.lean)). The sort of the exception rows only changes the table (`table_edited`), and in the thread-local
directory Bald only writes the word with the alignment (`alone` in [ThreadFill](../verification/aeneas/ThreadFill.lean)). The headers end with the section table
(`headers_alone` in [HeaderWrites](../verification/aeneas/HeaderWrites.lean)). When the image is complete, the load flags, the hash in place of timestamps and the checksum only touch their own fields
([HeaderSeal](../verification/aeneas/HeaderSeal.lean)). So does the last pass over fields with the number of a section behind all others
(`sections_alone` in [FinalEdited](../verification/aeneas/FinalEdited.lean)).
Open:

- `apply_section` (stream 146) and the table of base relocations. Each needs `Edited` with its own range.
  ARM64 also has thunks, and ARM64EC its own image.
- Writers that Aeneas can't translate as of 2026-12-30: `zero_storage` in bald-pe-directory-merge and `zero_code_storage`, which only write zeros, `write_imports`, `write_exports`, local import pointers, the tables in
  bald-pe-security and the corrections for MinGW. Stream 157 has a reduced program for each refusal. Bald isn't rewritten for them.
- That these ranges are the places that the layout gave.

A patched Bald printed the rows of its tables on 2026-12-29. They held in 430 random links and all links of the corpus, except for debug information, which the claim doesn't cover.

### A section in the file

`relocations::apply` lets workers write the sections side by side. `section_job` in [relocations.rs](../crates/bald-pe-image-relocations/src/relocations.rs) gives each its place in the
file, and `apply_section` copies the bytes of the object there and writes the fields. Proved:

- **The place is the section's own** (`job_placed` in [FieldPlace](../verification/aeneas/FieldPlace.lean)): its offset in the output section after that one's start, in the file and
  in memory, as long as its bytes and inside the file. A section has none only if the link drops or folds it, or it has no bytes in the file (`job_none`).
- **So `Landed` holds** (`landed` in [FieldLanded](../verification/aeneas/FieldLanded.lean)), if the file has the output section where Bald's record has it and nobody else writes to the
  place (`Owed`).

[FieldExample](../verification/aeneas/FieldExample.lean) has a small import section for which all of this and `ready_of` hold.

Not proved: that `apply_section` copies the bytes and then runs the loop over the fields (stream 146 is at it), that `apply` goes through all sections that are in the file, and that
their places don't overlap.

### Resources

When a program has several resource inputs, Bald merges them into one tree and writes that as an object of its own.
[`tree::write`](../crates/bald-pe-resource-values/src/tree.rs) writes it, and two theorems say what comes of it:

- `write_reads` in [ResourceFill](../verification/aeneas/ResourceFill.lean): if the function succeeds, then every directory, name, language and data entry of the tree is there and leads
  to the next, for the order of GNU `ld` and that of LLD. The words that the linker relocates are exactly those that lead to data.
- `tree_read` in [ResourceRead](../verification/aeneas/ResourceRead.lean): so Windows finds each resource with its data, and nothing else (`Memory.stock`). It assumes that the image has these
  bytes with the relocations applied (`Placed`), that strings come before numbers in each directory, and that numbers have 16 bits (`Fit`).

[`tree::rows`](../crates/bald-pe-resources-read/src/tree.rs) reads the trees of the inputs. `rows_match` in [ResourceMatch](../verification/aeneas/ResourceMatch.lean): if Bald and the Lean linker can both
read the tree of an object, they find the same resources in the same order, with the same size and code page. It assumes that relocations change nothing in the tree but the
words that lead to data (`Apart`), which holds for objects by windres and by cvtres.

[`merge::merge`](../crates/bald-pe-resource-values/src/merge.rs) is between them. It sorts the resources by type, name and language, takes the first of each key, and makes the tree for `write`.
`merge_reads` in [ResourceMerge](../verification/aeneas/ResourceMerge.lean): **if nothing clashes, Windows finds in the finished tree what the claim asks for** (`Link.Stocks`). Each resource of the
inputs is there with its data, and nothing else. It covers the default manifests that others replace, and blocks of strings that are joined under the name `ld` (`merge_joins`).
It assumes that the image has the tree (`Placed`) and that numbers have 16 bits (`Small`). A clash is an error of the link, unless `/force:multipleres` is given.

[`object::wrap`](../crates/bald-pe-resource-values/src/object.rs) puts the tree into an object of its own, which Bald then links like any other. `wrap_reads` in
[ResourceObject](../verification/aeneas/ResourceObject.lean): the Lean linker reads that object as one section `.rsrc` with exactly the tree, and an image-relative relocation for each word that leads to data.
[PeLinkWrapped](../verification/PeLinkWrapped.lean) has its bytes (`wrapped_reads`). So `Placed` follows from the places and contents of an ordinary section.

The data of a resource are where the relocation of its entry leads. The claim puts the resource sections of an object at places of their own and does their relocations; `collected` in
[PeLinkCollected](../verification/PeLinkCollected.lean) says what each byte is then. `data_right` in [ResourceTake](../verification/aeneas/ResourceTake.lean): the bytes that
[`tree::data`](../crates/bald-pe-resources-read/src/tree.rs) takes for an entry are those that the claim finds at its address. It assumes that relocations are for separate fields inside their section
(`Usual`), and that none of them changes the data. Both hold for the objects that windres makes for x64 and i386, and `llvm-cvtres` for ARM64 too (checked on 2026-12-30).

`joined` in [ResourceJoin](../verification/aeneas/ResourceJoin.lean) is about [`coff::object`](../crates/bald-pe-resources/src/resources/coff.rs), which joins these parts: the merge gets every resource
of every input, in order and with its own data, and `object::wrap` gets its tree. There is one message for each clash, and the link stops if there is any, unless `/force:multipleres` is given.

Open: that `read` in [bald-pe-resources-read](../crates/bald-pe-resources-read/src/lib.rs) takes the relocation at each entry and the section of its symbol. Aeneas refuses its lookup so far:
an `impl Trait` around another one whose type has a closure in it.
A single resource object isn't merged, and is only about contents.

### Bald's functions

The driver is `link_inner` in [bald-pe-driver](../crates/bald-pe-driver/src/lib.rs) and `link_output` in [bald-pe-write-link](../crates/bald-pe-write-link/src/lib.rs).

| Stage | Functions of Bald | Theorems |
| --- | --- | --- |
| Selection | `bald_pe_driver_load::load`, which calls [`walk_with_optional`](../crates/bald-pe-extract-queue/src/lib.rs), `bald_pe_weak::Selection` and `bald_pe_comdat_select::select_comdats` | [Options](aeneas.md) one by one (`Pe*` in [the catalog of arguments](../scripts/crates-aeneas-args.toml)). [Header options](#from-the-command-to-the-headers) and [objects](#reading-an-object) as the Lean linker reads them. None for the choice of files or definitions |
| Places | `bald_pe_section_placement::place`, [`offsets_by_output`](../crates/bald-pe-section-offsets/src/lib.rs), [`place_in_order`](../crates/bald-pe-image-section-layout/src/addresses.rs) | [Offsets](../verification/aeneas/PeOffsetsSound.lean), [addresses](../verification/aeneas/PeAddresses.lean) and [what is left](#places). [Numbers of sections](../verification/aeneas/SectionNumbers.lean) and [the section at an address](../verification/aeneas/SectionAt.lean) |
| Liveness | [`retain_reachable`](../crates/bald-pe-section-gc/src/gc.rs) and [the walk](../crates/bald-pe-section-gc/src/walk.rs) | [The walk](#what-stays), in parallel, and what it starts with |
| Contents | [`apply_section`](../crates/bald-pe-image-relocations/src/relocations.rs), `bald_pe_resolve_target::resolve_target`, `bald_pe_reloc_field::apply` | [Each relocation type](../verification/aeneas/PeRelocApply.lean): formula, range and bytes. [Fast forms](../verification/aeneas/FastRelocs.lean) and [jumps](../verification/aeneas/FastThunks.lean). [One field](#one-field) from its target on |
| Base relocations | `apply_section`, `bald_pe_write_reloc::build_reloc` | [A loader finds exactly the places in the list](../verification/aeneas/BaseBlocks.lean). [What the list has to be](#base-relocations) |
| Corrections | `bald_pe_pseudo_reloc::Table` | [The rows in the file](../verification/aeneas/CorrectionRows.lean), not their choice. [The range of a field](../verification/aeneas/PseudoField.lean) |
| Imports | `bald_pe_import::plan` and `write`, `bald_pe_delay_import::plan_for` and `write` | [The tables from the needed imports](../verification/aeneas/ImportGranted.lean), also for [delayed DLLs](../verification/aeneas/DelayGranted.lean), [which there are](../verification/aeneas/NeededGranted.lean), [what the jumps](../verification/aeneas/ThunkJumps.lean) and [the code for delayed DLLs](../verification/aeneas/LateCode.lean) do, and [how the stage follows](../verification/PeLinkImported.lean) (`imported`), also [for MinGW's older libraries](../verification/PeLinkOlder.lean) (`older_imported`). None for the uses that lead to an import |
| Exceptions, tables | `exceptions::write` and `tls` in [bald-pe-image-metadata](../crates/bald-pe-image-metadata/src/metadata.rs) | [The order of the rows](#exception-rows). [Rows of delayed DLLs](../verification/aeneas/DelayLists.lean). [The thread-local directory](#tables-of-the-c-runtime) |
| Exports | `bald_pe_write_exports::plan`, `bald_pe_export::encode` | [The table from its entries](../verification/aeneas/ExportRead.lean), and [which entries there are](../verification/aeneas/ChosenExports.lean), also with [definitions that nobody named](../verification/aeneas/ChosenAutomatic.lean) and [with `--kill-at`](../verification/aeneas/ChosenKillAt.lean). Not yet which definitions these are, and how targets are spelled |
| Resources | [`build_inputs`](../crates/bald-pe-resources/src/resources.rs), `tree::write` | [Reading the trees, merging them and writing the result](#resources). Not yet the code between |
| Headers | [`write_headers`](../crates/bald-pe-write-headers/src/lib.rs) | [The stage](../verification/aeneas/PeHeaderStage.lean) |

Tried with the Aeneas pin 92fc2af12b on 2026-12-29, with the types of other crates (`--include`):

- **Translates as it is:** `target_section`, which gives the section of a relocation's target.
- **Doesn't translate:** `number_sections` ("Could not match the contexts").
- **Not known:** the rest of the table. `resolve_target` with all types that it touches took more than 7 GB, so start with the functions inside.

## What is assumed

- [What the meaning of a link assumes](pe-link-meaning.md#what-is-assumed), such as which library members are loaded. Tests compare that.
- The readers of command lines, libraries and objects in Lean say what the files mean.
- The files don't change during a link (`Snapshot`).
