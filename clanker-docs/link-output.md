# Debug information, symbol tables and output options

The [reference linker](link-reference.md) first lays out the loaded image.
A second stage, in the [LinkFinish modules](../verification/LinkFinish.lean),
then writes everything behind it: debug sections, `.comment`, tool notes, the symbol
table, emitted relocations and the section directory. Every kind of output
uses [this stage](../verification/LinkFinishStage.lean).

[`finish_loaded`](../verification/LinkFinish.lean) proves that the stage leaves
the loaded image alone. Below the cut between the two parts, only the location
of the section directory in the ELF header and the value of the build ID can
change. The kernel and the dynamic loader read nothing else, so these options
cannot affect how the program runs. `Stage.run_extends` states this for the whole
stage, and the proofs about the command build on it.

## How the stage finds its inputs

It needs the output address of each input section. The two producers supply
that in different ways.

* A freestanding static link adds local marker symbols to the objects it reads.
  Their output addresses come back in the linker's own symbol table, and the
  stage then removes them. Local symbols have no effect on resolution, layout
  or relocation. An object without debug information or `.comment` keeps its
  file unless an option needs an edit.
* A system link has the address of each section in its
  [layout](../verification/SystemLinkFinish.lean).

`LinkReferenceMain --check` links again, undoes the second stage on the candidate and runs the
existing audit on the result. It then compares the metadata with our own. The
`--audit` modes read the loaded image as before and ignore debug information.

With `-s` and no `.comment` input the stage has nothing to write, and the
file is exactly what the layout produced.

## Debug information

Sections with the same name are joined, and `SHF_MERGE` strings are shared.
Input can use `SHF_COMPRESSED` with zlib, or the older `.zdebug` form.
`--compress-debug-sections=zlib` compresses each section that becomes smaller.
[`deflate_sound`](../verification/LinkZlib.lean) proves that our own reader
gets the original bytes back from the compressed ones, and the tests check the
same with `objcopy`. Zstandard is out of scope and gives an error, for input and output.

A relocation in a debug section gets the output address of its target, or the
offset in the joined section if the target is another debug section.
[`debugSections_hold`](../verification/LinkFinishDebug.lean) states that each
such word is in the published bytes. The add and subtract pairs of RISC-V and
LoongArch are not covered by this statement. References to code that is not in the
output get a tombstone: 1 in `.debug_ranges` and `.debug_loc`, the largest
value in `.debug_names` and 0 elsewhere. A reference to a dropped COMDAT copy
of a debug section moves to the copy that stays.

## Symbols

Every kind of output has a `.symtab`. Local symbols follow
the `STT_FILE` symbol of their object. Imports of a dynamic image keep their
versioned names. Hidden definitions become local symbols, as in LLD.

| Option | Effect |
|---|---|
| `-s`, `--strip-all` | No symbol table and no debug sections |
| `-S`, `--strip-debug` | No debug sections |
| `-x`, `--discard-all` | No local symbols |
| `-X`, `--discard-locals` | No local symbols that start with `.L` |
| `--discard-none` | Keep all local symbols. By default, dynamic output leaves out `.L` names in mergeable sections, and system links for RISC-V and LoongArch leave out all of them, as in GNU ld |

## Build IDs

`--build-id` accepts `sha1` (the default), `md5`, `fast`, `uuid`, `0x` with hex digits,
and `none`. The value is a hash of the whole finished file with zeros in place
of the ID, so it also changes with the debug information. The hash differs from other linkers' for the
same input, as they differ from one another. `--check` accepts any value for `uuid`.

## Package metadata

`--package-metadata=JSON` adds a loaded note `.note.package`, from which crash handlers learn the package of a
program. The two linkers read the text differently, so `--flavor` decides:

* GNU ld replaces `%` and two hexadecimal digits by a byte, and `%[comma]`, `%[lbrace]`, `%[rbrace]`, `%[quot]` and
  `%[space]` by that character. Any other `%` stays. The text ends at a zero byte. If it is not a JSON object or
  array, GNU ld warns and leaves out the note, and so do we.
* LLD only knows `%` and two digits. It refuses any other `%`, and does not look at the text.

These are the rules of GNU ld 2.44 and LLD 22. GNU ld before 2.44 and LLD before 20 replace nothing, and a GNU ld built
without its JSON library, such as the one of our tests, accepts any text. We take two kinds of text that this
library refuses: numbers that do not fit into 64 bits, and escapes of zero or of half a character.

An empty text means no note. With `-r`, GNU ld writes the note into the object, and LLD leaves it to the final link.
In a [system link](system-link.md) the note is one more input section, so `/DISCARD/` in a script can drop it.
Static programs without a C library are linked by the same stages if they ask for the note. It cannot be combined
with the options that only the freestanding stages know, such as `--relax-gp`.

## Symbol options

* `--wrap=NAME` binds undefined references to `NAME` to `__wrap_NAME`, and
  undefined references to `__real_NAME` to `NAME`. References inside the
  object that defines `NAME` do not change, except with `--flavor=ld.lld`, as in LLD.
* `--exclude-libs=LIB[,LIB]|ALL` gives the symbols of those archives hidden
  visibility.
* `-Map=FILE`, `-M` and `--print-map` list output sections, input sections and global
  symbols with their addresses, in the style of GNU ld.

`--wrap` and `--exclude-libs` are [edits of the input objects](../verification/LinkEditNames.lean).
Resolution and layout need no knowledge of them. Debug sections keep the
relocations they had before `--wrap`. In a system link, names that a version
script hides also become local in `.symtab`, as in GNU ld and LLD.

The [option list](link-options.md) covers all other options.

## Reports

These print what GNU ld or LLD would, by `--flavor`. GNU ld writes `-y` and `--print-gc-sections` to standard error.
[The test](../verification/system_link_reports.py) compares the text with that of GNU ld, LLD and Bald.

| Option | Report |
|---|---|
| `-t`, `--trace` | Each input file. In GNU ld's mode an archive is one line, and a second `-t` adds the members that it supplies |
| `-y NAME`, `--trace-symbol` | Each input that refers to the name or defines it |
| `--cref` | A table of the names and their files, the defining one first. With `-Map` it goes behind the map |
| `--print-gc-sections` | The sections that `--gc-sections` removed |
| `--print-memory-usage` | How much of each `MEMORY` region is used |

[The first three](../verification/LinkReferenceReport.lean) read the inputs on their own before the link, so they cannot change it. They also help
when it fails, except if two files define a name. [The other two](../verification/SystemLinkReport.lean) describe the finished layout, so
freestanding static programs are laid out by the stages of a [system link](system-link.md) then.

Left out are the names that only the linker supplies, such as `_DYNAMIC`, the mention by `-u` and the index of an archive in LLD's `-y`, and the effect of
`--gc-sections` on LLD's `--cref`. An unused region has `0 B` in both modes, where LLD writes `0 GB`. LLD's `--print-gc-sections=FILE` is an error.

### Archive reports

On a successful [system link](system-link.md), `--print-archive-stats=FILE` and
`--why-extract=FILE` accept a separate argument too. Use `-` for standard output.
When both go there, reasons precede counts. These are Bald reports in both
driver modes. GNU ld itself has neither option.

[The reporter](../verification/LinkReferenceArchiveReport.lean) reads the selected
objects of the finished plan. It never chooses a member. Statistics list regular
ELF archives in input order, including groups and archives with no extractions.
The total excludes the archive index. The extracted count includes every selected
member, even with section collection or `--whole-archive`. LLD itself omits whole
archives. Bald's GNU mode omits empty archives.

Each reason names the earlier object with a strong undefined symbol, the lazy
member that answers it and the symbol. Whole archives have no reasons. In GNU
mode rows follow load order. In LLD mode a member already available when its
referrer loads finishes first. The [tests](../verification/system_link_reports.py)
compare exact rows and executable behavior with Bald and, where applicable, LLD.
The reference emits identical bytes with and without the reports. In the group
test, Bald in LLD mode places the recursive callee before its caller ordinarily
and after it with `--why-extract`. The same functions run in both files.

The command refuses these reports for freestanding stages (including `-r`),
thin or mixed archives, `--start-lib` and ambiguous member paths such as repeated
archives. Reasons cover ordinary strong requests, including the entry and `-u`.
They require a single outstanding cause per lazy member. Shared inputs, wrapping,
`--undefined-glob` and `--defsym` are unsupported for reasons. The reports are
outside the whole-program equivalence claim.

## Relocations in the output

`-q` or `--emit-relocs` adds a `.rela` section for each output section with
relocations, on x86-64 only. A local symbol becomes the section symbol with
an adjusted addend. The linker may have changed an instruction, such as a GOT
load that became an address computation. The emitted relocation then describes the
new instruction. If the field no longer depends on a symbol, or belongs to a
rewritten TLS sequence, there is no relocation for it. In static output each emitted
relocation of a plain field is checked against the bytes in the file before
it is written. `-q` cannot be combined with `-s`.

`.eh_frame` relocations are left out. The linker rewrites that section, and its
PC-relative values stay valid as long as no section moves.

## Relocatable output

`-r` writes an object instead of an image. [LinkRelocatable](../verification/LinkRelocatable.lean)
joins input sections with the same name, type and flags. It keeps COMDAT groups
separate, keeps the first copy of each, and leaves COMMON symbols unallocated.
With `-d` they get storage at the end of `.bss`, or of `LARGE_COMMON` if every file says so (`-mcmodel=medium`). A thread-local
one goes to `.tbss`, as in Bald. GNU ld 2.42 puts it into `.bss`, where a final link can't use it.
`--unique` joins only sections that GNU ld's script for `-r` names, such as `.text` and `.debug_info`, and in LLD's mode none.
`--unique=PATTERN`, which can be repeated, keeps the matching ones apart. `--force-group-allocation` drops the
group sections, so that members join like any other section.
Archive members are selected as in a static link. `-S`, `-s`, `-x`,
`--wrap`, `--exclude-libs` and `--compress-debug-sections` apply. `-s` keeps
the symbols that a relocation or another object needs.

[`link_complete`](../verification/LinkRelocatable.lean) states what the joined
object means. Apart from merged notes, every section of a selected
input is in the output with unchanged bytes, and every
relocation is there with the same type. Its target is the same global
name, or the same position in the same input section. The later steps (removing
unused local symbols, sharing CIEs and compression) are covered by tests only.

Linker scripts, `--gc-sections`, `--defsym`, `--build-id` and `-Map` are
rejected with `-r`.

Combined objects repeat the CIE of every input, which the static and dynamic
frame readers do not accept. [`mergeFrames`](../verification/LinkEditSelect.lean) joins equal CIEs in
every input and in `-r` output, so objects made by `ld -r` can be linked too.

## Identical code folding

`--icf=safe` and `--icf=all` keep one copy of equal functions. This is an
edit of the [selected input objects](../verification/LinkIdentical.lean) before layout. The names of a removed function
become names of the copy that stays.

Two functions can fold if they have the same bytes, alignment, relocations and
unwind records, where calls may go to different functions that fold
themselves. A function stays if it has an exception table, is an indirect
function, has more than one definition, is named by `--keep-unique` or is not in a `.text`
section. In a system link, exported functions stay, because another module can
replace them or compare their addresses. Only
code is folded, so `--ignore-data-address-equality` has no effect.

**Addresses.** At most one function in each class may have its address taken. Every relocation
counts as taking the address, except the target of a call or a direct jump.
`safe` also counts the symbols in the compiler's address-significance table,
and all symbols of an object without one. GCC does not write this table, so
`safe` folds nothing in its output. `all` relies on the relocations alone, and
this makes it stricter than in Bald and LLD, where it may merge functions
that the program compares.

**Proof.** [LinkIdenticalModel](../verification/LinkIdenticalModel.lean)
runs a program on an abstract machine. The machine sees the bytes of the
current function and the values of its relocated fields. It can call, jump,
return, branch to a computed address and produce events. `Equivalent.behavior`
states that for every machine and every layout of the folded program there is a
layout of the original program with the same run: the same events, the same
state and so the same results of address comparisons. In that layout,
functions with a taken address are at different addresses.
[`fold_equivalent`](../verification/LinkIdentical.lean) shows that a successful fold meets the
conditions of the model. It also shows that the edited objects contain the
folded program and define the same names. The unwind record comparison is outside this
statement.

The model excludes programs that inspect return addresses, and code that
computes its own address without a relocation. An assembler can produce
the latter for a local function. The address-significance table covers
that case, so it only matters for `all`. Stack traces show the name of the
copy that stays.

`--print-icf-sections` lists the folds. Linker scripts, `-r` and
the audit and comparison modes are rejected with `--icf`.

## Limits

* `.comment`, tool notes and debug sections ignore a linker script that places or
  discards them by name.
* `-r` does not combine `.eh_frame` records in the 64-bit DWARF format.

## Tests

```sh
python3 verification/link_output.py "$ref" --bald target/debug/bald-elf
python3 verification/link_relocatable.py "$ref" --bald target/debug/bald-elf
python3 verification/link_identical.py "$ref" --bald target/debug/bald-elf
python3 verification/system_link_output.py "$LEAN_PATH/LinkReferenceLinker" --bald target/debug/bald-elf
```

They need GDB. [link_output.py](../verification/link_output.py) runs the same GDB
session on programs linked by the reference, GNU ld, LLD and Bald, and expects the same
answers.
[link_relocatable.py](../verification/link_relocatable.py) links `-r` output again with
every linker and compares the programs. [link_identical.py](../verification/link_identical.py)
folds programs that compare the addresses of equal functions.
[system_link_output.py](../verification/system_link_output.py) uses the link commands of
`gcc`, `g++` and `clang` for PIE, non-PIE, static and static PIE programs. It includes a C++
program with virtual calls, exceptions and thread-local variables.
