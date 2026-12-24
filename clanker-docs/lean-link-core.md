# The shared core of the Lean linkers

The `CoreLink*` modules hold what the linkers for every format need. The
[ELF system linker](system-link.md) uses all of them, and so does a
[small PE link](link-pe.md#choosing-definitions-and-live-sections) that runs code
in memory. They never mention a format, and `scripts/check-lean-formats.py --imports` checks what they import.

| Module | Work | Main theorems |
| --- | --- | --- |
| [`CoreLink`](../verification/CoreLink.lean) | Errors, byte fields, names and the types that formats share | `plain_spell`: a name keeps every byte. `findZero_exact`: a name ends at the first NUL |
| [`CoreLinkCodec`](../verification/CoreLinkCodec.lean) | Descriptions of binary formats that both write and read, with LEB128 and fixed-width numbers | `Codec.exact`, `Block.exact`: reading gives back what was written. `getUnsigned_iff`: the spellings of a number that are read |
| [`CoreLinkDisk`](../verification/CoreLinkDisk.lean) | File access, in IO or on a fixed set of files | `Snapshot.steady`: a result does not depend on files of which the set says nothing |
| [`CoreLinkSha`](../verification/CoreLinkSha.lean) | SHA-256 | |
| [`CoreLinkArchive`](../verification/CoreLinkArchive.lean) | Archive files | `read_exact`: members are parts of the file that share no bytes |
| [`CoreLinkTable`](../verification/CoreLinkTable.lean) | Global names, who needs them and the chosen definition | `add_sound`: every choice is a definition of that name in a file, and every defined name has one. `resolved`: without undefined names, each strict demand is met |
| [`CoreLinkSearch`](../verification/CoreLinkSearch.lean) | Which archive members and optional libraries take part | `settle_exact`: nothing left in a group is wanted, and what was loaded was wanted at the time. `run_exact`: nothing is loaded twice |
| [`CoreLinkWalk`](../verification/CoreLinkWalk.lean) | The same in the order in which names ask for members | `Walk.run_exact`: all work was done, each member asked for was loaded once, and no other was |
| [`CoreLinkLive`](../verification/CoreLinkLive.lean) | Which pieces of the inputs are needed | `needed_exact`: exactly those that a root leads to |
| [`CoreLinkLayout`](../verification/CoreLinkLayout.lean) | Alignment, placing pieces in order, and checking that spans are apart | `place_separate`, `place_exact`: spans are aligned, have the size asked for and do not overlap. `separate_apart`: what the check means |
| [`CoreLinkPatch`](../verification/CoreLinkPatch.lean) | Encode a relocated value and write it into contents | `puts_exact`: every piece arrives and other bytes stay. `wipe_outside`: clearing fields leaves the rest. `signed_exact`: sign extension gives back a value that fits |
| [`CoreLinkCommand`](../verification/CoreLinkCommand.lean) | Response files, and splitting text into arguments | `splitGnu_quote`, `splitLlvm_quote`, `splitWindows_quote`: any list of arguments can be written so that it reads back the same |

`CoreLinkReplay` runs these parts by themselves. The tests named
`verification/core_link_*.py` compare it with the usual tools.

## Checks

`require` fails with a message. `need` and `needAll` also keep the proof of what they
checked, for a checker that returns a proof about a finished file. `each` runs a
check on every member of a list, and `each_ok` says that all of them passed.

## Names

A name is a `String` with one character for each byte. Text from a command
line or a script is UTF-8, so convert it with `named` before comparing it with
a name from an object. Only paths and messages turn names back into text.

## Codecs

A `Codec` describes a value that ends where its own bytes say, and a `Block` one
that fills the bytes given to it. Each carries the proof that reading undoes
writing, so a format built with `pair`, `choice`, `all` and the others is
proved by building it. `Get` is the reader alone, for tables that are only read,
and `Get.within` stops it at the end of a table.

- `getUnsigned bits` and `getSigned bits` refuse numbers that do not fit, and
  spellings longer than any number of that size needs. Shorter numbers may be padded.
- `padded` writes a number in a chosen count of bytes, as for a field
  whose value is not known yet.
- `WasmLinkMeaningField` has its own decoder on purpose. It is part of the
  statement that a link is right, and works on lists.

## Archives

`Archive.read` takes regular and thin archives with GNU, BSD and COFF names.
`Archive.load` also reads the files that a thin archive names. The symbol index
is skipped, as in LLD's ELF linker. A linker reads the members' own symbols.

- GNU names end with `/`. Longer ones are positions in the `//` member, where
  a name ends with `/` and a newline.
- COFF names in that member end with NUL instead.
- BSD names have no terminator. Longer ones precede the contents of the member,
  padded with NULs. Darwin's `ar` pads contents too, and that padding stays.
- GNU `ar` writes `/POSITION:OFFSET` in a thin archive for a member of another
  archive. `Archive.load` returns the member whose header is at that offset.
  If the other archive is thin too, that is an error.

## Names and files

A format describes each file by a `Summary`: the names it offers and demands.
`Table.add` enters it, and the format's `Join` decides between two definitions
of a name. The claims that `Join` compares belong to the format. ELF's say weak,
tentative or shared, and PE's hold COMDAT selections and weak externals. A format combines
anything else, such as ELF visibility, by reading the files again at the end.

Which members of an archive take part can depend on the order in which they are
loaded, when several define the same name. The core has two orders.

### In the order of demand

LLD loads a member when a name asks for it, and `Walk` does the same. Take a library with
`y`, which defines `a`, and then `x`, which defines `a` and `b`. An object after
it asks for `b` and then `a`. Then `x` is loaded first, and nothing takes the `a` in `y`.

A format divides its inputs into pieces of work, such as a file, a symbol or
the index of an archive. Doing one can ask for members of the pool. The work of a
member goes to one of two places:

- Before all that is left (`deep`), so that it is loaded in the middle of the file that asks,
  as `wasm-ld` and `ld64.lld` do. Then a piece of work should be one symbol.
- After all earlier work, as in the queue of `lld-link`, which PE uses.

`Table.offer` enters the index of an archive, where the first member with a name
supplies it, and `Table.supplier` is the member to ask for. A linker that finds out what
else to read while it links runs the walk again from the start with the new files in the pool.

[link_order_programs.py](../verification/link_order_programs.py) makes random links of
files that define the same names. The `*_link_order.py` tests compare which definitions
reach the output, and the order of constructors, with LLD and Bald. Contents may
otherwise be in any order.

If an object follows an archive, Bald's Mach-O linker places files
[as ld64 does](compatibility.md). Constructors can then run in another order than with
`ld64.lld`, which the test allows. C++ does not promise an order between files.

### In the order of the archive

`Search` goes through each archive in order. Only the ELF linker uses it. The format
supplies when a candidate is wanted, and
what loading it does to the state. `Table.wants` is the usual answer for an
archive member. A file that must be linked is always wanted, so objects,
`--whole-archive`, optional libraries and archives need no separate cases.

- A command line is a list of groups. A group is a list of pools, each one an
  archive's members or a single file. An archive outside `--start-group` is a
  group by itself. LLD never leaves an archive behind, so a linker that
  follows it puts all inputs in one group.
- A pool is searched until a whole pass loads nothing before the next pool
  is looked at. A group repeats its pools until a round loads nothing.
- Groups do not nest, as in GNU ld.
- Candidates keep their summaries, since a big archive is looked through often.

## Live code

A format numbers its pieces in one sequence and gives `Live.needed` the roots and
a function from a piece to what it needs. Every other rule becomes an edge. In
ELF, code needs what its unwind records refer to, and the members of a section
group need each other. PE's associative sections and Mach-O's
`live_support` atoms fit the same way, as edges from what they belong to.

## Layout and fixups

The core places one run of pieces and leaves the order of sections, segments
and pages to the format. `Layout.place` turns sizes and alignments into spans.
`Layout.separate` is the check that an auditor should make on the finished
image, in address order, whatever computed the addresses.

`Patch.put` refuses to write past the end. A format computes the value of a
fixup, checks it with `Fit.holds` and writes the bytes of `Patch.word`. Fields
that pack bits into an instruction, or LEB numbers, need the format's own
encoding, and `put` writes the result. To check copied contents, compare both
sides after `Patch.wipe` has cleared the fields.

## Response files

`Command.expand` replaces `@FILE` arguments, also inside other response files. A
name that cannot be opened stays an argument, and then the linker reports it as a
missing input. Options that change how response files are read, such as
`--rsp-quoting`, belong to the format.

There are three styles. In `.llvm`, which GNU ld before 2.43 shares, a backslash takes the next character literally
everywhere. `.gnu` follows GNU ld since 2.43: a backslash is an ordinary character inside single quotes, and
inside double quotes it only escapes `"`, `$`, `` ` ``, a backslash and a line break. With a line break it stands for nothing.

`Command.splitWindows` also suits the text of a `.drectve` section. Windows
response files can be UTF-16. LLD's Unix linkers treat a form feed or vertical
tab as part of a word, where GNU ld and the core separate words.
