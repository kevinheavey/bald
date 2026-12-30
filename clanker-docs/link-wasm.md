# The Lean WebAssembly linker

This linker takes the arguments of `wasm-ld` and links C, C++ and Rust programs
for wasm32 and wasm64, with or without threads, including shared libraries and position-independent programs. It checks every file it writes, and a proof says what
[a file that passes](#what-a-successful-link-means) guarantees. [The claim](wasm-link-claim.md) says the same of any
linker, for proofs about Bald. This one is built from the parts of the
[WebAssembly streams](lean-linker-roadmap.md#webassembly-streams-20-to-25).

```sh
scripts/check-lean-formats.py --format wasm     # compile and test everything
clang --target=wasm32 -nostdlib -fuse-ld=PATH/WasmLinkMain ...
```

## Linking

| Module | Work |
| --- | --- |
| `WasmLinkOptions` | The command line, and loading the inputs that it names |
| [`WasmLinkMeaning`](wasm-link-meaning.md) | `resolve`: which files are linked and what each symbol refers to |
| `WasmLinkReach` | What is needed: code, data, imports and functions that the linker makes |
| `WasmLinkPlan` | A number for each function, global and table entry, and an address for each piece of data |
| `WasmLinkWrite` | The module, with relocated fields filled in |
| `WasmLinkCustoms` | Custom sections: those of the inputs joined and relocated, then names, tools, features and the build ID |
| `WasmLinkFinish` | The whole link, the check of its result and the theorem |
| [`WasmLinkClaim`, `WasmLinkStages`](wasm-link-claim.md) | What a correct linker is, proved of this one, and its division into stages |
| `WasmLinkCombine`, `WasmLinkCombineWrite` | [`-r`](#object-files-from--r): its meaning and check, then the link itself |
| `WasmLinkObject` | Writing an object file: symbols, relocations and the rest of `linking` |
| `WasmLinkMain` | The command, with the same form of messages as `wasm-ld` |

### Rust

rustc's own link commands work for `wasm32-unknown-unknown`, `wasm32v1-none`, `wasm32-wasip1` and
`wasm32-wasip2`. For the last, `wasm-component-ld` calls the linker and makes a component of the result:

```sh
rustc --target=wasm32-unknown-unknown -Clinker=PATH/WasmLinkMain -Clinker-flavor=wasm-ld ...
rustc --target=wasm32-wasip2 -Clink-arg=--wasm-ld-path=PATH/WasmLinkMain ...
```

Three things that Rust needs and C seldom does:

- `wasm-component-ld` passes the optimization level as `-O 3`, in two arguments.
- An `export_name` replaces a symbol's own name, even if `--entry` or `--export` asks for the symbol. The start
  file of `wasm32-wasip2` relies on this. A component may not have the additional export `_start`.
- `--export-all` also exports `__start_X` and `__stop_X` for each section that is kept and has a C identifier as its name.

On 2026-12-23 these gave the same results as with LLD, outside the corpus: a `wasm-bindgen` library with serde, regex
and `inventory`, in Node after `wasm-bindgen` itself; `catch_unwind` with a `std` built for unwinding; and ripgrep and
`wasm-tools`. Compile the linker with `compile-lean.py --opt 2` for such programs.
It takes about 14 seconds for ripgrep with its debug information (77 MB of inputs) and 25 for `wasm-tools` (216 MB).

`-Clinker-plugin-lto` is an error, as it needs LTO. `-Clto`, which rustc does itself, works.
`--emit-relocs`, `--Map` and other options that only print or keep additional data are errors as well.

### What a successful link means

`link_sound`: if `link` returns a file, its inputs resolved to some `Link`,
and the file is `Sound` for it. That holds because the linker reads the finished bytes
again and runs proved checks on them. The numbers and addresses it chose are
only a hint to the checker. `Sound` says:

- `Valid`: the file decodes, and an engine accepts it.
- `Preserves`: code, data, exports and imports are [what the inputs say](wasm-link-meaning.md).
- `Starts`: all data and table entries are copied to places that exist, and only
  imports that something in the module uses are left. The stack and heap fit in memory, whose size and limit
  are those of the options. For a module that a loader places, `dylink.0` asks for that much room,
  and lists the libraries it needs and the imports that may be missing (`Described`).
  With `--shared-memory`, [one thread fills memory](wasm-link-meaning.md#start-up-and-threads).
- `Joined`: each custom section holds every live input's part, with
  its relocations applied, including those to other custom sections. Debug information names the places of the
  functions in this file, not just in the inputs.

It does not say that a link succeeds, nor anything of the warnings, the names in the `name`
section, `producers`, `target_features` and the build ID.

### C++ and exceptions

Code throws and catches by a tag, which is a symbol like any other. Every object from Clang 18 has a weak
definition of `__cpp_exception`. Newer ones leave that to the C++ library. Theorems on
[tags](../verification/WasmLinkMeaningProofs.lean) hold for every `Sound` file:

- `tag_exact`: a `throw` or `catch` names the tag that its symbol resolves to. `tag_type` adds that it has the type its file declares.
- `tag_injective`: different tags have different numbers, defined or imported. So code never
  catches what was thrown by another tag, such as that of `longjmp`, though both take a pointer.

A tag used with two types is an error. LLD only warns, and the module that it writes is not valid.
`--import-undefined` imports missing functions but not tags, as in LLD.

The rest of C++ needs nothing of its own: constructors, COMDAT groups and vtables are covered
by `Preserves`, and exceptions through JavaScript, as Emscripten's `-fexceptions` does them, are ordinary imports.

### Shared modules

`-shared` and `-pie` make a module that a loader places. Its data starts at `__memory_base` and its
functions at `__table_base`, and the loader fills in the `GOT.mem` and `GOT.func` globals. A program at a
fixed address can use shared libraries too, with `-Bdynamic`. As in LLD, the module does two
things itself before its constructors:

- The start function sets the globals that hold addresses within the module.
- `__wasm_apply_data_relocs`, which the loader calls once it has filled in the GOT, stores the
  addresses that stand in data.

With `--shared-memory`, the start function also fills memory, in one thread only. A loader has every thread
call `__wasm_init_tls`, even the first, as that is what stores the addresses of thread-locals. So the link is an error if
a thread-local holds an address that is unknown until then and nothing exports `__wasm_init_tls`. LLD writes a
module that cannot work.

[What this has to do](wasm-link-meaning.md#modules-that-a-loader-places) is part of `Preserves`. The loader
itself is outside the theorem.

These are errors:

- An address within the module of something that another module supplies or that is missing.
- The address of a function that two files declare with different types.

### Object files from `-r`

`combine_sound` says that a file from `-r` is a valid module, that `readObject` reads it as a
well-formed object file, and that it is `Combined` from the inputs:

- Every function, data segment, global, table and tag outside discarded groups is there once.
  Its bytes are the same outside relocated fields, and its relocations are the input's, with new numbers.
- Each symbol means what `resolve` chose for it, or is still undefined, with the same import.
  It stays weak only if every input can do without it. A call with the wrong type goes to a function that traps.
- Custom sections, constructors, COMDAT groups and `export_name`s are all kept.
  A relocation in debug information to something discarded is filled in for good.

It is not proved that linking this file gives the same program as linking the inputs. The test
compares that with LLD on random programs. Two things can get lost:

- The inputs become one file, so using any part of it runs all of the constructors.
- Clang without `reference-types` writes calls that always use table 0, in files that have no table symbol.
  If another input has one, a later link cannot tell that such calls are there. LLD has the same limit.

Segments with one name stay apart, and there is no `name` section, since the symbols have the names.

### Choices

- The order and layout follow LLD 23: the stack comes first, then data. The
  bytes differ, because identical strings are not merged, and functions and types can
  have other numbers. Merging is an optimization, so `-O2` is accepted and does nothing.
- With `-m wasm64`, the table gets 32-bit indices if live code uses such a table, as older versions of
  Clang write it. Bald does the same, but the pinned LLD writes a module that is not valid.
- A module imports a function only if it calls it. LLD also imports some whose address it takes from the GOT.
- The address of a missing hidden name is null in a shared module, as in Bald. LLD 23 [writes `__memory_base`](../crates/bald-wasm/PARITY.md).
- Thread-locals that code finds through a global (`-fPIC` for Emscripten) have the right address in every
  thread, as in Bald. wasm-ld 23 leaves only the offset there until a thread calls `__wasm_init_tls`.
- Without shared memory, zeros in an imported memory come from a data segment. wasm-ld and
  Bald fill them from a start function if the features allow it, and `--export-all` then exports that.
- `--cooperative-threading` is an error, like any unknown option.
- Names stay mangled in the `name` section and in messages.
- An option that would change the result and is not supported is an error.
- Code with `ref.func` of a function that no table has: such a module needs a segment that declares the function. The Lean linker writes none, so its
  own check refuses the module. LLD writes a module that engines refuse. Bald writes the segment.
- `--strip-debug` also drops the `name` section and `--strip-all` keeps custom sections of the
  user, as in LLD.
- Members of an archive that are not object files are skipped, but LLVM bitcode is an error.

### Tests

[One test](../verification/wasm_link_basic.py) compares over 100 sets of options, random C++ programs, threads, `-r` and
debug information with LLD, for wasm32 and wasm64. [Another](../verification/wasm_link_exceptions.py) does so for tags, and checks that a
module with a wrong one is refused. [The corpus](#programs) runs whole programs.
[Another](../verification/wasm_link_shared.py) makes programs with shared libraries with all three linkers, some
of them random, and runs them with a small loader, with two threads if they share memory. It also changes bits in LLD's and Bald's modules. The
checker must refuse every change that makes a difference. `wasm_link_shared.py 250` tries more random programs.

## Reading files

`WasmLinkRead` has the entry points:

| Function | Reads | Gives |
| --- | --- | --- |
| `readFile` | A file named on the command line, which may be an archive | `Input` |
| `readInput` | An object file or a shared module | `Input` |
| `readView` | A finished module, with `dylink.0` if it has one | `View` |

The [shared core](lean-link-core.md) takes archives apart. Modules are decoded
by the [table formats below](#writing-tables). `WasmLinkReadModule` adds the
place of each section, function body and segment in the file, which
relocations refer to. `WasmLinkReadObject` adds `linking`, `reloc.*` and
`target_features`. The width, addend and targets of each relocation type come
from `WasmLinkReloc`.

What is proved:

- `readInput_wellFormed`, and `readObject_wellFormed` for the members of an
  archive: in every object file that is accepted, references
  between its parts resolve. Relocated fields lie inside their function,
  segment or custom section, in order and without overlap. Each names a
  symbol of a kind that suits the relocation type. Definitions and imports exist, only
  local symbols share a name, and nothing is in two COMDAT groups.
- `readLayout_ok`: the module is the one that `decode` gives, and its
  sections take every byte after the header.
- `itemStarts_ok`: each body or segment stands in its section at the place
  used to divide the relocations.
- `readView_ok`: `readView` gives what `view_exact` says about a written module.
- `getUnsigned_iff`: an unsigned number is read from exactly the spellings
  that its type allows, padded or not. This is for relocated fields, which are padded.

The proofs do not say that every relocation record is kept. The test checks
that against LLVM.

The reader checks the form of a file and how its linking data fits together.
The module itself may still be invalid. Types and indices in it can be out of
range, names need not be UTF-8, and function bodies stay as bytes. That is for
the [validity check](#checking-validity). `Module` does not say whether there was
a data count section, which `memory.init` needs. `readLayout` lists the sections.

LLVM bitcode, unknown flags and relocation types, and relocations for anything but
code, data and custom sections are errors. So are unknown `linking`
subsections, which LLVM skips, because they could change what the link means.
Subsection 9, which LLVM 24 added, says `wasm32` or `wasm64` and has to agree with the
memory.

[The test](../verification/wasm_link_read.py) compares:

- every object in wasi-libc, libc++, Clang's runtime library and Rust's
  `wasm32-unknown-unknown` and `wasm32-wasip1` libraries with `llvm-readobj`. On
  2026-12-22 that was 2,723 objects with 652,384 relocations.
- Clang objects for threads, PIC, exceptions, SIMD, wasm64 and assembly, and what LLD
  and Bald make of them with `-r`, `-shared` and as programs, with all that `obj2yaml` prints.
- fields that Clang relocates with the index that they already hold, which
  shows that offsets lead to the right place.
- damaged files. Hand-made faults must give the right error, and a file with
  a random change must be refused or read as LLVM reads it.

A local run skips libraries that are not installed. On Ubuntu they are
`wasi-libc`, `libc++-18-dev-wasm32` and `libclang-rt-18-dev-wasm32`, and
`rustup target add` installs Rust's. The test also needs PyYAML.

### What is proved about Bald's parser

If Bald and the Lean linker both accept a file, they read the same in it. Every theorem says that Bald's function returns, and either has
what the Lean linker's reader finds, or has refused (`Meets` in [WasmParseMeets](../verification/aeneas/WasmParseMeets.lean)):

- [`types_read`](../verification/aeneas/WasmTypeRead.lean): the function types (`Kept`), if each refers only to earlier ones. LLVM's refer to none, and the Lean linker
  refuses to use a type that names another. `function_reads`: the type for a number. The proofs about [merging types](../verification/aeneas/WasmTypeMerge.lean) begin with this (`Reads`).
- [`frames_read`](../verification/aeneas/WasmParseFrames.lean): the sections of a file with their contents, and `known_first`: the one with a given number.
- [`imports_read`](../verification/aeneas/WasmParseImports.lean): the imports, divided by kind in the order of the file.
- [`exports_read`](../verification/aeneas/WasmParseExports.lean): the names that `export_name` gives to functions. `exports_checked`: each function is there.
- [`functions_read`, `tags_read`, `constructors_read`](../verification/aeneas/WasmParseLists.lean) and
  [`tables_read`, `memory_read`](../verification/aeneas/WasmParseFrames.lean): the types of what the file defines, and its constructors.
- [`bodies_read`, `segments_read`, `infos_read`](../verification/aeneas/WasmParseSections.lean): function bodies and data segments with their places
  in the section, and the name, alignment and flags of each segment.
- [`globals_read`](../verification/aeneas/WasmParseConstant.lean): the globals, with the bytes of their first values and each index in those (`Mention` in
  [WasmLinkParseExpr](../verification/WasmLinkParseExpr.lean)).
- [`sections_read`](../verification/aeneas/WasmParseModule.lean): all of these together. `ModuleHeld` says what each table of a file has.
- [`comdats_read`](../verification/aeneas/WasmParseGroups.lean): COMDAT groups.
- [`linking_held`](../verification/aeneas/WasmParseLinking.lean): the linking section as a whole, for an object whose tables are those of the module (`Referred`).
- [`symbols_held`](../verification/aeneas/WasmParseSymbols.lean): the symbol table has the same symbols in the same order,
  with equal kind, flags, name and definition. `Holds` says what Bald's `Symbol` means.
- [`relocs_held`](../verification/aeneas/WasmParseRelocs.lean): each function body, data segment and custom section has the
  same relocations in the same order, with offsets from its start (`Item.share`, which
  `divide_share` proves to be what the Lean linker's `divide` gives). `Is` says what Bald's `Reloc` means.
  The theorem also gives the flags that later steps use: whether a chunk needs a table or a GOT, and whether code uses `ref.func`. `relocs_meet` adds that Bald
  returns, and that it sees no overlap if each field ends before the next one starts, as the Lean linker demands.
- [`object_relocations`](../verification/aeneas/WasmParseRelocated.lean): all relocation sections of a file together. Each function, segment and custom section that
  Bald keeps has the relocations that `readObject` gives it (`RelocsHeld`), if the object was read alike before (`Waits`). Bald reads them into records of 16 bytes, and starts
  again with longer ones if an addend needs more than 32 bits. Both passes are proved. It also says that each field for a LEB128 number
  in code and data has the longest spelling (`Spelled`), since Bald refuses others. The Lean linker's side is `object_lists` in
  [WasmLinkParseShares](../verification/WasmLinkParseShares.lean).

They are proved in two steps. [WasmLinkParse](../verification/WasmLinkParse.lean) and
[WasmLinkParseRelocs](../verification/WasmLinkParseRelocs.lean) say in plain Lean what Bald's Rust does. The Rust does exactly
that, and refuses what they refuse (`table_reads`, `section_reads`). That they give what `readObject` gives needs no Rust.
[Changes to the Rust](../scripts/crates-aeneas-wasm-mutations.tsv) make a proof fail. The theorems about
symbols and relocations assume that the rest of the file was read alike: imports, counts, segments, bodies (`Spread`, `Fits`, `Laid`).
[`object_tables` and `laid_fresh`](../verification/aeneas/WasmParseObject.lean) get that from an object whose tables are those of the module (`Referred`).
Not proved yet are custom sections, that `parse_inner` puts all of this into an `Object`, how `-strip-debug` leaves out relocations of debug
information, and the pass for lists out of order, which the Lean linker refuses. Nor is anything proved about the element segments of an object: the Lean linker doesn't use them.

The translations of Bald's crates each have a type `Object` of their own. So [`Says`](../verification/WasmLinkSays.lean) says in plain Lean, of a `Plain.Object`, that it is
what the file says. The command `plain_object` in [PlainObject](../verification/aeneas/PlainObject.lean) defines how the objects of a translation read as such records (`said`), and proofs
about later steps begin with `Says`: [`reads_said`](../verification/aeneas/WasmReachSaid.lean) for the walk that finds what is live,
[`files_said`](../verification/aeneas/WasmPatchSaid.lean) for the patcher, and
[`stands_said`](../verification/aeneas/WasmChosenSaid.lean) for selection.
Selection marks chunks and tags as grouped or discarded, so proofs about what comes after it use `(said o).unmarked`, the object without these marks.

A segment is thread-local if it has the flag, or by a name with `.tdata` or `.tbss`: LLVM 13 and older had no flag. The Lean linker sets the flags of such segments and of their
variables as it reads the file (`ObjectFile.marked`). Bald and wasm-ld do the same.

`WasmLinkParseMain FILE...` compares both readings on files. The test above runs it on all of its objects.

Bald refuses some files that the Lean linker accepts. None of the objects that the test reads is one. wasm-ld links most of them, which was tried with LLD of the pinned Rust on 2026-12-30:

| File | wasm-ld | Valid |
| --- | --- | --- |
| Names that are not UTF-8 | Links it, and writes an invalid module if it exports such a name | No, [names are UTF-8](https://github.com/WebAssembly/tool-conventions/blob/main/Linking.md) |
| An undefined local symbol | Links it only if nothing uses the symbol | No |
| A variable of 2^32 bytes or more in 32-bit memory | Links it | No, it must end in its segment |
| An absolute symbol from 2^32 on in 32-bit memory, or a thread-local one | Crashes | No |
| Data for another memory than the first, or a 32-bit memory of more than 65536 pages | Links it | No |
| An undefined weak tag | Refuses it | |
| An export of a memory or global, or a start section | Leaves the export or start function out | Yes, but no tool is known to write them |
| More than 1,000,000 types, or 1,000 parameters or results of one | Links it | Yes, but engines take no more |
| A function type that refers to a later one | Links it, and writes an invalid module if a function has the type | No |

Two symbols for one import that both take its name are refused by all three.
Bald links some files that wasm-ld and the Lean linker refuse: relocations out of order, and two weak definitions of one name in a file, of which it takes the first. Both give a
correct module. All three refuse a function or segment in two COMDAT groups, since one group could be kept and the other discarded. A custom section can be in two for wasm-ld and
Bald, and the last group decides, but not for the Lean linker.

## Writing tables

| Module | Work |
| --- | --- |
| `WasmLinkTablesCodec` | Lists, names and other values with a count or size before them, on top of the [core's codecs](lean-link-core.md#codecs) |
| `WasmLinkTablesItems` | The entries of each section, and constant expressions |
| `WasmLinkTablesParts` | Bytes divided into numbered sections or subsections |
| `WasmLinkTables` | `encode` and `decode` for a whole module |
| `WasmLinkTablesCustom` | The `name`, `dylink.0`, `target_features` and `producers` sections |
| `WasmLinkTablesTypes` | One list of function types from those of all input files |

Each format is a `Codec` or `Block`: a writer, a reader, a test for the
values that can be written, and a proof that the reader gives back what was
written. Larger formats are put together from smaller ones and get their
proof the same way. The main results are:

- `encode_exact`: if `encode m` gives some bytes, `decode` gives `m` for
  them. This needs no assumption about `m`. `encode` returns an
  error if the format has no room for something, such as an index above 32 bits.
- `Block.among_exact`: a written custom section is found among the module's
  custom sections with the same contents. `view_exact` states it for the
  `dylink.0` section of a finished file.
- `expression_exact`: the instructions of an offset or initial value can be
  read back from the module's bytes.
- `mergeTypes_exact`: each input type stands in the output at its new index,
  and no type is there twice. `call_indirect` compares types, so both are needed.

The reader also accepts what other tools write, such as padded numbers. It
rejects unknown, repeated and misplaced sections.

### Choices

- An element segment is written with bare function indices if its type is
  `ref func` (`functionType`) and every entry is a `functionRef`. Engines without reference
  types read only that form. Such segments are read with that type, as
  the current WebAssembly specification defines them.
- `dylink.0` has to be the first custom section and `metadata.code.*`
  sections have to follow it. `encode` puts these where they belong, puts
  the others last, and returns an error for a different order. The original
  place of a custom section is not kept. Relocation sections count the sections before
  them, so `writeObject` lays out the rest of the module first.
- The number of data segments is written only if one is passive.
  `memory.init` and `data.drop` do nothing useful with the other kinds.
- Types with recursion groups, subtypes, structures or arrays are not
  supported, nor are tables with an initial value. `Module` has no place for them.

### Tests

[The test](../verification/wasm_link_tables.py) links C and C++ with LLD and
Bald: static, shared, threaded, with exceptions and for wasm64. It
reads each module, writes it again, and compares both files in Node
and `obj2yaml`. It also checks that no module cut off within a section
is accepted, and runs a module that was written from nothing.
The wasm64 program makes no indirect calls: Clang 18 uses 32-bit table
indices for them, and the pinned LLD gives wasm64 a table with 64-bit ones.

## Programs

[The corpus](../verification/wasm_link_programs.py) has 86 cases. Clang or rustc runs each link, as it would
for a user, once with LLD 23 from the pinned Rust toolchain, once
with Bald, and once with the Lean linker. Each program then runs in Node. Its output and exit status
must match a recorded file, and its imports and exports must have the
same names with every linker.

| Names | Contents |
| --- | --- |
| `c-*` | C without a library: data, tables, archives, weak symbols, host imports, custom sections, `-r`, wasm64, and options that change the layout |
| `reject-*` | Links that must fail, with the name that the error must give |
| `wasi-*` | C with wasi-libc, as a command and as a reactor |
| `cxx-*` | C++ with libc++: classes, templates and constructors across files, a reactor, and exceptions of every kind: both encodings, shared with JavaScript, through JavaScript, from archives |
| `rust-*` | `wasm32-wasip1` programs, a panic, `cdylib`, `staticlib`, crates with C code, custom sections and constructors, `wasm32v1-none`, and `wasm32-wasip2` components |
| `threads-*` | Shared memory and thread-locals in C, and `std::thread` on `wasm32-wasip1-threads` |
| `shared-*` | A main and a side module that use each other's functions and data |

```sh
apt-get install wasi-libc libc++-18-dev-wasm32 libc++abi-18-dev-wasm32 libclang-rt-18-dev-wasm32
rustup target add wasm32-unknown-unknown wasm32-wasip1 wasm32-wasip1-threads wasm32-wasip2 wasm32v1-none
python3 verification/wasm_link_programs.py                          # LLD and Bald, and Lean's from $LEAN_PATH
python3 verification/wasm_link_programs.py --linker lean=PATH --only c-files
python3 verification/wasm_link_programs.py --only wasi- --keep DIRECTORY
```

`--linker` adds a linker, which must accept what the drivers pass. `--keep`
leaves files for the readers and checkers. For each link it has the
arguments in `CASE/LINKER/link-N/command.json`, beside copies of the
inputs and output. Running the arguments there again gives the same bytes.

A few facts about the tools shaped the cases:

- rustc puts `-flavor wasm` before the other arguments.
- Node cannot run components. The test takes the first module out of one and plays the part of WASI.
- Clang 18's wasm64 objects call through 32-bit table indices, and LLD 23
  always makes a 64-bit table, so the result is invalid. These cases
  compile Clang's LLVM IR with the pinned Rust's `llc`.
- It cannot write `try_table` either, so those cases compile its bitcode with the same `llc`.
- LLD cannot read the file it writes with `-r` from its own `-r` file, if a COMDAT group had several copies.
- Node 22 has no 64-bit tables or `try_table`. The test then links those cases without
  running them, and says so. CI uses Node 24.
- Ubuntu's libc++abi for WASI has no exceptions. `cxx/throw_runtime.cc`
  supplies the few functions that throwing and catching need.
- Clang can run a simple constructor at compile time. The variables that
  test constructor order are volatile to prevent it.

## Checking validity

An engine refuses a module that breaks the validation rules of WebAssembly.
`validate` decides those rules, and `WasmLinkValidMain FILE...` applies it to files.

| Module | Work |
| --- | --- |
| `WasmLinkValidCode` | Instructions as a tree, and the decoder for function bodies |
| `WasmLinkValidSpec` | The rules: types, instructions, and `Valid` for a whole module |
| `WasmLinkValid` | The checker |
| `WasmLinkValidSteps`, `WasmLinkValidProofs` | The proof that the checker follows the rules |
| `WasmLinkValidMove` | Code stays well typed if its indices are renumbered consistently (`Typed.moved`) |
| `WasmLinkValidRead`, `WasmLinkValidToken` | Instructions are read the same wherever they stand, and a body is a list of tokens |
| `WasmLinkValidFields` to `WasmLinkValidExplain` | [Why modules of any linker are valid](wasm-link-claim.md#validity) |

`validate_exact` states that `validate m` succeeds exactly when `Valid m`
holds, so the checker neither accepts a bad module nor rejects a good one. A
linker that runs it on its own output can put `Valid` in its theorem.
`checkFile_exact` says the same of a file, using `decode`.

The rules follow the [specification](https://webassembly.github.io/spec/core/valid/index.html)
rather than its algorithm. `Typed` relates whole stacks before and after
some code. In code that cannot be reached it may choose any operands, whereas the checker
only records that they are unknown.

Trust these parts by reading and testing them: the rules themselves, the
decoder of instructions with its table of operand types, and `decode`
where it reads what our writer would not write.

### What it covers

All of WebAssembly 3.0 except garbage collection, plus threads, relaxed SIMD and the
older `try` and `catch` that LLVM still emits. That includes 64-bit and multiple
memories, tail calls, typed function references and `try_table`.

- Structures, arrays, casts, wide arithmetic, custom page sizes and tables
  with an initial value are rejected. `Module` has no place for some of them. Bald's
  [garbage collection extension](../crates/bald-wasm/README.md#gc-and-typed-reference-objects)
  is therefore out of reach.
- `Module` does not record whether there is a data count section, so
  `validate` takes that as an argument. Code may name data segments only if there is one.
- Engines also limit sizes. The checker knows only the limit of 50,000
  locals. V8 refuses tables of more than 10,000,000 entries, for example.

### Tests

[The test](../verification/wasm_link_valid.py) compares every verdict
with Node 24. It fails on any difference, apart from modules that need garbage collection.

- C, C++ and Rust programs from LLD and Bald: plain, SIMD, wasm64, shared, PIE, threads,
  exceptions and WASI. Then about 36,000 damaged copies of them.
- Modules from [a generator](../verification/wasm_link_valid.mjs): every opcode with
  every operand type, each section with good and bad entries, and random
  code that grows by one instruction at a time while Node accepts it.

V8 is more lenient than the specification in a few places, mostly in unreachable code. The
generator lists them and avoids them.
