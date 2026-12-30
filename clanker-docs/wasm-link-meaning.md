# What a WebAssembly link preserves

`WasmLinkMeaning*` under `verification/` states what a finished module has to
keep of the files it was linked from. A proved checker decides it for any
linker's output. This is for the Lean WebAssembly linker to prove about its own
output, and it already checks LLD and Bald. [The claim about whole links](wasm-link-claim.md) builds on it.

## Run it

The command takes a module, then the arguments that `wasm-ld` was given:

```sh
export LEAN_PATH=$(mktemp -d)
(cd verification && python3 ../scripts/compile-lean.py --deps WasmLinkMeaningProofs --exe WasmLinkMeaningReplay)
wasm-ld --no-entry main.o -L lib -lhelpers -o out.wasm
"$LEAN_PATH/WasmLinkMeaningReplay" out.wasm --no-entry main.o -L lib -lhelpers
```

`scripts/check-lean-formats.py --format wasm` builds it and runs
[the test](../verification/wasm_link_meaning.py). It links C, C++ and Rust programs
and random archives with LLD and Bald, and includes Bald's incremental relinks. In a small
module from each linker it then flips more than 800 single bits, and each of those must be
rejected. So must valid modules with one wrong call, address, byte or export, modules from before an edit,
and links of damaged objects. For large programs, compile the checker
with `compile-lean.py --opt 2`. SQLite then takes two seconds, and a Rust program with
7 MB of code about ten.

## The statement

A link gives each function, global, table, tag and data segment that it uses a
number, which is an index or an address. [`Preserves`](../verification/WasmLinkMeaning.lean)
says that one choice of numbers (`Image`) explains the whole module:

- The function at each number has the input's type and body, byte for byte,
  except in relocated fields. A field holds the number of the definition that its
  symbol resolves to. So a call of the right type to the wrong
  function fails, because the body found there is not that definition's.
- The offset of a load or store is the address that the field means, not only modulo 2^32, since an engine adds it without
  dropping a carry. LLD writes an address below zero as if it wrapped. Bald and the Lean linker refuse such a link.
- Data is in memory in the same way when the module starts, aligned, not at address
  zero, and apart from other data and from the stack.
- A function's address is a table entry that holds that function, and no
  two functions share one.
- Each export is what the inputs define by that name, and required ones exist. An
  `export_name` takes the place of the symbol's name.
- Memory and the globals that hold addresses are as wide as `-m` and every input say. Code need not
  depend on that, but the host sees the type of an exported memory or global.
- Each constructor that a live file lists runs once, in order of priority, either
  through `__wasm_call_ctors` or in the wrapper of each exported command.
- Symbols that the linker defines hold what programs rely on. For example,
  `__heap_base` is above all data, and `__start_x` to `__stop_x` covers
  the segments named `x` that are kept, without gaps. No segment that has to stay is missing.

- With shared memory, one thread fills it, and each has its own thread-locals. See [below](#start-up-and-threads).

[`check_sound`](../verification/WasmLinkMeaningCheck.lean) proves that a module
which passes satisfies all of this. [`WasmLinkMeaningProofs`](../verification/WasmLinkMeaningProofs.lean)
draws out what it means for direct calls (`call_exact`), function pointers
(`pointer_exact`, `pointer_injective`), exceptions (`tag_exact`, `tag_injective`) and storage (`storage_disjoint`).

`WasmLinkMeaningFind` finds the numbers by following the module from its exports. It
is not trusted, since `check` decides whether they fit. Names in the module are never read,
so stripped output is no different.

### Modules that a loader places

The code of a shared module finds addresses in globals, some of which the start function sets. Addresses in
data are stored by `__wasm_apply_data_relocs`, called the relocator here. `startup` in
[`WasmLinkMeaningStart`](../verification/WasmLinkMeaningStart.lean) runs both without knowing where the
module will be. Each result is an `Address`: an offset from zero, from `__memory_base`, from
`__table_base` or from the value that the loader puts in an imported global. If either function
does anything else, the module is refused. The start function may also clear memory. `Preserves` then says:

- A number in `Image` counts from the module's base, and all segments are placed from there.
- A field that holds an address holds the right offset from the right base once the relocator has run.
- The start function sets only globals that hold addresses. Memory is what the segments and it leave.
  The relocator writes only to such fields, or where nothing that is used stands.
- A name that another module may replace is reached through an import, also from the file that defines it.
  `Link.replaceable` says which: those that the module exports, unless `-Bsymbolic` is given. Without shared memory,
  thread-locals are not among them, as a loader cannot tell their addresses.
- The bounds `__start_x` and `__stop_x` of a section with nothing in the module may be left to the loader, as wasm-ld does.
- If segments `x` consist of strings, linkers may merge these. Then `__start_x` to `__stop_x` covers each of the strings and nothing else but zeros, in any order
  (`Link.Encloses`). A thread-local segment `x` is not between the bounds, since it is part of the threads' block.
- A name that a shared library on the command line supplies takes the place of a weak definition.

`global_exact` draws out what this means for code that reads an address from a global. That the loader puts the right
addresses in the imports, clears the module's part of memory, and calls the relocator before anything else, is assumed.

## Start-up and threads

All threads run the start function of the same module, on the same memory. With `--shared-memory` it has to do its
work once, in whichever thread comes first. [`WasmLinkMeaningThreads`](../verification/WasmLinkMeaningThreads.lean) reads
its code, with the code of the functions that it calls in place of the calls. `boot?` accepts only the form that wasm-ld gives it (`once`), and says what it writes to memory
and globals. `byteAt` is memory after that. `Link.Begins` then requires that

- shared memory has no active segments, as every thread would copy those over what others have changed;
- the word that marks memory as filled is apart from all data and the stack, and is the exported `__wasm_init_memory_flag`;
- the start function changes no global that belongs to the program;
- an imported memory is written wherever the program has data, zeros included;
- thread-locals lie in one block, whose size and alignment are `__tls_size` and `__tls_align`.

`__wasm_init_tls` must copy the block as it was at the start to the address it is given, and make
`__tls_base` and every global with the address of a thread-local lead there (`SetsUp`, `threadPointer`). An exported
thread-local is an offset from `__tls_base`, with and without shared memory. `dylink.0` flags it as one.

In a module that a loader places, the flag and the block count from `__memory_base`. The loader is taken to have every thread
call `__wasm_init_tls`, so globals need not lead to the first thread's copy before that. Addresses inside a thread-local
are also stored then, and others by the relocator. Without shared memory there is one block, and `__tls_base` leads to it from the start.

[`WasmLinkMeaningThreadsProofs`](../verification/WasmLinkMeaningThreadsProofs.lean) has an interpreter for these instructions, and proves that reading
the code this way agrees with running it:

- `start_first`, `start_shared`: an instance that finds the flag at 0 leaves memory as `byteAt` says, and the flag at 2.
- `start_later`: one that finds 2 changes neither memory nor its globals.
- `start_between`: one that finds 1 waits, and changes nothing after it wakes up.
- `thread_exact`: `__wasm_init_tls` fills the new block and changes no other byte.

Each theorem follows one thread. That threads take turns correctly rests on the atomic exchange, which only one of them can win,
and on the flag becoming 2 after everything else is written. A thread that runs `__wasm_init_tls` must pass room for
`__tls_size` bytes, aligned to `__tls_align`.

## What is left free

- Order, padding and the length of LEB128 fields. `Same` reads the
  output's own encoding, so `--compress-relocations` needs nothing special.
- Things that the exports do not reach. They may be kept or removed, and are not checked if kept.
  [A Bald test](../crates/bald/tests/incremental_relinks/wasm_room_layout.rs) requires that it keeps no unused function.
- The size of memory, as long as everything fits, and its limit. `Starts` in `WasmLinkFinish` states both
  for the Lean linker.
- Zeros at the end of data. They may be in the module or left out, as memory starts as zero.
- `i32.const 0`, `drop` and `nop`s before the final `end` of a body. Bald leaves them as room for edits, and `bald.room` sections
  too. The same Bald test checks how much.
- Whether a function's number has its body or a call that passes its arguments on to the body, which
  Bald leaves behind when an edit outgrows a function's place (`Runs`).
- Whether equal strings share storage.
- What `__tls_base` holds before anything sets it.
- How many globals or trapping functions stand for the same missing symbol. A
  claim about one says what it contains, not which one it is.

## Behavior worth knowing

- A file that only takes a function's address declares it as `void()`, whatever
  its type. wasm-ld compares types only in files that also call the function, and replaces a call
  of the wrong type with one that traps. So does `Link.address`. A weak reference with the wrong type finds null.
- When several files define a function with different types, wasm-ld and Bald keep the first type, even if a later
  definition is strong. Calls with another type trap. The checker expects the strong definition and refuses such modules.
- A file can only use a tag with its own type. wasm-ld warns of any other and writes an invalid module, so `Link.tag` is an error then.
- `--wrap=f` makes every reference to `f` one to `__wrap_f`, also in the file that defines `f`. If nothing defines
  `__wrap_f`, it is an import, even for weak references.
- wasm-ld runs the constructors of every object named on the command line and of
  `--whole-archive` members. Those of a member that was loaded to supply a symbol run only if
  something in it is live after garbage collection. `Image.live` is that set of files.
- A loaded archive member with nothing live in it keeps no constructor of its own. But if it lists a function that the module has anyway, as when it shares
  an `inline` constructor with a live file, wasm-ld runs that function for the member too: it checks whether the function is live, not the file.
  `Link.runs` says so, and Bald does the same since 2026-12-29.
  The function may also come from a shared library. wasm-ld then calls its import once for each member that lists it.
- An `inline` function can be a constructor in one file and an ordinary function in another. The file that keeps the COMDAT group may be the one that
  does not list it. A list of constructors names functions, so each entry runs what the link chose for the name, also if its own copy was discarded, and
  two entries run it twice (`Link.lists`). Only a local function goes with its group. A missing weak constructor traps.
- One strong reference to a missing name makes all its weak references strong. They
  then get the import too, instead of null. `Link.wanted` holds the strong one.
- A stub library, which is text that starts with `#STUB`, lists functions that the host
  supplies and what each needs exported in return. A weak use is enough to load and export those, but
  only a strong use imports the function.
- For a missing function's relative table index, wasm-ld 23 writes 0, which code turns into
  the first table entry. The checker rejects that. Bald writes the null address. The same goes for missing
  hidden data in a shared module, where wasm-ld writes `__memory_base`.
- If a program at a fixed address does not export `__wasm_call_ctors`, wasm-ld 23 lets
  `__wasm_apply_data_relocs` run the constructors first, which then see data without its addresses.
  The checker rejects that. Bald [leaves them out](../crates/bald-wasm/PARITY.md).
- `--export-all` exports `__wasm_call_ctors`, so exported commands no longer run the
  constructors themselves.
- A reference to `__start_x` keeps no segment `x`. Clang marks those that are `used` to be
  retained, which works only if something else makes their file live.
- `used` on a local symbol keeps nothing in wasm-ld. Bald keeps it, and so runs the
  constructors of its file. `WasmLinkMeaningReplay` tries both.
- An archive member is loaded in the middle of the file that needs it. "First weak
  definition" therefore means first in reading order, not file order.

- With `--compress-relocations`, wasm-ld 23 writes the type index of a block as an unsigned number in one byte, up to 127. Engines read
  a signed one there, so 64 means that the block has no type. `Same` asks that a type after the start of a block reads the same both ways (`opens`). Bald writes
  two bytes. It takes more than 64 types in blocks or indirect calls to see this.
- If something has to run constructors, wasm-ld 23 has every exported function run them first. That includes `__wasm_init_tls`,
  so they use address 0 for the thread-locals of a new thread. The checker rejects that. Bald exports it as it is.
- For a thread-local whose address code takes from a global, wasm-ld 23 stores only the offset in the first thread.
  The checker rejects that. Bald stores the address. In shared modules without `--shared-memory`, where no thread
  calls `__wasm_init_tls`, wasm-ld gets `__tls_base` wrong too, and Bald does not.
- A `static` function that is `used` can have the flag that exports a symbol. wasm-ld ignores it there, also with
  `export_name`. Bald exports the latter. The checker accepts both.
- `--export-all` also exports parts of the start-up code, such as `__wasm_apply_global_relocs`. The checker takes them for what they are
  by name (`Link.Internal`) and says nothing about them.

## What is assumed

- Which archive members are loaded, and which of several weak definitions wins.
  `resolve` follows wasm-ld, and the tests compare it with both linkers on random inputs. `Chosen`
  proves only that the choice is a definition, and the strong one if there is one. The same
  goes for which missing names have a strong reference, and for what stub libraries say.
- The [readers](link-wasm.md#reading-files) of objects and modules, as far as they are not proved.
- Every index in an input's code has a relocation, except memory 0 and table 0. `Related` in [the claim](wasm-link-claim.md#what-it-says)
  states this, and LLVM's objects meet it. Table 0 has to be the table of functions if a file imports a table and has no table symbols
  (`Preserves.table`). `readObject` refuses a file with any other table that has no symbol, as LLD does (`WellFormed.tables`).
- The module is valid, which is stream 21's subject.
- Debug sections are not compared.

`-r` is an error here. [Object files from `-r`](link-wasm.md#object-files-from--r) have their own
statement.
