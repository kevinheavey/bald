# What a WebAssembly link preserves

`WasmLinkMeaning*` under `verification/` states what a finished module has to
keep of the files it was linked from. A proved checker decides it for any
linker's output. This is for the Lean WebAssembly linker to prove about its own
output, and it already checks LLD and Bald.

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
- Data is in memory in the same way when the module starts, aligned, not at address
  zero, and apart from other data and from the stack.
- A function's address is a table entry that holds that function, and no
  two functions share one.
- Each export is what the inputs define by that name, and required ones exist.
- Memory and the globals that hold addresses are as wide as `-m` and every input say. Code need not
  depend on that, but the host sees the type of an exported memory or global.
- Constructors of live files run once each, in order of priority, either
  through `__wasm_call_ctors` or in the wrapper of each exported command.
- Symbols that the linker defines hold what programs rely on. For example,
  `__heap_base` is above all data, and `__start_x` to `__stop_x` covers
  the segments named `x` that are kept, without gaps. No segment that has to stay is missing.

[`check_sound`](../verification/WasmLinkMeaningCheck.lean) proves that a module
which passes satisfies all of this. [`WasmLinkMeaningProofs`](../verification/WasmLinkMeaningProofs.lean)
draws out what it means for direct calls (`call_exact`), function pointers
(`pointer_exact`, `pointer_injective`), exceptions (`tag_exact`, `tag_injective`) and storage (`storage_disjoint`).

`WasmLinkMeaningFind` finds the numbers by following the module from its exports. It
is not trusted, since `check` decides whether they fit. Names in the module are never read,
so stripped output is no different.

## What is left free

- Order, padding and the length of LEB128 fields. `Same` reads the
  output's own encoding, so `--compress-relocations` needs nothing special.
- Things that the exports do not reach. They may be kept or removed, and are not checked if kept.
  [A Bald test](../crates/bald/tests/incremental_relinks/wasm_room_layout.rs) requires that it keeps no unused function.
- The size of memory, as long as everything fits, and its limit. `Starts` in `WasmLinkFinish` states both
  for the Lean linker.
- Zeros at the end of data. They may be in the module or left out, as memory starts as zero.
- `nop`s before the final `end` of a body. Bald leaves them as room for edits, and `bald.room` sections
  too. The same Bald test checks how much.
- Whether a function's number has its body or a call that passes its arguments on to the body, which
  Bald leaves behind when an edit outgrows a function's place (`Runs`).
- Whether equal strings share storage.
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
- One strong reference to a missing name makes all its weak references strong. They
  then get the import too, instead of null. `Link.wanted` holds the strong one.
- A stub library, which is text that starts with `#STUB`, lists functions that the host
  supplies and what each needs exported in return. A weak use is enough to load and export those, but
  only a strong use imports the function.
- For a missing function's relative table index, wasm-ld 23 writes 0, which code turns into
  the first table entry. The checker rejects that. Bald writes the null address.
- `--export-all` exports `__wasm_call_ctors`, so exported commands no longer run the
  constructors themselves.
- A reference to `__start_x` keeps no segment `x`. Clang marks those that are `used` to be
  retained, which works only if something else makes their file live.
- `used` on a local symbol keeps nothing in wasm-ld. Bald keeps it, and so runs the
  constructors of its file. `WasmLinkMeaningReplay` tries both.
- An archive member is loaded in the middle of the file that needs it. "First weak
  definition" therefore means first in reading order, not file order.

## What is assumed

- Which archive members are loaded, and which of several weak definitions wins.
  `resolve` follows wasm-ld, and the tests compare it with both linkers on random inputs. `Chosen`
  proves only that the choice is a definition, and the strong one if there is one. The same
  goes for which missing names have a strong reference, and for what stub libraries say.
- The [readers](link-wasm.md#reading-files) of objects and modules, as far as they are not proved.
- Every index in an input's code has a relocation, except memory 0 and, in objects
  without table symbols, table 0. LLVM's objects do.
- The module is valid, which is stream 21's subject.
- Debug sections are not compared.

Shared modules, `-r` and shared memory are errors. A module with shared memory
fills it from a start function, as does one that imports its memory and has zeroed data, so `byteAt` would have to describe what that
does. [Streams 42 and 43](lean-linker-roadmap.md#streams-35-to-47-features) can extend it.
