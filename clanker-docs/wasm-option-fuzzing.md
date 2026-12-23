# Fuzzing WebAssembly options

`fuzz-options-wasm` compiles random programs and links each with eight random
sets of options, with Bald and the pinned `wasm-ld`. It is in the sweep of
`scripts/test-all.sh`, which runs nightly. The code is in
`crates/bald-test-support-fuzz/examples/fuzz-options-wasm/`.

```sh
cargo build --release --locked -p bald-test-support-fuzz --example fuzz-options-wasm
cargo build --release --locked --no-default-features -p bald-wasm
target/release/examples/fuzz-options-wasm 60 SEED --bald target/release/bald-wasm --jobs 4
```

It needs Node 24, `clang` and `llvm-ar`. Case `N` uses seed `SEED + N`. A finding keeps
its directory, with the options in `linkN.json`. The Lean checkers join in if
`LEAN_PATH` holds them:

```sh
export LEAN_PATH=$(mktemp -d)
(cd verification && python3 ../scripts/compile-lean.py --deps WasmLinkValidFile \
  --exe WasmLinkValidMain --exe WasmLinkMeaningReplay --exe WasmLinkReadMain)
```

## What it covers

- **Programs:** strong, weak and hidden functions and data, COMDATs, mismatched
  signatures, missing symbols, constructors, thread-local data, strings, start/stop
  sections, aliases, exceptions, vectors and wasm64. An assembly file adds tables of
  references, globals and custom sections. Some programs have
  so many functions or so much data that numbers need another LEB byte.
- **Inputs:** any order, objects, archives, thin archives, `--start-lib`, `--whole-archive`,
  response files, and the output of a first `-r` or `--shared` link by either linker.
- **Options:** output kinds, exports, undefined symbols, `--wrap`, memory, tables, GC, stripping,
  merging, compressed relocations, features and `--emit-relocs`.

## What it checks

- Both linkers accept a link or both reject it.
- The modules have the same imports, exports, tables, memory, custom sections and
  features, and each test function returns the same number. That includes PIC
  modules with a library, and a second thread.
- Bald writes the same bytes with one thread, with four, and through a relink cache from other options.
- LLVM and Lean read the symbols and relocations of `-r` output. LLVM reads those of `--emit-relocs`.
- Lean accepts the module, and finds that it means what the inputs say.

The differences that it allows are those in [PARITY.md](../crates/bald-wasm/PARITY.md).

## What it does not check

- `WasmLinkMeaningReplay` runs only on executables without a first link. It refuses about
  a third of those: it does not support `--warn-unresolved-symbols`, `--unresolved-symbols=ignore-all` and
  `import-dynamic`, `--allow-undefined-file`, `--allow-multiple-definition` or small pages. It also refuses programs that define a function with
  two types. When it refuses wasm-ld's module too, the campaign ignores that.
- LLVM cannot read relocations of compressed fields.
- Node 24 cannot load modules with 1-byte pages, so only their interfaces are compared.
- There is no bitcode. `scripts/difftest-wasm-resolution.py` covers LTO.

## What it found

Runs on 2026-12-22 and 23, with wasm-ld 23, 2 to 4 jobs and a new seed each time:

| Run | Programs | New findings |
| --- | --- | --- |
| Short runs while writing the generator | about 3,000 | The first bug below, and most known differences |
| Two long runs, less than an hour together | about 4,100 | Known differences |
| 33 minutes | about 5,000 | The second and third bugs, and known differences |
| 8 minutes | about 1,000 | None |
| 50 minutes | about 7,100 | One known difference |
| Runs that kept every refusal of the Lean checkers, 16 minutes | about 1,900 | The fourth bug, and the checkers' mistakes |
| 32 minutes | about 5,400 | The fifth bug, and one known difference |
| 14 minutes | about 2,200 | The sixth bug |
| 60 minutes | about 12,500 | Nothing new: one effect of a known difference, which the campaign now allows |
| 10 minutes | about 1,800 | The seventh bug |
| 40 minutes | about 8,300 | The eighth bug, and two effects of known differences |
| 60 minutes | about 16,200 | No bug; one difference that was not yet in PARITY.md, and one effect of a known one |
| 60 minutes | about 13,200 | The ninth bug |
| 60 minutes, with all the fixes | about 11,300 | None |

Bugs in Bald, each fixed with a test:

1. `-u __wasm_call_ctors` did not stop exported functions from running the constructors.
2. A shared library's `__wasm_apply_data_relocs` counted as a definition for `--export` and references.
3. PIC code found an address for a missing weak function, instead of asking the loader, if the first
   reference was hidden and an unused archive member defined it.
4. `--export=__indirect_function_table` in a module without a table was an error even if the options allow missing names.
5. With `--no-gc-sections --wrap=f`, two definitions of `f` counted as a reference to `__wrap_f`.
6. With `--no-gc-sections --export-all`, PIC output reserved up to 15 bytes of memory too many.
7. With `--wrap=f`, a hidden reference to `f` also hid a missing `__wrap_f`, so its address came from
   Bald instead of the loader.
8. `--wrap=f` did nothing if only an archive member named `f`, and a file after the archive also defined
   what that member was extracted for. The campaign first took this for a known difference. A Lean checker
   refused the module, so two rules that excused missing wrappers are gone.
9. Archive members that wasm-ld leaves out stayed in the output if they refer to each other.

Mistakes in the Lean checkers and linker, also fixed: constructors with `-u`, `--export-all` and `--export-if-defined`,
`--import-memory=NAME`, `--max-memory=0`, exports of missing names, `--wrap` of missing functions, weak references with
the wrong type, and stack bounds in modules that do not use the stack.

The other differences were wasm-ld's, and are in PARITY.md.
