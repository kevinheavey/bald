# Checking the runtime tables of PE images

[`PeLinkRuntime`](../verification/PeLinkRuntime.lean) reads the tables that
Windows uses while a program runs: the exception directory, thread-local
storage, the load configuration and resources. It reads only the finished
file. It covers x64, ARM64 and i386, for images from any linker.

`Memory.checkRuntime` returns the decoded tables or an error.
`checkRuntime_sound` proves that an accepted image has all of `RuntimeFacts`.

| Module | What it states and proves |
| --- | --- |
| `PeLinkRuntimeMemory` | The image in memory. `pointer_some` says that a checked pointer is right at every base that the loader may choose |
| `PeLinkRuntimeSearch` | Binary search finds a row exactly if it exists, given ordered rows |
| `PeLinkRuntimeUnwind`, `PeLinkRuntimeArm` | Unwind records of x64 (versions 1 and 2) and ARM64 (full and packed) |
| `PeLinkRuntimeFrames` | Every function has a sound record, and chains end within the 32 records that Windows follows |
| `PeLinkRuntimeTls` | The template, index and callbacks. A loop over the loaded list calls exactly the decoded callbacks |
| `PeLinkRuntimeConfig` | Stack cookie, i386 exception handlers and control flow guard tables |
| `PeLinkRuntimeResources` | A search by type, name and language finds exactly the listed resources |

The command uses `examine` in [`PeLinkImageRuntime`](../verification/PeLinkImageRuntime.lean).
It runs the [image checker](link-pe-image.md) first and builds `Memory` from its
checked `View`. `loaded_agrees` proves that a pointer in this `Memory` is what the
loader leaves there.

## Run it

```sh
export LEAN_PATH=$(mktemp -d)
(cd verification && python3 ../scripts/compile-lean.py --deps --exe PeLinkRuntimeReplay)
"$LEAN_PATH/PeLinkRuntimeReplay" program.exe
scripts/check-lean-formats.py --format pe
```

[The test](../verification/pe_link_runtime.py) needs Clang, the LLVM
tools, both MinGW C++ compilers and Wine. It links the same programs with
LLD, Bald and, for MinGW, GNU ld. For each file it

- compares every decoded function, operation, table row and resource with `llvm-readobj`
- damages one field at a time and expects the matching error
- changes other bytes, which must not crash the checker
- asks Windows' `RtlLookupFunctionEntry` and `FindResourceExW` under Wine
  for each function and resource of the x64 C++ program.

## What it rejects

- **Overlapping functions.** A search inside the overlap could find either
  row. LLD and Bald copy such rows if an object has them. LLVM 18 writes
  them for `.seh_startchained`. Compilers do not. LLD 23 also makes them when it
  [folds catch blocks](pe-real-programs.md#what-it-found).
- **Resource names out of UTF-16 order.** LLD 23 sorts names by UTF-8, so it
  puts U+E000 before U+10000 and Windows can miss one. Bald sorts them correctly.
- **Pointers without a base relocation** in an image that can move.
- **Images for two machines** (ARM64EC and ARM64X), dynamic value
  relocations, indirect function rows, version 3 unwind records and ARM64
  vector-length operations. These are unsupported, not wrong.

## What it does not say

It does not compare unwind operations with the instructions of the
prologue, or read the data of a language's exception handler. It also
cannot tell whether a table has everything that the inputs asked for. That
is part of [the meaning of a link](pe-linker.md#what-a-successful-link-means).
