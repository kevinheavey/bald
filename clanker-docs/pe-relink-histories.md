# Long histories of incremental PE links

The [relink fuzzer](../scripts/README.md#relink-fuzzing) edits a generated
program hundreds of times, relinks it through the cache after each edit and
compares the result with a link from scratch. On 2026-12-22 and 23 it ran on PE
files with the [Lean checker](link-pe-image.md) judging every cached image.

## What it covers

Programs for x64 and i386, with lld-link's and MinGW's command lines, and for
ARM64 with lld-link's. Wine runs all but ARM64's. They have

- imports by name through jumps and address slots, delay-loaded imports and,
  for MinGW, imported data;
- exports with their import library, DLLs (ARM64 only), resources, thread-local
  storage, COMMONs, weak symbols, jump tables, archives and symlinked inputs;
- PDBs, control-flow guard tables, `/merge`, `/order`, `/opt:ref` and fixed images.

A patch that moves code is compared by what the program prints, its exports,
its resources and its PDB's records. Other links must match byte for byte.

About a quarter of the links are patches. Most of the rest are full links because
the edit changed the arguments or could change what the archives supply.
`/order`, `/opt:ref` and `--gc-sections` prevent or limit patches, so most
runs leave them out.

## What it found

| Bug | Effect | Test |
| --- | --- | --- |
| A patch moved `__delayLoadHelper2` but not the linker's calls to it | The program crashed at its next delay-loaded call | `a_moved_delay_load_helper_still_serves_its_thunks` |
| A patch in place kept a PDB's old x86 frame data | Debuggers unwound an edited i386 function by its old size | `i386_patches_in_place_rewrite_fpo_frame_data` |
| A patch adding an import used only through `__imp_` made no jump | The PDB lacked the function's name | `an_import_a_patch_adds_by_its_address_slot_gets_a_jump` |

The checker refused none of Bald's images. All three bugs left a well-formed image,
which the comparison with a fresh link caught and the checker cannot. Short runs
with the checker would therefore add little to CI, which already runs the fuzzer
on all five targets.

One difference is allowed. A patch appends its types to the PDB, so two modules
may describe one variable with different indices of equal types, and the PDB
lists the variable twice.

## Runs

Each seed is 300 edits. The seeds after each fix are new ones.

| Seeds | Minutes | Left out | Patches | Found |
| --- | --- | --- | --- | --- |
| 88 | 21 | `/order`, `/opt:ref`, `--gc-sections` | Not counted | The missing jump, and mistakes in the generator |
| 62 | 40 | The same | 4,729 | Nothing |
| 25 | 9 | Nothing | 384 | The x86 frame data |
| 64 | 41 | The same as the first | 5,037 | Nothing |
| 37 | 14 | Nothing | 864 | Nothing |

They ran on four cores. The first run stopped a seed at its first difference.
The delay-load bug was found and fixed before it, while the generator was being extended.
