# Checking Rust control flow in Lean

[Register execution](dyn-mir.md) also checks the direct retention loop at the level of individual operands and proves the bounds checks.

Which paths of the production linker lead to the provider chosen by
[the metadata model](dyn-select.md)? The new replay checks the compiled
control flow for the direct-library loop and the metadata lookup. The
earlier projection of selected branch conditions remains a separate check.

## Reading the compiler text

[DynRust](../verification/DynRust.lean) locates a unique function signature
in rustc's textual MIR. Lean checks the block numbering and reads branch
operands, switch cases, default edges, jumps, call returns, successful
assertions and exits. For straight-line statements it looks up the
complete sequence in [an instruction dictionary](../verification/DynRustCode.lean).
There is no catch-all action for unknown statements.

The machine can finish, fail or suspend at a block. For arbitrary step
budgets, including partial loops, `simulation` and `verified` show that
the decoded graph has the same result as fetching and decoding each
block from the compiler text on demand. This proves consistency between
two ways to execute the recognized text under the same block semantics.

## Running the calls

* [DynRustCalls](../verification/DynRustCalls.lean) follows literal and
  versioned definitions, typed fallback references, import kind conversion,
  membership and removal. It handles weak references to dropped providers.
* [DynRustRetain](../verification/DynRustRetain.lean) proves termination
  within 12 steps per input plus six steps. With distinct library IDs, the
  loop keeps exactly the first used occurrence of each SONAME. An unused
  earlier copy can supply the identity key without being kept.
* [DynRustProvider](../verification/DynRustProvider.lean) proves the
  metadata branches and connects a selected version to the index read
  from the version writer's stores.
* [DynRustNested](../verification/DynRustNested.lean) executes all 14
  recognized bodies together. It constructs the identity table, applies
  retention, visits candidate definitions in order and runs the nested
  lookup and reference closures. For any text bundle satisfying
  `Program`, `selected` returns the metadata of the modeled winner.
  The same theorem covers execution of the checked graphs. The
  [combined checker](dyn-link.md) derives use flags from input files.

## Trust boundary

This is a normal-path interpretation of selected MIR. The mapping of
straight-line blocks to operations, typed locals, valid indexing, borrow
and iterator contracts, allocation success, map and slice behavior and
prepared library views are reviewed assumptions. The index in a prepared
view must refer to the corresponding library. Cleanup paths are treated
as unreachable. Lean does not validate rustc, Rust ownership or memory
semantics in general, exceptional exits or the meaning of every rendered
MIR statement. Other feature-specific MIR projectors have their own
translation boundaries.

## Reproduction

Run the following with the modules built on `LEAN_PATH` and the debug
linker built from this checkout.

```sh
scripts/check-aeneas.sh /path/to/aeneas
python3 verification/dyn_select_native.py --linker target/debug/bald-elf
```

The [text replay](../verification/DynRustReplay.lean) reads 105 blocks
from 14 freshly compiled bodies and rejects 228 instruction and edge
changes. No CI job runs it. The [native replay](../verification/DynSelectReplay.lean)
executes the checked graphs on 2,560 Rust decisions. It also checks
16 linked images and rejects 32 changes. These finite checks compare the
models with production behavior. The quantified statements are conditional
on the semantics described above.
