# Executing the direct library retention loop

The [production function](../crates/bald-layout-dyn-loader/src/lib.rs)
walks the direct inputs in order. Each used library contributes its
index unless an earlier retained index names the same identity. The
identity read precedes the use test, so a missing entry faults even for
an unused library.

[DynMirDecode](../verification/DynMirDecode.lean) parses operands and
compares control edges and statement sequences against the two reviewed
bodies for `retained_direct` and its closure. The 28 recognized operation
forms include range construction and advancement, discriminants, slice
lengths, captures, both index assertions and vector operations.
[DynMirFrame](../verification/DynMirFrame.lean) gives these operations
register semantics. Moves clear the source, shared borrows retain a value
and mutable borrows identify a register to update. A failed check stops
execution. [DynMirLoop](../verification/DynMirLoop.lean) proves the
captured lookup, short-circuit search and individual transitions.

## Results

* [DynMirRun.total](../verification/DynMirRun.lean) bounds the block
  budget using the length of the input. For any library count up to
  2^32 and any identity vector and use predicate, execution either
  returns exactly the ordered fold or fails precisely when the vector
  is shorter than the count. The predicate only indexes earlier
  retained positions. The bound permits position 2^32 minus one.
  `exact_text` transfers the result to accepted MIR text.
* [DynMirProvider.retained_direct](../verification/DynMirProvider.lean)
  obtains the library selection rule when IDs enumerate input positions.
  `computed` relates the identity vector to the [nested provider
  program](dyn-rust.md).
* [DynMirOutput.published](../verification/DynMirOutput.lean) obtains the
  exact sequence of names in the accepted output's DT_NEEDED entries.
  [The composed checker](dyn-proof.md) builds the numbering from input files.

The semantics cover these statements on normal paths and explicit index
failure. They rely on the compiler text format, value and borrow
interpretation, ID representation, iterator and collection contracts,
and available memory. They do not simulate unwinding, allocation failure,
general Rust aliasing or optimized machine instructions.

With the modules compiled on LEAN_PATH, run from the repository root.

```sh
python3 verification/dyn_mir.py --linker target/debug/bald-elf
```

The [probe](../verification/dyn_mir.py) compiles the private function
from its workspace source and invokes it on real shared-object views.
Lean matched 1,660 outcomes including 550 short-table panics. Changing
each of 84 operand occurrences changed the decoded program.
