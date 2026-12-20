# Kernel checks for the Rust RELR edit path

The [Aeneas edit proof](relr-rust-decode.md#editing-the-reopened-table)
now covers the behavior of all seven functions below in the context of
the reader and editor. It runs without the Python translators. The
separate check described here still binds the standalone Lean history to
the exact text of the workspace compiler's MIR.

This check uses dev MIR emitted by rustc 1.100.0. The certificates
provide a second way to check the routing and rollback contracts
without trusting a symbolic interpreter written outside Lean.

[RelrValidateMir](../verification/RelrValidateMir.lean) gives each
supported instruction two meanings. One prints its MIR syntax, including
the local numbers, branch destinations and unwind edges. The other
executes it over locals and the three queues. The
[certificates](../verification/RelrValidateEdit.lean) are lists of blocks
with typed instruction constructors. They have no arbitrary text fields.
Block indices come from list positions.

The [checker](../verification/RelrValidateText.lean) selects one body per
signature, checks the field declarations behind numeric projections and
copies every nonempty line from the first block through the last block
into Lean string literals. For each body the Lean kernel checks by
reflexivity that the certificate prints those exact lines. The equality
includes cleanup blocks. No Python decoding of instructions or branch
choices participates in this comparison.

## What the same blocks compute

| Rust function | Lean result for every input in the model |
| --- | --- |
| `packable` | `pack_exact` compares the actual kind to the supplied relative kind, tests the symbol and checks the low address bit. |
| `retained` | `keep_exact` preserves the original site exactly when the callback says it survives. |
| `route` | `route_exact` distinguishes an unpacked row, a packed row with its mapped offset and an unmapped refusal. Both successful paths carry the original row. |
| `EditPlan::push` | `push_exact` preserves all queue prefixes and appends either the original residual row or the site and the little-endian addend write. |
| `Writes::put` | `put_exact` discharges the queue operation used by push, including elision of empty writes. |
| Predicate in `without_table` | `predicate_exact` checks the captured kind and the call to `packable`. |
| `without_table` | `withoutTable_exact` rejects exactly when packing was requested and some incoming row is eligible. Otherwise it returns the full incoming slice. |

`Validate.rewrite_eq` replaces the retention and routing loops of
`RustEdit.routed` with executions of these blocks over arbitrary lists.
`rewrite_of_records` supplies a concrete representative for each abstract
record at any relative kind. The forward proof also handles any other
choice of nonrelative kinds. `Validate.rewrite_exact` then derives the
published bytes, remaining rows and exact queue rollback on either
space or mapping refusal under the [transaction
theorem's](../verification/RelrRustEdit.lean) layout and size bounds.
[RustEdit.fileTransaction](../verification/RelrRustHistory.lean) now calls
`Validate.rewriteAt` with the two raw row offsets returned by the file
scanner. `file_rewrite` establishes equality with the previous extraction
even when publication would overflow. The interpreter's step limit bounds one invocation of an acyclic body.
Induction covers the unbounded lists. Exhaustion and stuck executions
are distinct from Rust returning a refusal.

## Reproduction and assumptions

Run `scripts/check-relr-proof.sh`. The check uses fresh MIR from
`bald-elf-replace-relr` and `bald-elf-replace-elf`. It also requires
seven altered bodies to differ from the certificates. To inspect the
exact equalities, see [RelrValidateText](../verification/RelrValidateText.lean).
The checker derives the source span of the unique
`|record| packable(record, relative)` expression and checks it in both the
predicate signature and the caller. Moving the expression preserves this
check. A missing or ambiguous expression or changed MIR shape fails it.

The model assumes rustc emits faithful, well-typed MIR with valid borrows
and move uses. Immutable references denote values, mutable references
name distinct queues and the signed addend is a 64-bit bit pattern.
Allocation succeeds, callbacks are pure and the usual Rust library
contracts apply to option handling, iterators, bytes and vectors. The
instruction semantics, rendering, selection of function text and mapping
of Rust fields to model inputs still require trust. This check covers
normal returns. It makes no assertion about panics or optimized machine
code. The surrounding driver, movement policy, mapping callback and
retirement callback require their own evidence. Loop control, finish,
publication and truncation still rely on the
[existing extraction](relr-pipeline.md#crossing-the-rust-boundary).
All checks run outside production.
