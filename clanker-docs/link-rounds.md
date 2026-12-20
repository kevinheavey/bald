# Observing an in-flight movement request

[The growing table fixture](../verification/link_moving.py) changes only
`right.o`. Its allocated `table` grows from 16 to 64, 256 and 1,024 bytes.
The unchanged `left.o` contains a PC-relative load of that table. Each
growth moves the table's address in the linked executable. A stale
displacement could read the old bytes even though `left.o` still matches
its cached input.

## What actually ran

[The private build](../verification/link_rounds.py) records calls in
[Closure::include and dependents](../crates/bald-elf-replace-moves/src/lib.rs).
It emits the incoming counter, image length, policy inputs, previous
names, required names, movement request and updated name set. It records
each changed key's input length and whole or partial status before and
after adoption. The service records include the actual `Tables::users`
answer, object and byte charges, both limits and the new round counter.
The verification harness requires the same routes, input files and
executable bytes from the ordinary and instrumented histories.

The table is the only nonempty unpinned section in these attempts.
For each edit the harness checks that every nonempty [allocation](link-rooms.md)
requests the new size and that the last such reservation equals the
address of `table` in the committed image. It decodes the signed displacement
of the load at `target` and requires that the effective address equal
that same symbol value in both builds.

Each of three successive edits triggered **one** successful movement
round. All three named `table`, started with `right.o` whole, found
`left.o` and finished with both objects whole. The count was two against a
limit of 64. The costs were 1,824, 2,016 and 2,784 bytes against a limit
of 1,048,576. The costs include the input object headers and symbol tables.

## How Lean checks the records

[Replay](../verification/LinkRoundsReplay.lean) compares the observed old
image length with the output length before the operation. It reads all
five direct ET_REL inputs in command order, checks file lengths and
derives the definitions and references matching the accumulated names.
The production shelf omits directly edited objects from the reader
tables. Replay requires each omitted edit to be whole already, and checks
that the service reply is a permutation of the remaining matching keys.
It uses the service's order when reconstructing the changed vector.

[LinkRounds.adopted](../verification/LinkRoundEvidence.lean) proves that a passing reply and successful
[adoption step](link-adoption.md) put every matching key in the whole
set. This includes the edited provider itself. The checker computes
both budgets from file sizes and policy inputs, applies the translated
step and compares the resulting vector, whole set and counter with the
next records. It requires the supplied moved names to occur among the
requests. Within one invocation the next round must continue from the
previous state. Removing the reader must fail the ELF comparison, before
any budget or final state comparison. Eight other controls per round
corrupt the inventories, requests, costs and counter.

[Field coverage](link-closure-mir.md) reads both executable layouts
and the final whole inputs from the same transcript. In all three edits
that set covers every changed physical field. Removing either the
provider or its unchanged reader fails this test, giving six negative
controls. The [reservation replay](link-rooms.md) separately predicts
the two allocation attempts and the complete round between them.

Run `scripts/check-relr-proof.sh --images` to exercise this fixture.
The comparison assumes stable direct inputs, faithful observations and
simple whitespace-free ASCII names. It checks successful address movement
on static x86-64 with the fixture's edited keys and moved symbol. It does
not infer the whole set of symbols requiring movement in arbitrary links,
nor exercise promotions, intervening unrelated retries or failed adoption
callbacks. The general three-round limit and error cases are addressed
by the [movement proof](link-adoption.md).
