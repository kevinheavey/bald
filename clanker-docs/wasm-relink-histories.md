# Long histories of WebAssembly relinks

The [relink fuzzer](../scripts/README.md#relink-fuzzing) edits a generated program hundreds of times
and links each version through the cache and from scratch.
`BALD_RELINK_FUZZ_LEAN` also holds each cached link against the
[validity](link-wasm.md#checking-validity) and [meaning](wasm-link-meaning.md) checkers.

## What it checks

- Null links, in-place patches and full links must be byte-identical to a link from scratch, until the first
  re-placing patch.
- After a re-placing patch bytes may differ. The program must then return the same
  value, run its constructors in the same order, have the same exports and the same custom section.
- `WasmLinkValidMain` accepts every module. So does `WasmLinkMeaningReplay`.

The programs have COMDATs, merged strings, constructors with priorities, exceptions, indirect calls, jump
tables, thread-locals, WebAssembly globals, custom sections, sections with `__start_` and `__stop_`, weak
and hidden symbols, imports, data that only the host reads, by its export, and archives of which two may
define the same names. Edits also
toggle link flags. The generator makes no `-r` files, bitcode or mutable-globals imports.

## What it found

Every Bald bug was in re-placing patches. The tests are in
[`wasm_fast_relinks.rs`](../crates/bald/tests/incremental_relinks/wasm_fast_relinks.rs).

| Bug | Test |
| --- | --- |
| An archive member stayed, with its constructors, when only a weak reference to it was left | `weak_references_keep_no_member_an_edit_stops_requesting` |
| So did a member that only such a member asked for | `members_go_with_the_only_member_that_requests_them` |
| A constructor that a member lists, but of which another input has the copy used, ran for the member after the edit's code stopped using it. Nor did it follow what else keeps the function, once an unused member could run it | `a_constructor_a_member_shares_runs_as_often_as_in_a_full_link` |
| Constants moved outside `__rodata_start` and `__rodata_end`, or variables between them | `read_only_data_stays_between_its_bounds` |
| An exception tag that no unit defines any more was still exported | `a_tag_an_edit_stops_defining_is_no_longer_exported` |
| Constructors kept their order when an edit made a full link load members in another. Another session fixed this first | `constructors_run_in_the_order_members_load` |
| A member that an edit loads lost its custom sections, and parts of a custom section kept their old order | `a_member_an_edit_loads_brings_its_custom_sections` |

Later runs that crossed one edit at a time with each option found two more, in
[`wasm_replace_bindings.rs`](../crates/bald/tests/incremental_relinks/wasm_replace_bindings.rs). Both are in
`a_patch_describes_its_table_and_data_as_a_full_link_does`:

- With `--unresolved-symbols=import-dynamic`, a table that a patch made went before `dylink.0`, so no engine loaded the
  module, and `dylink.0` kept the old table size and alignment.
- A table that a patch made started at slot 1, whatever `--table-base` said.

The meaning checker was wrong about correct modules with `--export-all`, with segments between
`__start_` and `__stop_` that garbage collection dropped, with local symbols marked `used`, and with
functions that a patch had moved. In shared modules it was wrong about the bounds of sections with nothing in them.
It now accepts them.

Most failures took 20 to 150 edits. COMDATs and weak symbols make most edits link in full, so at first only
3% of the links were re-placed. The `rust` variant, which has neither, re-places one in six and found
the custom section bugs in minutes. If you add a construct, check in the summary
that `Replace` stays common in some variant.
The other variants toggle `--emit-relocs` and `--incremental`, which leaves almost no room for re-places: `roomy` and
`plain` always keep it, for C objects.

CI runs [a short fixed set](../verification/wasm_link_histories.py) in 40 seconds.

## Runs

Each seed is 300 edits, on four cores. Seeds are new after each fix.

| Variants | Seeds | Minutes | Found |
| --- | --- | --- | --- |
| `units`, while the generator grew | Not counted | 20 | The bounds and tag bugs, and most of the checker's |
| All but `rust` | 87 | About 40 | Nothing |
| `rust` | 48 | 9 | The custom section bugs, in seven seeds |
| `rust`, after the fixes | 28 | 5 | Nothing |
| All seven | 128 | 22 | Nothing, in 8,882 patches, of which 2,128 re-placed units |
| `shared` and `pie`, once the meaning checker judged them | 56 | 15 | Nothing, after two mistakes of the checker in shorter runs |
| `roomy` and `plain`, once C objects were re-placed | 36 | 26 | Nothing, in 1,242 re-places |

These ran on 2026-12-23. The two bugs with members that stay were found while the generator was being written.

## Edits that stay full links

Rust programs, Lua and SQLite were edited and relinked on 2026-12-23. An edit that adds or drops a constructor or an export
links in full: a re-place keeps the image's constructor calls and export list. So does one that adds a Cargo
dependency, which changes the command line. Only `--incremental` links keep room for a re-place.

In C++, a function that several objects define, such as a template or an inline
constructor, links in full. The re-place state keeps neither which copy the link chose nor the order of
the inputs, so a re-place cannot show that a full link would choose the same one. In a program of 13 objects that use
`std::map`, this was the only refusal, for 29 of 31 edits. The other two were patched in place.
The other refusals are in [compatibility.md](compatibility.md).

### After refusals in a row

A link that keeps room and records for a patch takes about 300 ms of CPU and 470 to 540 MB for a `-g` module of 15.6 MB,
and one that keeps none 80 ms and 155 MB. So after three refused patches in a row, links leave
the room and records out until the next attempt: four links pass without a patch, then 8, and so on to 64. A patch that is made
starts the count again, and lets one refusal pass, of up to four. Of twelve series of 24 edits of small programs, with
and without `-g` and a shared inline function, the only one that rested was the one without any patches. The others patched the same edits as before.
Null links stay proved. `--stats` prints `incremental link resting`.
