# What the Aeneas fork can't translate yet

Handover of stream 157, 2026-12-30. The sessions reported these functions and constructs of Bald. All small programs were run again on
that day, with labels and `-strict-joins`, and Lean checked the results. The fork commit is `46696040568136c66f8e2ed485b084e4ccb634f4` (`lean-fixes`).

The programs are in `tests/gaps` on the fork's branch `stream-157`, which also has the history of the batch in small steps. To continue, take one, find the error, and
move the program to the fork's `tests/src` once it works. See [why changes keep the meaning](aeneas.md#why-changes-to-the-fork-keep-the-meaning).

## The pin

The pin on `main` is still e9982048. Commit 46696040 passes the tests of the fork: the outputs of all test programs that run here, the control tests, 358 random functions (28 rejected, none
different) and 720 calls of functions with labels and early returns, also with the passes for very large functions forced on. **Nobody has tried it on Bald's proofs.**

The small programs, the random functions and the forced passes ran just before the last change, which only stops the fork from splitting some `zip`s. The fork's own tests and the control
tests ran after it.

Before the pin moves:

1. Compare all entries of the catalogs (`scripts/compare-aeneas.sh`). Expect differences in entries with labels: two of the fork's own test programs changed (`LabelsWithJoins`, `RetainClosures`).
2. Run `tests/random_borrows.py` for about an hour with seeds that nobody used. 81570 to 81574 are used.
3. Run the proofs of the entries that differ, and the other checks for a new pin.

What lands in Bald then: the proofs of 131 (`archive_resolve`) and 139 (`Lazy::read`, `parse_inner`), moved back to the original Rust, those of 145 (`lex_line`) and 146 (`apply_section`,
`address_slots`), and the writers of 142 and 149 that wait for `context`.

## Works now (27)

If the notes don't say "Checked on Bald", only the small program was tried. The whole function can have more errors.

| Function in Bald, or the construct | Stream | Program | Notes |
|---|---|---|---|
| `archive_resolve` in bald-wasm-archive-lto, original steps | 131 | - | Checked on Bald: translates in 2 minutes with labels, and Lean accepts it. The proofs move back to the original steps |
| `Lazy::read` in bald-wasm-archive | 139 | - | Checked on Bald: 95 seconds with labels, and Lean accepts it. The finished proof has to be moved over |
| `get_mut(..).context(..)?`: `write_imports`, `write_exports`, `address_slots`, `route`, `Security::write` | 142, 146, 149, 151 | `get_mut_context` | 142's fix. anyhow's copy needs a model, such as `context_borrowed0` |
| the same with a trait of our own | 146 | `context_own_trait` |  |
| `apply_section`: `is_some_and` with a closure that writes | 146 | `is_some_and_writes` |  |
| `MemberLists::new`: the same with a captured `&mut` | 144 | `is_some_and_captured` |  |
| `lex_line`: `map_or` with a closure of two captures | 145 | `map_or_two_captures` | Finished proofs of definition files wait for it |
| constants of a type with a lifetime | 142 | `constant_with_lifetime` |  |
| `LocalImports::write`: the same in an enum | 149 | `constant_in_enum` |  |
| `Routes::new`: the same | 145 | `empty_routes` |  |
| `Routes::new`: match on the result of a trait method | 145 | `enum_from_trait` |  |
| `next_pe_default_library` | 145 | `found_in_two_loops` | With labels only |
| loops that call `Object::relocs` | 135 | `slices_of_objects` |  |
| `prepass_file`, first cause | 138 | `two_vectors_one_returned` |  |
| `zero_code_storage` | 149 | `commons_after_question_mark` |  |
| `apply_regular_before`: match on an indexed place | 141 | `enum_at_index` |  |
| `while let Some((a, b)) = moves[i]` | 147 | `while_let_at_index` |  |
| `Round { run: &mut Run }` | 131 | `nested_mut_method` |  |
| `parse_inner`: a borrow out of one of two arrays | 139 | `pick_of_two` |  |
| a loop over names | 139 | `doubles` |  |
| `Lazy::read` | 139 | `scan_symbols` | 720 results compared with Rust |
| rows of `&Custom` | 140 | `custom_rows` |  |
| the same in two loops | 140 | `custom_rows_nested` |  |
| `stop_anti_chains_and_report` | 144 | `loop_in_two_maps` | `IterMut` of maps needs a model |
| `Selection::supplant` | 144 | `values_mut_chain` | `ValuesMut` needs a model |
| `settle` in bald-pe-comdat | 148 | `settle_lazy` |  |
| found while reducing `settle`, not in Bald | 148 | `shared_from_field` |  |

## Begun (3)

| Function in Bald, or the construct | Stream | Program | Notes |
|---|---|---|---|
| `parse_inner`, `element_segments` in bald-wasm-parse | 139 | - | Translates (90 seconds, with labels). Lean still reported three errors in my extraction, from functions of other crates that I had left out. Try it with the entry's includes |
| `imports::run` in bald-wasm-imports | 136, 138 | - | "Could not match the contexts" at lines 236-254 and an internal error in the closure at 277-296. Took 40 minutes before the last speedups |
| `scan_merge_section_obj` | 138 | `checked_index_from_dependency` | Always worked in its own crate. The error needs the code of a dependency, not tried |

## Translates, but Lean rejects the result (5)

| Function in Bald, or the construct | Stream | Program | Notes |
|---|---|---|---|
| `dso_shadows`: `¬ b` in a tuple | 144 | `negated_in_tuple` | ELF. A finished proof waits only for this. `(¬ b : Bool)` would do |
| `select_with_displaced`: `enumerate` over `zip` over `iter_mut` | 144 | `zip_enumerate` |  |
| `global_addresses`: a closure that takes `&mut T` | 140 | `dedup_by_key` | 22 calls in Bald |
| `regroup`: `Iterator::scan` | 147 | `scan_state` | Same cause as `dedup_by_key` |
| `extend_with_retry`: `from_fn` handed on by value | 144 | `from_fn_by_value` |  |

## Not begun (64)

"ELF" marks those that a proof about ELF links waits for. Several share a cause:

- **"Cannot join borrows inside an ended shared loan"**: `custom_names`, `entry_of_borrowed_names`, `pairs_with_object`.
- **"detected a loop in the chain of ids"**, from closures that lend `&mut`: `lent_work`, `nested_mut_two_lifetimes`, `collect_definitions`.
- **`&mut` and `&` with one lifetime** ("Unreachable"): `same_lifetime_ranked`, `same_lifetime_struct`, `same_lifetime_twice`, probably `named_root`.
- **A closure that takes `&mut T`** has one result more than its trait: `dedup_by_key`, `scan_state` (above).
- **"set as non-endable"**: `captured_fallback`, `object_values`.

Two will stay hard: a vector of mutable borrows made by `collect`, and `&mut` of an enum that holds mutable borrows. For these, plan without the fork.

| Function in Bald, or the construct | Stream | Program | Notes |
|---|---|---|---|
| `prepass_file` in bald-layout-bin-classify | 138 | - | Its first cause is fixed (`two_vectors_one_returned`), the check in InterpReduceCollapse.ml and the enum of two mutable slices are not |
| `prepare` (bald-wasm-gc-roots), `load::run`, `definitions`, `replay` | 131 | - | Breaks to outer loops, nested borrows, no fixed point. Also `weak_names` |
| `export_spec` in bald-pe-definition | 145 | - | Too slow. Several speedups since, not tried again |
| `finish` in bald-layout-assign-finish | 149 | - | Out of memory. Several speedups since, not tried again |
| `VersionScript::indexed` | 140 | - | "Could not match the contexts". No small program |
| `gnu_value` and `table_value` in bald-layout-linker-names | 149 | - | Nested borrows. No small program |
| `layout` in bald-macho-layout, whole | 156 | - | Also needs `same_lifetime_twice`, `return_then_question_mark`. On `claude/stream-156-original` |
| `finish_relocate::relocate` | 151 | - | Four different errors, not reduced |
| `order` in bald-macho-library-search, `keep_library` in bald-layout-dyn-demand | 141 | - | Internal errors, not reduced |
| `dylink::tls_exports` | 136 | - | Internal error with `-strict-joins`. No small program |
| `str::trim_matches`, `trim_end_matches`, `find` with a closure, `ends_with`, `split_terminator` | 150, 145, 143 | - | Traits of patterns. `p.ends_with("a")` on its own translates, and fails if the traits of the searchers are excluded |
| `Routes::new`: an empty array as a fallback | 145 | `empty_fallback` |  |
| a variant with a parallel field | 131 | `nested_mut_two_lifetimes` | Loop in the chain of abstractions, as `lent_work` |
| generic `Reader` with a closure that hands out `&mut r.pos` | 139 | `short_field` |  |
| `layout::prepare`: names out of structures with a borrow | 140 | `custom_names` | "Cannot join borrows inside an ended shared loan". Same cause as the next two |
| `append_loader_strings` | 136 | `entry_of_borrowed_names` | Same cause |
| `alternate_names_among` | 148 | `pairs_with_object` | Same cause |
| `SectionFamilies::of` | 149 | `family_of_name` | Translates, but into 19,261 lines |
| `prepare` in bald-wasm-gc-roots: `*entry(..).or_insert(..) &= ..` | 131 | `weak_flags` |  |
| `weak_imports`: two `if` with pushes of two borrows | 136 | `weak_names` |  |
| `follow_aliases` | 142 | `entry_of_slices` | 142 found: works with numbers as keys |
| `relocations::apply`: a closure that lends `&mut work` | 142 | `lent_work` | Loop in the chain of abstractions |
| `collect_dso_definitions` | 144 | `collect_definitions` | Loop in the chain of abstractions |
| `static_ifunc::write` | 149 | `field_of_field_in_loops` | ELF. A borrow in front of both loops avoids it |
| `zero_storage` | 149 | `optional_common` | Same error as `field_of_field_in_loops` |
| `write_iplt`: a closure over `&mut Image<'_>` | 149, 146 | `put_into_image` | ELF, first for 149 |
| `write_iplt`, `write_x86_64`: the same with a pointer inside | 146 | `image_by_pointer` | ELF. A lifetime that stands for no borrow |
| `got::write`: "Key already registered" | 146 | `copied_places` | ELF |
| `settle` | 149 | `settle_callback` | ELF. A callback that writes to its argument, in a function that can't be inlined |
| `tls::write_impl`: a pattern for an array that is not Copy | 151 | `taken_apart_array` | ELF |
| `is_provided`: a returned closure holding another | 141 | `returned_closures` | ELF |
| `MemberResolver::resolve_filtered` | 144 | `resolve_filtered` | ELF |
| `simple::bind`: `&mut` and `&` with one lifetime | 148 | `same_lifetime_ranked` | ELF. "Unreachable" |
| the same in a structure | 148 | `same_lifetime_struct` |  |
| the same in `LayoutRequest` | 156 | `same_lifetime_twice` |  |
| `settle_front`: `Option<&str>` beside `&mut` | 140 | `named_root` | ELF. "Unreachable", probably the same |
| `sort_init_priority` | 147 | `table_read_by_closure` | ELF. Worked with an older fork |
| `StartStop::referrers`: `chunk_by(..).map(..)` | 155 | `chunk_by_map` | ELF. Crash (Not_found) |
| `Records::new`: the same crash | 138 | `chunk_by_filter` |  |
| `prepare_gc`: `split_off_mut` in `filter_map` | 155 | `split_off_jobs` | ELF |
| `gc_finish` | 155 | `marks_in_then` | ELF |
| `ignore_shared` | 144 | `nested_flat_map` | ELF |
| `append_loader_strings`: a closure in the closure of `flat_map` | 136 | `flat_map_of_split` | ELF |
| `handle_option` | 145 | `operand_and_counter` |  |
| `step_with_retry` | 144 | `retry_by_reference` | Crash (List.combine) |
| `ProviderCandidates::providers` | 144 | `flattened_providers` |  |
| `Providers::after`, also `reserve` and `script_discards` of 142 | 144 | `captured_fallback` | "set as non-endable" |
| `firsts`, `values` | 148 | `object_values` | Same message |
| `select_comdats_policy`: a closure that assigns a captured borrow | 144 | `assigned_in_map` |  |
| the same, collected into a Result | 144 | `pushed_in_map` |  |
| the same, a closure that calls another | 144 | `closure_in_branch` |  |
| `walk` in bald-coff-archive: `&mut` of an enum with mutable borrows | 145 | `enum_of_mut` | Hard: nested mutable borrows |
| `read` in bald-pe-resources-read | 149 | `lookup_of_impl` | Type error in what Charon gives |
| `KnownAddresses::new`: `iter_mut().collect()` | 151 | `collect_of_mut` | Hard: a vector of mutable borrows |
| `Planner::extend` | 151 | `moved_slots` |  |
| `addresses::resolve` | 151 | `request_apart` | "Unexpected bottom value" |
| `memory_values::assign`, `image_layout::prepare`: a closure around another | 138 | `own_closure` |  |
| `build_impl`: a function pointer with `&mut` | 152 | `chosen_function` |  |
| `try_fold` with a Result | 152, 156 | `try_fold` | Exclude `core::ops::try_trait::Residual` |
| `build_impl`: three loops with errors | 152 | `three_loops` | Tried without `-abort-on-error`, with labels |
| `layout`: "Unexpected return" | 156 | `return_then_question_mark` |  |
| `merge` | 156 | `closure_in_closure_map` |  |
| a type of ours called `Ordering` | 156 | `own_ordering` | Name clash |
| `merge`: names out of a structure with a borrow | 156 | `names_with_routing` |  |
