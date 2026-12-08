# Verified incremental static ELF linking

Budget twelve engineer-weeks for one engineer familiar with Bald. The target is a correctness result about the observable output of a production x86-64 incremental link after a sequence of edits. The largest uncertainty is retiring a member or section between two patches. Its storage, names, references and unwind records have different owners in the cache.

| Weeks | Deliverable |
| --- | --- |
| 1–3 | Specify the ordinary static ELF fragment and build an independent fresh-link oracle. Compare archive selection, weak and strong winners, live contributions, relocation bytes and unwind coverage. Establish timings against main. |
| 4–6 | Verify ordered extraction and binding across object and archive edits. Include cascading pulls, a weak undefined reference, a new strong winner, duplicate-definition errors and retirement of previously selected members. |
| 7–9 | Prove collection from the new roots, including deleting the last external edge into a cycle. Connect the production planner, cached ownership and x86-64 PC32, PLT32 and 64-bit writes to the same section and symbol identities. |
| 10–12 | Compose the arguments across consecutive edits. Run differential and real-library histories, reproduce counterexamples, and compare cold, null, byte-only and structural relinks with main. |

Completion requires successful patches for the specified supported edit histories, agreement with a fresh link after each edit, rejection of conflicting definitions, and performance measurements on representative workloads. Comparing relocation bytes uses the same legal section addresses for both linkers. Image padding, reserved capacity and independent address choices can differ. A fallback on a required successful history leaves that history open. Proof counts and generated examples are supporting evidence. The final claim needs a chain from the actual ELF input and prior cache to the symbols, sections, bytes and state published for the next edit.

The performance gate covers cold links, null relinks, byte edits and structural edits under the normal production policy. Record baseline-versus-baseline noise on the same machines before choosing an equivalence margin. Compare the upper confidence bound for paired slowdown against that margin for each workload and operation, including tail latency on representative large inputs. A faster byte edit cannot compensate for a regression on restore. Use both driver modes, real archives and a workload with many unrelated objects.

## Evidence on the branch

The ELF planner can recover the new live set for a static executable whose direct object files have ordinary named text, data, read-only data and BSS sections, simple FDEs, and unambiguous global definitions. GNU-retained sections are roots. The same analysis applies when a positional archive had no members in the image and every pending strong request has a direct provider before it arrives at an archive. It starts at the entry and required roots, including applicable initialization and termination hooks. It reads relocation edges from reachable sections. A section's old address tells the writer where to patch. It does not make the section a root. Changed reachability can bring an otherwise unchanged object into the patch. The existing writer updates the image and the placement state used on the next edit.

The Kani harness for the production traversal checks all roots and edges on three sections, uses a three-slot stack and asserts that each reachable section is visited exactly once. Independent enumeration of simple paths supplies the expected result. The SMT induction checks closure and minimality on finite graphs of arbitrary size, assuming that the worklist contains exactly the marked, unvisited sections and that the ELF adapter enumerates each resolved outgoing edge. This argument does not yet prove the adapter or the cache representation.

An unchanged function with no references into or out of its object forms a disconnected component. The cold parser can certify that an input has one ordinary, unversioned global function, its local code and unwind metadata. The patch also checks the cold symbol tables, previous patch state, current edited files and command roots for mentions of the name. This lets it skip opening an unrelated object. Older cache entries take the full scan. The second SMT file proves that swapping the internal reachable sets between two revisions of a disconnected, unedited component preserves closure. Minimality then forces the two internal sets to agree.

A native exhaustive comparison exercises the production ELF incremental selector with its regular vector-backed worklist. It covers all 65,536 directed demand graphs on four owners in each of four archive and direct-object orders. The independent repeated archive scan checks membership and resolution of outstanding strong requests. A second native comparison covers 588,800 four-owner cases with competing definitions, two names and four orders. It checks both extraction and winning owners against a repeated scan followed by independent ranking of the loaded definitions.

Run the following from the repository root with Kani 0.68, Z3, GNU binutils, a C compiler, and the static zlib and Brotli common libraries installed.

```sh
cargo kani --tests -p bald-input-facts --harness standalone_function_rejects_another_contribution
cargo kani --lib -p bald-elf-replace-reach --harness reachable_sections_are_exactly_the_least_closed_set
cargo kani --lib -p bald-elf-replace-reach --harness positional_members_match_fresh_command_line_scan
cargo kani --lib -p bald-elf-replace-reach --harness winning_definition_agrees_with_ranking_the_loaded_owners
cargo kani --tests -p bald-elf-replace-moves --harness archive_patch_matches_fresh_scans_after_two_edits
cargo kani --tests -p bald-elf-replace-moves --harness weak_pointer_bytes_follow_archive_selection_across_edits
z3 verification/static-section-gc.smt2
z3 verification/static-gc-detached.smt2
z3 verification/static-archive-selection.smt2
cargo test --locked -p bald-elf-replace-reach --test ordered_extraction --test competing_extraction
cargo build --locked --no-default-features -p bald-elf
scripts/verify-static-gc-cycle.py target/debug/bald-elf
scripts/verify-static-gc-libraries.py target/debug/bald-elf
```

The Z3 files should print four, two and five `unsat` results respectively. The cycle verifier checks two removal and restoration histories, a cascading archive addition and a redirection to a previously unreferenced standalone function in both driver modes. Fresh GNU BFD determines section membership. A second BFD link at the candidate's contribution addresses checks loaded bytes, symbols and the unwind search table. The library verifier executes zlib Adler-32 and a Brotli dictionary transform, compares their exported library symbols with BFD and requires actual patches after each edit. These library edits preserve archive membership.

Four GNU archive-order histories compare retained member markers, function bytes and binding against fresh BFD. All eight edits require structural patches. When an archive occurs between the caller and a later strong direct definition, GNU extracts its weak member and keeps that member's retained data even though the direct definition supplies the call target. A second test selects two strong archive definitions independently and requires a duplicate-definition diagnostic. On this path each nonempty section needs an uncontested name to establish previous ownership. A losing weak definition must be in a discarded section. Kani checks the production binding update for any four loaded or skipped strong and weak owners against ranking the loaded definitions. The native scan comparison also checks when the owners load.

A direct-input edit can retire and restore members of multiple unchanged regular archives with unique ordinary strong or weak providers. The GNU driver checks when each member could have been selected. A member can satisfy a later backward reference if another input had already selected it. The LLD driver may select a provider from an earlier archive. A regression exercises an archive before and after an edited direct input; a separate case changes demand across two trailing archives. When a backward reference is the sole reason for extraction, GNU BFD can reject a program that Bald's GNU driver accepts through its explicit backward fallback. The test checks each linker's behavior independently and requires Bald to hand that case to its established full-link path. This includes a two-member cycle, starting with either an empty archive selection or a cold image containing both members. Extraction uses strong undefined names from the entire selected object, including sections GC later removes. A test keeps a request in dead code and verifies that the member's GNU-retained data survives while its function and FDE disappear. Removing that request then retires the member. The same test grows a function and checks the caller's relocation against BFD at the new address. Two other histories keep a weak pointer in an unchanged object and edit a strong request in a second object. They check the pointer switches between zero and the address of the selected weak definition, starting from either cold state.

The patch verifies the archive index against the member symbol tables and stores the complete new member list in the checksummed replacement state. An authoritative empty list survives a restart and differs from an older state without a list. A structural change must revalidate this population. Publishing the patched cache requires a saved member list. In this fragment Kani checks the production selection traversal and add/retire decisions across two symbolic edits against independent repeated archive scans. The bound is one direct object and two members with distinct strong definitions. A separate harness varies their command-line positions and compares the selected members and unresolved demands with an independent positional scan. This harness calls the production ELF incremental selector. A second harness connects the production traversal and weak-binding change decision to the production x86-64 relocation writer. It checks an unchanged 64-bit pointer and both adjacent bytes across two edits for arbitrary fixed provider address and addend. Its input is the object dependency graph and it constructs the writer target from the binding. The SMT obligations connect extraction on any finite such archive to the least closed set and describe the membership ledger after each edit. The proofs leave ELF parsing, target lookup and filesystem publication as separate obligations.

A rebuilt archive can change the contents of a selected member, introduce or remove demand for a second member, and physically delete or reinsert that member. A nine-revision differential history checks both driver modes while leaving the direct input unchanged. Editing only the contents of an inactive member yields a null relink. Deleting a member whose symbol is still required must diagnose the missing definition. The relinker recovers a deleted owner's placement from the published state or cold placement record. Competition in LLD mode, a live section containing a losing weak alias, movement of a live definition between owners, and ELF adapter and writer composition across arbitrary histories remain open.

To reproduce the structural-edit timing, pass the release build from main to the same cycle verifier. It runs the two binaries in alternating order, excludes compilation and edits from the timings and verifies the patch modes on four warm-up pairs. The default workload adds 120 independent object files. Both binaries use a single linker thread. The printed interval is a paired bootstrap interval for the median difference in wall-clock time.

```sh
scripts/verify-static-gc-cycle.py /path/to/candidate/bald-elf --benchmark-against /path/to/main/bald-elf --pairs 100
```

The library verifier accepts the same baseline and sample count. Both timing commands report the paired median difference and the difference between 95th percentiles, with each pair resampled together for both intervals.

```sh
scripts/verify-static-gc-libraries.py /path/to/candidate/bald-elf --benchmark-against /path/to/main/bald-elf --pairs 160
```

At `caf677a430`, the single-thread GNU cycle workload with 120 unrelated objects took 0.346 ms less on removal and 0.403 ms less on a byte edit than the release baseline from `31d801931f` (160 pairs). The paired restore difference was +0.001 ms, with a 95% interval from −0.165 to +0.075 ms. The first byte-only library edit was 0.146 ms faster for zlib and 0.123 ms faster for Brotli. Tail intervals were wider; for cycle restoration the 95th-percentile difference ranged from −1.134 to +4.857 ms. These measurements leave tail performance and structural library edits open.
