# Verified incremental static ELF linking

Budget twelve engineer-weeks for one engineer familiar with Bald. The target is a correctness result about the observable output of a production x86-64 incremental link after a sequence of edits. The largest uncertainty is retiring a member or section between two patches. Its storage, names, references and unwind records have different owners in the cache.

| Weeks | Deliverable |
| --- | --- |
| 1–3 | Specify the ordinary static ELF fragment and build an independent fresh-link oracle. Compare archive selection, weak and strong winners, live contributions, relocation bytes and unwind coverage. Establish timings against main. |
| 4–6 | Verify ordered extraction and binding across object and archive edits. Include cascading pulls, a weak undefined reference, a new strong winner, duplicate-definition errors and retirement of previously selected members. |
| 7–9 | Prove collection from the new roots, including deleting the last external edge into a cycle. Connect the production planner, cached ownership and x86-64 PC32, PLT32 and 64-bit writes to the same section and symbol identities. |
| 10–12 | Compose the arguments across consecutive edits. Run differential and real-library histories, reproduce counterexamples, and compare cold, null, byte-only and structural relinks with main. |

Completion requires successful patches for the specified supported edit histories, agreement with a fresh link after each edit, rejection of conflicting definitions, and performance measurements on representative workloads. Comparing relocation bytes uses the same legal section addresses for both linkers. Image padding, reserved capacity and independent address choices can differ. A fallback on a required successful history leaves that history open.

## Evidence on the branch

The planner can recover the new live set for a static executable whose direct object files have ordinary named text, data, read-only data and BSS sections, simple FDEs, and unambiguous global definitions. GNU-retained sections are roots. The same analysis applies when a positional archive had no members in the image and every pending strong request has a direct provider before it arrives at an archive. It starts at the entry and required roots, including applicable initialization and termination hooks. It reads relocation edges from reachable sections. A section's old address tells the writer where to patch. It does not make the section a root. Changed reachability can bring an otherwise unchanged object into the patch. The existing writer updates the image and the placement state used on the next edit.

The Kani harness for the production traversal checks all roots and edges on three sections, uses a three-slot stack and asserts that each reachable section is visited exactly once. Independent enumeration of simple paths supplies the expected result. The SMT induction checks closure and minimality on finite graphs of arbitrary size, assuming that the worklist contains exactly the marked, unvisited sections and that the ELF adapter enumerates each resolved outgoing edge. This argument does not yet prove the adapter or the cache representation.

An unchanged function with no references into or out of its object forms a disconnected component. The cold parser can certify that an input has one ordinary, unversioned global function, its local code and unwind metadata. The patch also checks the cold symbol tables, previous patch state, current edited files and command roots for mentions of the name. This lets it skip opening an unrelated object. Older cache entries take the full scan. The second SMT file proves that swapping the internal reachable sets between two revisions of a disconnected, unedited component preserves closure. Minimality then forces the two internal sets to agree.

The archive scheduler has a native exhaustive comparison against repeated left-to-right scans for three members with distinct definitions. It checks load order and final definitions for 32,768 combinations of eager definitions, requests and member dependency graphs. Weak and strong competition and the persistence of a changed member population are still open.

Run the following from the repository root with Kani 0.68, Z3, GNU binutils, a C compiler, and the static zlib and Brotli common libraries installed.

```sh
cargo kani --tests -p bald-input-facts --harness standalone_function_rejects_another_contribution
cargo kani --lib -p bald-elf-replace-moves --harness reachable_sections_are_exactly_the_least_closed_set
z3 verification/static-section-gc.smt2
z3 verification/static-gc-detached.smt2
cargo test --locked -p bald-archive-extract --test ordered_extraction
cargo build --locked --no-default-features -p bald-elf
scripts/verify-static-gc-cycle.py target/debug/bald-elf
scripts/verify-static-gc-libraries.py target/debug/bald-elf
```

The Z3 files should print four and two `unsat` results respectively. The cycle verifier checks two removal and restoration histories, a cascading archive addition and a redirection to a previously unreferenced standalone function in both driver modes. Fresh GNU BFD determines section membership. A second BFD link at the candidate's contribution addresses checks loaded bytes, symbols and the unwind search table. The library verifier executes zlib Adler-32 and a Brotli dictionary transform, compares their exported library symbols with BFD and requires actual patches after each edit. These library edits preserve archive membership.

Four GNU archive-order controls also compare retained member markers, function bytes and binding against fresh BFD. When an archive occurs between an edited demand and a later direct winner, GNU can extract its member even though the later definition wins. In this case the relinker currently declines to patch. When the direct strong definition precedes the archive, the fixture still requires a successful patch.

The remaining archive-removal counterexample starts with a direct call to an archive member A, which calls B, which refers back to A. Removing the last direct call currently forces a full link. The acceptance case must patch away both members and their FDEs, then correctly restore them when the call returns.

To reproduce the structural-edit timing, pass the release build from main to the same cycle verifier. It runs the two binaries in alternating order, excludes compilation and edits from the timings and verifies the patch modes on four warm-up pairs. The default workload adds 120 independent object files. Both binaries use a single linker thread. The printed interval is a paired bootstrap interval for the median difference in wall-clock time.

```sh
scripts/verify-static-gc-cycle.py /path/to/candidate/bald-elf --benchmark-against /path/to/main/bald-elf --pairs 100
```
