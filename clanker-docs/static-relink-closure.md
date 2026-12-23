# Verification of moved functions in static incremental ELF links

A four-byte function has no room for an x86-64 near jump. When its entry moves, a call and a stored function pointer in an untouched object can both become stale. The acceptance case grows such a function, introduces a strong definition in another object while its weak definition still exists, then edits the strong body and the losing weak body independently. Each edit must actually patch the previous executable. A second history makes a caller start using the name *after* the full link captured its symbol table and finishes with simultaneous edits to both providers.

## What the patch admits

The additional weak-to-strong transition applies to ordinary default-visible functions in a fixed-address x86-64 executable. The manifest and full-link cache must cover the same direct inputs under unambiguous keys. Section GC, ICF, a version script, input churn and loader binding exclude the transition. The original provider and its competing definitions must be adopted in full. A unique strong function must survive section selection. References to the promoted name use PC32, PLT32 or absolute 64-bit relocations. A duplicate strong definition, a name required directly by the linker or an unsupported reference forces a full link. The existing retry and cost limits still apply.

A planner encountering the new strong function returns a movement request. The driver can obtain an extended closure only after dependent discovery and adoption succeed. That closure carries the names authorized to move and the subset whose weak ownership may transfer. While the new strong name takes its own address, the old weak body can still have local labels and unwind records. The patch checks the final storage ranges across object owners once before enabling quiet byte edits. Previously shared or folded storage keeps its conservative guard. Disjoint owner ranges permit later edits of either body without a new layout.

## Proof obligations

**For every accepted step in the model**, a relocation in a retained object has the same value as a fresh link of the new inputs at the selected addresses. The model starts with a correct full link. It admits any finite number of symbol rows, input objects and successful edits.

| Obligation | Evidence |
| --- | --- |
| Candidate selection cannot lose a matching global | The cold producer and the movement filter share the same name-key implementation. [Lean](../verification/aeneas/NameLookup.lean) proves for any string table and offset that the name read there has the same key as its bytes in hand. The SMT induction allows arbitrary deterministic hashes, including total collisions. |
| A real relocation can find its symbol after filtering | [Lean](../verification/aeneas/IndexRows.lean) proves for a symbol table of any size that the production index records each named non-local row once, and that reading the indexed row again gives the hashed name. [Another proof](../verification/aeneas/LinkClosureRefines.lean) shows that the production sorted-bucket query returns every colliding entry, for any number of them. A Kani harness joins an ELF64 relocation record to that lookup. |
| Weak promotion agrees with fresh binding | Kani advances the replacement winner and the full linker's definition selector from an arbitrary valid prefix. It checks the new owner and agreement on duplicate-strong rejection. |
| A changed public entry requests discovery | Kani checks publication for arbitrary old and new addresses, available room, sharing, and aliases. A previously pinned ordinary function that changes public address reports the old entry. Promotion explicitly requests discovery before releasing the old weak pin. |
| Quiet edits preserve independent ownership | [Lean](../verification/aeneas/SpanOverlap.lean) proves the invariant of the sorted range sweep. Until it encounters a collision, all ranges still active at the next address have the same owner. Keeping the farthest occupied byte gives the exact ownership conflict for every future range. |
| Every ordinary relocation field is correct after the edit | Three Kani harnesses invoke the production field writer for PC32, PLT32 and 64. They compare an arbitrary byte, including bytes outside the field, with an independent ELF encoding. Target, place and addend have full width. Unrepresentable PC-relative results must decline. |
| The per-site result composes | Z3 discharges the empty-list and extension obligations for symbol rows and objects, then the preservation obligation for an arbitrary site of an accepted edit. A previously placed object bypasses its stale summary. An untouched object outside the closure keeps its input bytes and placement. |

A joined Kani harness starts from a previously correct direct call and pointer in an unchanged object. It publishes the moved entry, visits the ELF symbol records, looks up the hash bucket, compares the indexed spelling, and uses the actual relocation writer for both fields. It reconstructs the x86 destination from the emitted displacement and checks the stored pointer separately. An unrelated spelling in the same bucket must preserve both old fields.

The induction uses the valid-cache contract, a complete recorded object population, a well-formed ELF global-symbol suffix, exact symbol spellings, and nonoverlapping in-bounds relocation fields. It uses the stated semantics of sorting, hash tables, allocation and successful I/O. The remaining Kani index harness has concrete table bounds. The SMT proof checks their abstract selection rule at arbitrary cardinality. Kani and Lean model platform NUL scanning. Cache identity and the stored quiet-edit signature rely on the linker's usual fingerprint assumptions. The exhaustive quantifiers apply to this composition, while the native tests exercise the linker, cache files, and executable on Linux.

## Checking actual output

The independent checker infers only the placement of each live input contribution from uniquely named symbols. GNU BFD then resolves the original objects in order and relocates them from scratch at those placements. The checker compares every byte of initialized input sections, BSS zeroes, symbols and entry point. It checks page geometry and permissions. For ordinary compiler-generated PC-relative unwind records it also checks the GNU search table, FDE ranges, CIE references and instruction bytes. This equivalence allows the incremental linker's reserved space, unused holes, and file bookkeeping to differ.

The fixture runs with one and twelve callers, both provider orders, and independently compiled C callers. Both the reference and the candidate executables run after each accepted edit. The correctness fixture disables timing-based backoff to keep the exercised route deterministic under instrumentation. Benchmarks use the normal backoff policy. Five deliberate corruptions exercise the checker. Other controls require duplicate-strong diagnostics and full-link fallback for a GOT reference.

Run from the repository root on Linux x86-64 with GNU as, ld.bfd, a C compiler, Kani and Z3 available. The work directory must support Bald's in-place output transaction.

```sh
python3 scripts/verify-static-relink-closure.py --proofs --work-dir /tmp
```

To validate another fixed-address executable built from direct objects, supply the current objects in link order. Each ordinary input section with allocated bytes needs a uniquely identifiable symbol for its placement. The checker rejects ambiguous placements, unsupported unwind encodings, and extra allocated contributions synthesized by the reference linker.

```sh
python3 scripts/verify_static_relink_image.py app entry.o providers.o callers.o
```

The driver, cache file format, allocator, synthesized linker sections and instruction execution have additional semantics outside the induction. The same-placement comparison and native execution provide separate evidence for the exercised binaries.

## Measuring link time

Following promotion, a single-candidate recheck can reuse the validated command, output and manifest. It still reads the changed input under the replacement policy and checks its observed file identity. For a small previously placed object, the linker can compute the quiet signature on the calling thread. The write planner checks the same signature against the placement record before it accepts the edit. Larger states and layout changes retain parallel planning.

Build both revisions with the same release profile and features. The benchmark uses 12 compiled C callers. It warms up both binaries, alternates which runs first, and times fresh processes for the cold link, null link, in-place patch, growth, promotion, and subsequent edits to each provider. The warmups check the selected strategy with `--stats`. Timed processes run with diagnostics off. After each timed replacement the benchmark checks that the placement state advanced within the same cache generation. Assembly, compilation and execution checks are outside the timer. For a pinned run, select a CPU available to the current process.

```sh
taskset -c "$cpu" python3 scripts/verify-static-relink-closure.py \
  --binary /path/to/candidate/bald-elf --benchmark-against /path/to/main/bald-elf \
  --pairs 81 --work-dir /tmp
```

Use `--benchmark-default-threads` and allow multiple CPUs to measure the production worker policy.

### Measured results

On Linux x86-64, 201 alternating pairs per configuration compared this change with main at `31d801931f`. Both binaries used the locked release build of `bald-elf` without default features or release debug information. The 15-object workload used 12 compiled C callers. The table reports median process wall times in milliseconds.

| Link | Main, one worker | Change, one worker | Main, default workers on four CPUs | Change, default workers on four CPUs |
| --- | ---: | ---: | ---: | ---: |
| Cold | 5.293 | 4.446 | 7.978 | 7.033 |
| Null | 3.164 | 2.897 | 3.974 | 3.452 |
| In-place edit | 3.240 | 2.962 | 4.057 | 3.701 |
| Function growth | 5.047 | 4.435 | 6.694 | 5.991 |
| Weak-to-strong promotion | 5.696 | 4.494 | 9.587 | 7.329 |
| Edit strong body | 3.181 | 3.073 | 4.045 | 3.838 |
| Edit losing weak body | 3.176 | 3.065 | 4.143 | 3.799 |

The median paired deltas for promotion were −1.177 ms with one worker and −2.121 ms with the default workers. These timings characterize this edit history and machine.
