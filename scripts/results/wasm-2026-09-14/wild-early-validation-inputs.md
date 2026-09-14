# Early code validation and parallel input opening experiments

Two ordinary-build candidates were compared with the frozen ordinary build of source `344f17b9`. Both preserve benchmark output hashes and runtime contracts and pass the 3% instruction guard on all 50 established ordinary rows. Neither candidate is selected: timing gains are mixed or absent on the intended targets. Their source patches have been removed from the worktree and retained with all measurements. These are ordinary before/after experiments, not new Wild wins.

The early-validation candidate validates the immutable CODE prefix while emitting DATA/custom/name sections, then resumes the same parser and validator on the completed tail. It retains structural-before-body error precedence and delayed private-file publication. This differs from the previously rejected queue-based validation pipeline over an already emitted module. All 95 unit tests, 185 integration tests (9 skipped), both 46-case GC suites, 2,694 malformed-input cases and the prepared-publication check pass. New differential tests cover prefix boundaries, tail truncations, malformed metadata and data, data counts, memory64, GC/reference types and parallel first-error ordering. Maximum instruction ratio: 1.0037091375.

| Early validation case / workers | Before ms | After ms | Instruction ratio |
| --- | --- | --- | --- |
| Archive-tail / 8 | 33.734 | 33.381 | 0.98935017 |
| Archive-tail / automatic | 32.850 | 33.318 | 0.98943597 |
| Ripgrep / 8 | 28.682 | 28.854 | 0.99798872 |
| Pulldown-cmark / 8 | 11.922 | 11.763 | 0.99898583 |
| Archive-dense / 8 | 10.045 | 10.434 | 0.99784041 |

The input-opening candidate uses the existing pool to open later inputs while expanding an archive. It consumes results in command-line order and retains serial opening for verbose/reproduction modes. All 93 units, both GC suites, malformed cases and publication checks pass. The expanded integration test initially required a filename in the existing `invalid stub library line` diagnostic; both unchanged baseline and candidate failed that same mistaken assertion. The 185-test run had this sole failure and nine skips. After correcting only the assertion, the affected test passes; exact cross-worker error equality and output preservation remain checked. All original failures and the corrected test patch/log are retained. Maximum instruction ratio: 1.0037735849.

| Input opening case / workers | Before ms | After ms | Instruction ratio |
| --- | --- | --- | --- |
| Ripgrep / 8 | 28.829 | 29.547 | 1.00001749 |
| Pulldown-cmark / 8 | 12.281 | 12.312 | 1.00061869 |

Separate diagnostics on the stronger prior optimized binary `764403fa…` retain 32 phase traces and four flat cycle reports, eight replays per profile and zero reported lost samples. Median input/resolution phases are 4.013/2.095 ms for pulldown-cmark and 2.305/2.305 ms for archive-dense, both at eight workers. Wild traces are retained too, but phase definitions differ between linkers. These diagnostic timings do not override acceptance results. They motivate the subsequent metadata-group scheduling experiment.

Benchmark timing was isolated from compilation, correctness tests, profiling and archive creation. Readback verifies six completed records / 100 rows, sample counts, positive measurements, counter running percentages, output identities and no instruction guard failures. Raw perf data and binaries remain local.

- Archive: `wild-early-validation-inputs-records.tar.gz`
- Bytes: 733,207
- SHA-256: `5494aac5f22e7932a4633e914025c43da10d5752128d48cd23b1058653a57304`
- Audit: `wild-early-validation-inputs-audit.json`
