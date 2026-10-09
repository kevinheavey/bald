# Mold README suite on the second host, after the hybrid fixes (2026-10-03): 53 wins, 5 losses

A rerun of the [morning's second-host run](../mold-qualification-2026-10-03-i9/README.md)
(37 wins, 31 losses) on the same Intel Core i9-14900K (Linux 6.17.0), same
runner, corpus and `ld.lld` export reference, after three fixes for this host:
giant links run on every core of a hybrid CPU (`ea3fb8f5`), sub-giant output
reservations on non-GC links are held until liveness (`b4001afc`), and giant
links size their pools by the real core count (`fb510ae7`). Bald is the PGO
build of `84cb998b` (sha256 `049fb65e...`, profile `2e2ddfbf...`). Mold is the
same `b7d67b02` source, but rebuilt here with Rust 1.99.0 (sha256
`24f550de...`; the morning's binary `5b21b384...` was built with 1.98.0).

Of 71 cases with a result Bald won 53, lost 5 and 13 were inconclusive;
geometric-mean Mold/Bald is 1.167. Over the same 71 cases the morning run had
1.054 (1.043 over all of its 72).

Part of that gain is on Mold's side. Over the 71 shared cases Bald's medians are
5.7% lower than in the morning, and 10.6% lower on large links (every debug
workload, plus ClickHouse, TensorFlow and libmergedlo release). Mold's are 4.3%
higher (3.8% on large links). This may be the new Mold binary, or it may be
run-to-run variation; this run cannot separate the two. The clearest Bald gain
is libmergedlo release fresh no-fork, where Bald went from 330 to 205 ms
(Mold 242 and 240 ms).

## Remaining losses

| Case | Mold/Bald, 95% CI | Morning |
|---|---:|---:|
| ClickHouse debug, reused, fork | 0.792 [0.602, 0.842] | 0.727 |
| ClickHouse debug, reused, no fork | 0.846 [0.727, 0.862] | 0.715 |
| TensorFlow debug, fresh, fork | 0.880 [0.687, 0.933] | 0.870 |
| ClickHouse debug, fresh, fork | 0.916 [0.906, 0.942] | 0.841 |
| libmergedlo debug, fresh, no fork | 0.947 [0.935, 0.978] | 0.796 |

Clang, Godot and Chrome debug moved from losses to parity or wins. Clang debug
is now inconclusive at 0.93-1.00.

## Conditions and gaps

The main run started at load 1.66 at 14:51 and ended at 15:23. During it,
another session on this host started `cargo` builds. The runner detected the
interference and discarded the ClickHouse debug (after two cases) and
TensorFlow debug workloads. Both workloads were rerun on their own with the
same binaries from 15:28 at load 1.75, and their cells replace the main run's
(marked "rerun" in the table). A second `cargo` build stopped that rerun before
TensorFlow debug reused with fork, so that case, the morning's 0.51 outlier,
has no result. As in the morning, Mold refuses `chrome-debug-arm64`, and both
Blender workloads fail the runtime smoke test for both linkers because this
host lacks `libjack.so.0`.

[All cases](cells.md), with the morning ratio beside each. The
[report](qualification.json) is the main run's report, with the rerun's cells
merged in and its host controls, timing and binaries kept under `redo`. Its
resolved-input listing is reduced to per-arm file counts.
