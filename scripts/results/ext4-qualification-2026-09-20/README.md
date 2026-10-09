# Full captured-corpus qualification on ext4

Frozen Bald at commit `98488030` versus the pinned September 19 Mold/Wild builds. Exact binary and profile identities are in `manifest.json`.

## Audit correction (September 20)

The Nmap and Valkey Mold export exclusions below were false positives from parsing readelf's whitespace-separated presentation of GNU-unique bindings and IFUNC types. A numeric ELF re-audit of the frozen comparators finds no missing Mold application exports in these rows. Wild's Nmap exclusion also disappears; its Valkey export omissions and full-LTO failure remain. The historical tables below preserve the original classification, not the corrected comparable-case counts. See the [re-audit and coverage diagnosis](../article-gap-diagnosis-2026-09-20/README.md). These results apply to this fixed, fresh-output corpus; the article cases reveal additional losses.

## Correctness

144/144 candidate links validated; 135/135 non-LTO outputs matched the previously qualified baseline byte for byte. 14 GNU application-export audits and 4 startup checks were performed. Full-LTO bytes are not compared because compiler temporary names are nondeterministic.

## Timing results

| Rival | Stratum | Wins | Losses | Inconclusive | Unavailable |
|---|---|---:|---:|---:|---:|
| mold | non-lto | 133 | 0 | 0 | 2 |
| mold | full-lto | 6 | 0 | 2 | 1 |
| wild | non-lto | 133 | 0 | 0 | 2 |
| wild | full-lto | 8 | 0 | 0 | 1 |

## Average speedups

Equal-workload geometric means over comparable primary-run cases; rival/Bald greater than one favors Bald. LTO strata stay separate. Aggregate intervals reflect paired round noise for this fixed corpus. Selective confirmations determine individual verdicts but are not mixed into these averages.

| Rival | Stratum | Comparable cases | Speedup | 95% interval |
|---|---|---:|---:|---:|
| mold | non-lto | 133 | 1.895x | 1.885–1.904x |
| mold | full-lto | 8 | 1.064x | 1.058–1.076x |
| wild | non-lto | 133 | 2.546x | 2.533–2.559x |
| wild | full-lto | 8 | 1.082x | 1.077–1.086x |

## Cases without a demonstrated win

| Rival | Project / binary | Stratum | Verdict | Bald / rival ms | Rival/Bald [95% interval] |
|---|---|---|---|---:|---:|
| mold | iotop / iotop | full-lto | inconclusive | 1238.70 / 1239.29 | 1.0034 [0.9979, 1.0086] |
| mold | redis / redis-server | full-lto | inconclusive | 2937.41 / 2945.45 | 1.0105 [0.9926, 1.0262] |

## Protocol and limits

Outputs use verified ext4 at `/tmp/bald-ext4-qualification`, with more than 16 GiB available before the run. Rebuildable debug artifacts were cleared before qualification to avoid measuring with zero non-reserved free space. Inputs are warmed by an untimed base link. Outputs are fresh, Bald full-link caching is disabled, native automatic worker policies apply, and process descendants drain before the next arm. This does not simulate uncached disk reads or require durable fsync of output pages.

Each rival is measured sequentially with 12 balanced AB/BA pairs per case and randomized workload order. All comparable primary rows lacking a clear Bald win receive independent 30-pair confirmation, selected by project (including sibling binaries/strata). Final verdicts use confirmation when available, otherwise primary. A win/loss requires the whole paired-bootstrap 95% interval above/below one. Overlap is inconclusive.

The unchanged competitor binaries retain their audited export-contract exclusions: nmap non-LTO and Valkey non-LTO/full-LTO are unavailable rather than timing wins. Link failures remain in the raw records. GNU synthesized `_end`, `_edata`, and `__bss_start` do not count as application exports.

Full-LTO timings include compiler backend work. A near-tie there does not establish equal linker-core performance. Previous tmpfs results remain separate; neither filesystem establishes universal rankings.

See [phase analysis](analysis.md) for the remaining compiler-dominated comparisons.

Run `run.py` for correctness replay and timing/confirmation, then `summarize.py` to regenerate this report. The durable captured corpus and frozen binaries are prerequisites. Raw reports, logs and commands are archived here.
