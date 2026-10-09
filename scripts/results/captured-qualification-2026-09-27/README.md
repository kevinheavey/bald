# Captured-corpus qualification of 4e1f2169 (2026-09-27)

The shipped PGO build of `4e1f2169` (sha256 `a36ccd01...`) on all 144
captured application links, ext4 outputs, default fork mode, against the
frozen Mold and Wild builds of 09-19; same protocol as the
[09-20 ext4 qualification](../ext4-qualification-2026-09-20/README.md):
correctness replay, 12-pair primary, 30-pair confirmation of every
comparable row whose interval does not establish a Bald win.

## Correctness

144/144 candidate links validated, including all nine full-LTO links. All
135 non-LTO outputs are byte-identical to the same morning's build
(`3f726fe9`, sha256 `73415f6a...`), so the day's changes (COMDAT masks,
MADV_RANDOM removal, gigabyte prefault width, parallel ICF folds, the
Chrome arm64 PGO profile) changed no non-LTO output.

## Timing

| Rival | Wins | Losses | Inconclusive | Unavailable | Non-LTO geomean rival/Bald | Full-LTO |
|---|---:|---:|---:|---:|---:|---:|
| Mold | 143 | 0 | 1 | 0 | 2.078 (09-20: 1.895) | 1.060 |
| Wild | 143 | 0 | 0 | 1 | 2.818 (09-20: 2.546) | 1.076 |

- Mold: Redis full-LTO was inconclusive in the primary run (1.017
  [0.968, 1.023]) and a win after 30 pairs. iotop full-LTO remains
  inconclusive, 0.999 [0.997, 1.009]; as on 09-20, its wall time is almost
  entirely the compiler's LTO backend.
- Wild: its own Valkey full-LTO link fails, as recorded on 09-20.

Geomeans are equal-workload over comparable primary rows; intervals are
paired round noise for this fixed corpus.

## Input provenance

Unattended security updates on 09-25/26 replaced libexpat, libpcap,
libxml2, glib, libcurl and ld.so.cache after the corpus's 09-19 capture, so
the recorded invocations no longer matched their inputs and the harness
refused them. The Mold primary run therefore re-probed every link through
its compiler driver, and the Wild and confirmation runs reused that report
(`--invocations-from`). The correctness replay does not depend on recorded
identities.

Run `run.py` to reproduce; the raw reports, logs and commands are archived
here.
