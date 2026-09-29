"""Publish the bounded historical-build attribution, keeping confounders explicit."""
import json
from pathlib import Path
root=Path(__file__).resolve().parent
main=json.loads((root/'replay.json').read_text())
fs=json.loads((root/'filesystems.json').read_text())
mold=json.loads((root/'remaining-mold.json').read_text())
text=['# Why the recent losses appeared','',
'Your recollection is supported by the records. Commit `6619a320` (2026-08-15) published **126/126 captured-application point-estimate wins against Wild**, including all eight workloads most recently optimized. Those five-round records did not publish per-row confidence intervals. The later **14/14 canonical scorecard wins against both Wild and Mold** used a much smaller fixed matrix at four threads. Neither is equivalent to the recent 144-link, native-default, tmpfs qualification. There is no recovered historical all-144-versus-Mold win claim.','',
'## Main result','',
'The evidence does not support one blanket explanation such as “Bald regressed everywhere” or “Wild became much faster.” The largest demonstrated effect is **output-filesystem sensitivity**. There is also a **specific newly added serial pass in Bald**, and **a stronger replacement Mold build whose source and build settings both changed**.','',
'### Same binaries, different filesystem: the ranking flips','',
'Three measured rounds per cell, plus warm-up, interleaved across filesystems and arms. These are bounded diagnostics, not a replacement qualification. The September Bald below is the frozen pre-fix binary; Wild is the current frozen competitor. All inputs, flags, binaries, automatic thread settings, and cache disabling stay the same. Only the fresh output location changes.','',
'| Application | Filesystem | Pre-fix Bald ms | Current Wild ms | Lower median |','|---|---|---:|---:|---|']
for row in fs['results']:
 t=row['median_ms']
 for storage in ('disk','tmpfs'):
  a=t[storage+':bald-before-fixes'];b=t[storage+':wild-now']
  text.append(f'| {row["project"]} | {fs["filesystems"][storage]} | {a:.1f} | {b:.1f} | {"Bald" if a<b else "Wild"} |')
text += ['',
'The preserved August Bald and August Wild also flip their ranking on these two applications; see `filesystems.json`. The saved August-25 full-corpus invocation records explicitly place outputs under `/tmp` (ext4 on this host), while recent qualification uses `/dev/shm` (tmpfs). The older harness default was also `/tmp`. The August-14 report lacks saved final argv/environment records, so its exact conditions and the full numerical change cannot be reconstructed from that JSON alone.','',
'`b460d945` (2026-08-12) introduced late `fallocate` for large outputs to avoid ext4 allocation contention. On tmpfs it instead eagerly allocates/zeroes memory serially. `c4ba6220` (2026-09-02) disabled early speculative reservation on tmpfs but left the separate late `fallocate` path active. Our recent fix covered that remaining path. This is a longstanding filesystem-specific weakness exposed by the new conditions, not evidence that a recent upstream Wild change caused it. Sparse background preparation and preserving prepared mappings then removed additional output overhead.','',
'### A concrete new Bald cost: branch-chain optimization','',
'`7089be8c` (2026-09-18) enabled branch-to-branch optimization by default. Its implementation scanned executable relocations serially after layout. In a same-binary ablation on cargo-udeps, disabling that pass changes the median from **173.5 to 143.2 ms**; current Wild takes **142.4 ms**, and optimized Bald **134.6 ms**. The paired disabled/enabled ratio is **0.863**, bootstrap 95% interval **[0.703, 0.903]** over five diagnostic rounds. This measures a newly added optimization’s link-time cost, not a correctness-preserving flag recommendation: disabling it changes emitted code. The shipped fix parallelizes collection and keeps the optimization enabled.','',
'Merge-fragment GC, another pass optimized recently, entered in `13ece724` (2026-08-20), after the older all-win report. That establishes added work, but this investigation did not bisect its individual wall-time effect. Archive task sizing, merge-root collection/marking, and output mapping improvements address real costs; their success alone does not prove each cost was a recent regression.','',
'### Bald and Wild did not suffer a blanket ranking reversal from version changes','',
'Five measured rounds per arm on the eight recent losses, identical current inputs and fresh tmpfs output. August Bald is source-matched round 372, commit `104c3874`, verified against its historical SHA-256. September Bald is `f01900a0`, before our fixes. Older Wild is the preserved August-12 PGO binary, commit `5a9a8a1f`; the September-16 PGO build was measured too and remains in raw data. Times are separate medians, not a new significance classification.','',
'| Application | Bald Aug 25 ms | Bald pre-fix Sep 19 ms | Bald now ms | Wild Aug 12 ms | Wild now ms |','|---|---:|---:|---:|---:|---:|']
for row in main['results']:
 t=row['median_ms'];text.append('| '+row['project']+' | '+' | '.join(f'{t[k]:.1f}' for k in ['bald-aug25','bald-before-fixes','bald-now','wild-aug12','wild-now'])+' |')
text += ['',
'Pre-fix September Bald has a lower median than August Bald on all eight under the same tmpfs conditions (roughly 14–40% lower). Current Wild ranges from about 5% faster to 8% slower than the preserved August Wild on these targets. Small deltas in this short diagnostic are not declared regressions or wins. There is no Wild speedup remotely comparable to the filesystem-induced ranking changes above. This does not rule out individual upstream improvements or a regression before the preserved August-25 Bald snapshot.','',
'### Mold: the replacement build is stronger, but this is not a source-only comparison','',
'The preserved old C++ executable is Mold 2.41.0 at `3eca4396`, built with `-O3 -DNDEBUG`, no PGO flags, and `MOLD_USE_MIMALLOC=OFF`. The replacement is the Rust implementation at `0e9fa3df`, with source/corpus-matched PGO. The historical matched-PGO Mold executable path was overwritten; its recorded hash `32ce2ade…` does not match the file now there. It is therefore not valid to relabel that path as an old frozen PGO control.','',
'A second five-round, three-arm replay holds the intermediate correctness-fixed Bald constant. It demonstrates how a stronger comparator can expose residual losses, but cannot assign the difference between upstream source changes, PGO, compiler, and allocator configuration.','',
'| Application | Intermediate Bald ms | Old C++ Mold ms | Current PGO Mold ms |','|---|---:|---:|---:|']
for row in mold['results']:
 t=row['median_ms'];text.append('| '+row['project']+' | '+' | '.join(f'{t[k]:.1f}' for k in ['bald-correctness-fixed','mold-old-cpp','mold-now'])+' |')
text += ['',
'Onefetch is a clear example of the ranking change: the same intermediate Bald beats the older Mold build but loses to the replacement. Close results in this short replay do not supersede the earlier independent 12-pair qualification losses; notably cargo-msrv and ruff do not show their prior loss in these short medians. The older C++ build is not the matched-PGO build from the canonical September scorecard.','',
'## What the evidence establishes, and what it does not','',
'- Confirmed mechanism: filesystem choice alone changes the winner for mise and rainfrog; Bald’s disk-oriented allocation path explains a major weakness on tmpfs.',
'- Confirmed new cost: the September-18 serial branch-chain pass materially increases cargo-udeps link time; our fix preserves the feature and parallelizes the work.',
'- Demonstrated comparator/build difference: current Mold is faster than the retained older C++ build; a pure upstream-source contribution is not isolated.',
'- No demonstrated broad Wild leap or August-25-to-September-19 Bald slowdown on these eight matched tmpfs replays.',
'- Historical 126/126 point wins, 14/14 fixed-scorecard wins, and current confidence-qualified application wins must not be treated as the same claim. All eight workloads were in the older Wild corpus, so corpus expansion alone is insufficient.',
'- Exact attribution of every change since the August-14 all-win result would require its lost exact Bald/Wild binaries or reconstructed matched builds and a source bisection. The report does not invent that decomposition.', '',
'## Prevention and reproduction','',
'A small inner-loop sentinel set should include cargo-udeps plus large-output mise/rainfrog on both ext4 and tmpfs, with old/new Bald and immutable comparator identities. Preserve full application qualification for the end. Record filesystem, thread policy, cache/output state, build/PGO provenance, and raw samples alongside the benchmark result; the small synthetic scorecard cannot stand in for this coverage.','',
'No linker code changed. `replay.py` reproduces the eight-target matrix; `replay.py --remaining-mold` reproduces the six-target comparator check; `replay-filesystems.py` performs the two-target filesystem check. `binaries.json` identifies the executables; `replay.json`, `remaining-mold.json`, and `filesystems.json` retain samples. The two compressed historical reports and `historical-evidence.md` preserve the older claim, invocations, and relevant source history. All replays validate successful ELF output; they are not full application runtime tests.','']
(root/'README.md').write_text('\n'.join(text))
