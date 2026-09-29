"""Archive measurements and summarize ext4 qualification without cherry-picking."""
import csv
import gzip
import json
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent
WORK = Path('/tmp/bald-ext4-qualification')
sys.path.insert(0, str(ROOT.parents[2] / 'scripts'))
import bench_stats


def read(name):
    live = WORK / name
    if live.exists():
        return json.loads(live.read_text())
    with gzip.open(ROOT / (name + '.gz'), 'rt') as source:
        return json.load(source)


def key(row):
    return row['project_id'], row['binary'], row['lto_stratum']


def classify(row, excluded):
    if (row['project_id'], row['lto_stratum']) in excluded or row['errors']:
        return 'unavailable'
    low, high = row['paired_b_over_a_ci95']
    return 'win' if low > 1 else 'loss' if high < 1 else 'inconclusive'


def main():
    prior = ROOT.parent / 'latest-linkers-captured-2026-09-19'
    with gzip.open(prior / 'export-audit-with-mold.json.gz', 'rt') as source:
        audits = json.load(source)
    records, standings, unresolved, aggregates = [], [], [], []
    for rival in ('mold', 'wild'):
        excluded = {(r['project_id'], r['lto_stratum']) for r in audits
                    if not r['arms'][rival]['valid'] or set(r['arms'][rival].get('missing_vs_gnu', [])) - {'__bss_start', '_edata', '_end'}}
        primary = read(rival + '-primary.json')['results']
        assert len(primary) == 144
        name = rival + '-confirmation.json'
        confirmations = {key(r): r for r in read(name)['results']} if (WORK / name).exists() or (ROOT / (name + '.gz')).exists() else {}
        count = Counter()
        for row in primary:
            final = confirmations.get(key(row), row)
            verdict = classify(final, excluded)
            count[row['lto_stratum'], verdict] += 1
            for phase, sample in [('primary', row)] + ([('confirmation', final)] if key(row) in confirmations else []):
                interval = sample.get('paired_b_over_a_ci95') or [None, None]
                records.append(dict(rival=rival, project=row['project_id'], binary=row['binary'], stratum=row['lto_stratum'],
                                    phase=phase, verdict=classify(sample, excluded), final_verdict=verdict,
                                    bald_ms=sample.get('a_median_ms'), rival_ms=sample.get('b_median_ms'),
                                    rival_over_bald=sample.get('paired_b_over_a'), ci_low=interval[0], ci_high=interval[1]))
            if verdict in ('loss', 'inconclusive'):
                unresolved.append(dict(rival=rival, verdict=verdict, row=final))
        for stratum in ('non-lto', 'full-lto'):
            standings.append(dict(rival=rival, stratum=stratum, **{v: count[stratum, v] for v in ('win', 'loss', 'inconclusive', 'unavailable')}))
            cohort = [r for r in primary if r['lto_stratum'] == stratum and classify(r, excluded) != 'unavailable']
            aggregate = bench_stats.aggregate_paired_ratio([(r['a_ms'], r['b_ms']) for r in cohort],
                                                           f'ext4-qualification:{rival}:{stratum}', joint_rounds=True)
            aggregates.append(dict(rival=rival, stratum=stratum, workloads=len(cohort), primary_geomean=aggregate[0],
                                   ci95=list(aggregate[1:]), primary_only=True))
    with (ROOT / 'comparisons.csv').open('w', newline='') as output:
        writer = csv.DictWriter(output, fieldnames=list(records[0]), lineterminator='\n')
        writer.writeheader()
        writer.writerows(records)
    (ROOT / 'summary.json').write_text(json.dumps(dict(standings=standings, aggregates=aggregates), indent=2) + '\n')
    (ROOT / 'unresolved.json').write_text(json.dumps([{'rival': x['rival'], 'verdict': x['verdict'],
        **{k: x['row'].get(k) for k in ('project_id', 'binary', 'lto_stratum', 'a_median_ms', 'b_median_ms', 'paired_b_over_a', 'paired_b_over_a_ci95')}} for x in unresolved], indent=2) + '\n')
    verification = read('verification.json')['results']
    lines = ['# Full captured-corpus qualification on ext4', '',
             'Frozen Bald at commit `39803457` versus the pinned September 19 Mold/Wild builds. '
             'Exact binary and profile identities are in `manifest.json`.', '',
             '## Correctness', '',
             f'{len(verification)}/144 candidate links validated; '
             f'{sum(r.get("identical_bytes") is True for r in verification)}/135 non-LTO outputs matched the previously qualified baseline byte for byte. '
             f'{sum("missing_application_exports" in r["candidate"] for r in verification)} GNU application-export audits and '
             f'{sum("version_smoke" in r["candidate"] for r in verification)} startup checks were performed. '
             'Full-LTO bytes are not compared because compiler temporary names are nondeterministic.', '',
             '## Timing results', '',
             '| Rival | Stratum | Wins | Losses | Inconclusive | Unavailable |',
             '|---|---|---:|---:|---:|---:|']
    for s in standings:
        lines.append('| ' + ' | '.join(str(s[k]) for k in ('rival', 'stratum', 'win', 'loss', 'inconclusive', 'unavailable')) + ' |')
    lines += ['', '## Average speedups', '',
              'Equal-workload geometric means over comparable primary-run cases; rival/Bald greater than one favors Bald. '
              'LTO strata stay separate. Aggregate intervals reflect paired round noise for this fixed corpus. '
              'Selective confirmations determine individual verdicts but are not mixed into these averages.', '',
              '| Rival | Stratum | Comparable cases | Speedup | 95% interval |', '|---|---|---:|---:|---:|']
    for a in aggregates:
        lo, hi = a['ci95']
        lines.append(f"| {a['rival']} | {a['stratum']} | {a['workloads']} | {a['primary_geomean']:.3f}x | {lo:.3f}–{hi:.3f}x |")
    lines += ['', '## Cases without a demonstrated win', '',
              '| Rival | Project / binary | Stratum | Verdict | Bald / rival ms | Rival/Bald [95% interval] |',
              '|---|---|---|---|---:|---:|']
    for x in unresolved:
        r = x['row']; lo, hi = r['paired_b_over_a_ci95']
        lines.append(f"| {x['rival']} | {r['project_id']} / {r['binary']} | {r['lto_stratum']} | {x['verdict']} | {r['a_median_ms']:.2f} / {r['b_median_ms']:.2f} | {r['paired_b_over_a']:.4f} [{lo:.4f}, {hi:.4f}] |")
    lines += ['', '## Protocol and limits', '',
              'Outputs use verified ext4 at `/tmp/bald-ext4-qualification`, with more than 16 GiB available before the run. '
              'Rebuildable debug artifacts were cleared before qualification to avoid measuring with zero non-reserved free space. '
              'Inputs are warmed by an untimed base link. Outputs are fresh, Bald full-link caching is disabled, '
              'native automatic worker policies apply, and process descendants drain before the next arm. '
              'This does not simulate uncached disk reads or require durable fsync of output pages.', '',
              'Each rival is measured sequentially with 12 balanced AB/BA pairs per case and randomized workload order. '
              'All comparable primary rows lacking a clear Bald win receive independent 30-pair confirmation, selected by project '
              '(including sibling binaries/strata). Final verdicts use confirmation when available, otherwise primary. '
              'A win/loss requires the whole paired-bootstrap 95% interval above/below one. Overlap is inconclusive.', '',
              'The unchanged competitor binaries retain their audited export-contract exclusions: nmap non-LTO and Valkey '
              'non-LTO/full-LTO are unavailable rather than timing wins. Link failures remain in the raw records. '
              'GNU synthesized `_end`, `_edata`, and `__bss_start` do not count as application exports.', '',
              'Full-LTO timings include compiler backend work. A near-tie there does not establish equal linker-core performance. '
              'Previous tmpfs results remain separate; neither filesystem establishes universal rankings.', '',
              'See [phase analysis](analysis.md) for the remaining compiler-dominated comparisons.', '',
              'Run `run.py` for correctness replay and timing/confirmation, then `summarize.py` to regenerate this report. '
              'The durable captured corpus and frozen binaries are prerequisites. Raw reports, logs and commands are archived here.']
    (ROOT / 'README.md').write_text('\n'.join(lines) + '\n')
    for pattern in ('*-primary.json', '*-confirmation.json', '*-command.json', '*-projects.json', '*.log', 'status.json', 'verification.json'):
        for path in WORK.glob(pattern):
            (ROOT / (path.name + '.gz')).write_bytes(gzip.compress(path.read_bytes(), mtime=0))
    print(json.dumps(dict(standings=standings, aggregates=aggregates), indent=2))

if __name__ == '__main__':
    main()
