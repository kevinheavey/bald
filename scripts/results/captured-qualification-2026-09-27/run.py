"""09-27 captured-corpus qualification of 31d85dd7: correctness replay against
that morning's b1ce8b48, 12-pair primary, 30-pair confirmation, ext4."""
import gzip
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[2]
WORK = Path('/tmp/bald-captured-20260927')
LINKERS = Path('/home/user/reference/bald-captured-apps/linkers')
BALD = LINKERS / 'captured-20260927-candidate/bald'
BASELINE = LINKERS / 'captured-20260927-baseline/bald'
PRIOR = ROOT.parent / 'latest-linkers-captured-2026-09-19'

def read_gzip(path):
    with gzip.open(path, 'rt') as source:
        return json.load(source)

def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def key(row):
    return row['project_id'], row['binary'], row['lto_stratum']

def main():
    WORK.mkdir(exist_ok=True)
    assert subprocess.check_output(['findmnt', '-n', '-o', 'FSTYPE', '-T', str(WORK)], text=True).strip() == 'ext4'
    assert os.statvfs(WORK).f_bavail * os.statvfs(WORK).f_frsize > 16 * 2**30
    expected = read_gzip(ROOT.parent / 'captured-optimization-2026-09-19/mold.json.gz')
    assert len(expected['results']) == 144 and all(r.get('a_invocation') for r in expected['results'])
    (WORK / 'invocations.json').write_text(json.dumps(expected))
    audits = read_gzip(PRIOR / 'export-audit-with-mold.json.gz')
    old = json.loads((ROOT.parent / 'captured-optimization-2026-09-19/manifest.json').read_text())
    binaries = {'bald': BALD / 'ld', **{r: LINKERS / 'latest-20260919-captured' / r / 'ld' for r in ('mold', 'wild')}}
    for rival in ('mold', 'wild'):
        assert sha(binaries[rival]) == old[rival]['sha256']
    assert sha(binaries['bald']).startswith('a36ccd0109b15055')
    assert sha(BASELINE / 'ld').startswith('73415f6aec11d8c7')
    stat = os.statvfs(WORK)
    manifest = {'head': subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=REPO, text=True).strip(),
                'binaries': {name: {'path': str(path), 'sha256': sha(path)} for name, path in binaries.items()},
                'filesystem': 'ext4', 'output_root': str(WORK),
                'free_bytes_start': stat.f_bfree * stat.f_frsize, 'available_bytes_start': stat.f_bavail * stat.f_frsize,
                'baseline': {'path': str(BASELINE / 'ld'), 'sha256': sha(BASELINE / 'ld'), 'commit': 'b1ce8b48'},
                'candidate_commit': '31d85dd7',
                'primary_pairs': 12, 'confirmation_pairs': 30,
                'confirmation_selection': 'All comparable primary rows whose 95% interval does not establish a Bald win; select by project, including siblings.',
                'contract_audits': str(PRIOR / 'export-audit-with-mold.json.gz'),
                'competitor_revisions': {r: old[r]['revision'] for r in ('mold', 'wild')}}
    (ROOT / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
    # Unattended security updates on 09-25/26 replaced libexpat, libpcap,
    # libxml2, glib, libcurl and ld.so.cache after the 09-19 capture, so the
    # recorded invocations no longer match their inputs. The first timing run
    # re-probes every link through its compiler driver; later runs reuse that
    # fresh report. The correctness replay needs no recorded identities.
    fresh_invocations = WORK / 'mold-primary.json'
    verify = ['uv', 'run', '--no-project', 'python', '-I', str(ROOT.parent / 'captured-fixes-2026-09-19/verify-corpus.py'),
              '--candidate', str(BALD), '--baseline', str(BASELINE),
              '--output-dir', str(WORK / 'correctness'), '--json', str(WORK / 'verification.json')]
    if not (WORK / 'verification.json').exists():
        print('Starting correctness replay', flush=True)
        with (WORK / 'verification.log').open('w') as log:
            subprocess.run(verify, cwd=REPO, stdout=log, stderr=subprocess.STDOUT, check=True)
    verification = json.loads((WORK / 'verification.json').read_text())['results']
    assert len(verification) == 144
    assert all(r.get('identical_bytes') is True for r in verification if r['lto_stratum'] == 'non-lto')
    status = {}
    for phase, runs, seed in [('primary', 12, 20260927), ('confirmation', 30, 20260928)]:
        for rival in ('mold', 'wild'):
            projects = []
            if phase == 'confirmation':
                excluded = {(r['project_id'], r['lto_stratum']) for r in audits
                            if not r['arms'][rival]['valid'] or set(r['arms'][rival].get('missing_vs_gnu', [])) - {'__bss_start', '_edata', '_end'}}
                rows = json.loads((WORK / (rival + '-primary.json')).read_text())['results']
                projects = sorted({r['project_id'] for r in rows if not r['errors']
                                   and (r['project_id'], r['lto_stratum']) not in excluded
                                   and r['paired_b_over_a_ci95'][0] <= 1})
                (WORK / (rival + '-confirmation-projects.json')).write_text(json.dumps(projects, indent=2) + '\n')
                if not projects:
                    continue
            label = rival + '-' + phase
            command = ['uv', 'run', '--no-project', 'python', str(REPO / 'scripts/bench-captured-apps.py'),
                       '--capture-root-list', '/home/user/reference/bald-captured-apps/capture-roots.txt',
                       '--linker-a', str(BALD), '--linker-b', str(binaries[rival].parent),
                       '--name-a', 'bald-20260927', '--name-b', rival, '--include-incomparable',
                       '--runs', str(runs), '--seed', str(seed),
                       '--timeout', '300', '--output-root', str(WORK / label), '--json', str(WORK / (label + '.json'))]
            if label != 'mold-primary':
                command.extend(['--invocations-from', str(fresh_invocations)])
            for project in projects:
                command.extend(['--project', project])
            (WORK / (label + '-command.json')).write_text(json.dumps(command, indent=2) + '\n')
            print('Starting', label, projects or 'all 144 links', flush=True)
            with (WORK / (label + '.log')).open('w') as log:
                status[label] = subprocess.run(command, cwd=REPO, stdout=log, stderr=subprocess.STDOUT).returncode
            assert (WORK / (label + '.json')).exists(), (label, status[label])
            (WORK / 'status.json').write_text(json.dumps(status, indent=2) + '\n')
            print('Finished', label, 'exit', status[label], flush=True)
    print('Qualification measurements complete', flush=True)

if __name__ == '__main__':
    main()
