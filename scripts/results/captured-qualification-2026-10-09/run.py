"""10-09 captured-corpus qualification of 897ff1a8 against the scorecard's
Mold 3.0.0 and Wild 6a992814 PGO builds: correctness replay, 12-pair primary,
30-pair confirmation of every row whose primary interval does not clear the
1% win margin, ext4."""
import json
import os
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[2]
WORK = Path('/tmp/bald-captured-20261009')
LINKERS = Path('/home/user/reference/bald-captured-apps/linkers')
ARMS = LINKERS / 'captured-20261009'
# The 09-27 candidate (a86fd2f8): a correctness baseline only. 10-08's GNU
# ld compatibility work changes some outputs, so bytes are reported, not
# required to match.
BASELINE = LINKERS / 'captured-20260927-candidate/bald'
ROOTS = '/home/user/reference/bald-captured-apps/capture-roots.txt'
MARGIN = 1.01


def sha(path):
    return subprocess.check_output(['sha256sum', str(path)], text=True).split()[0]


def main():
    WORK.mkdir(exist_ok=True)
    assert subprocess.check_output(['findmnt', '-n', '-o', 'FSTYPE', '-T', str(WORK)], text=True).strip() == 'ext4'
    stat = os.statvfs(WORK)
    assert stat.f_bavail * stat.f_frsize > 20 * 2**30
    binaries = {name: ARMS / name / 'ld' for name in ('bald', 'mold', 'wild')}
    assert sha(binaries['bald']).startswith('089ea8556043b683')
    assert sha(binaries['mold']).startswith('cf9d87eeac49b4a7')
    assert sha(binaries['wild']).startswith('4070982f5c5eda6c')
    manifest = {'head': subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=REPO, text=True).strip(),
                'candidate_commit': '897ff1a8',
                'binaries': {name: {'path': str(path), 'sha256': sha(path)} for name, path in binaries.items()},
                'competitor_revisions': {'mold': '8de38c35 (3.0.0)', 'wild': '6a992814'},
                'filesystem': 'ext4', 'output_root': str(WORK),
                'available_bytes_start': stat.f_bavail * stat.f_frsize,
                'baseline': {'path': str(BASELINE / 'ld'), 'sha256': sha(BASELINE / 'ld'), 'commit': 'a86fd2f8'},
                'primary_pairs': 12, 'confirmation_pairs': 30,
                'confirmation_selection': 'Projects with a successful primary row whose 95% lower bound is at most 1.01.'}
    (ROOT / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
    fresh_invocations = WORK / 'mold-primary.json'
    status = {}
    for phase, runs, seed in [('primary', 12, 20261009), ('confirmation', 30, 20261010)]:
        for rival in ('mold', 'wild'):
            label = rival + '-' + phase
            if (WORK / (label + '.json')).exists():
                continue
            projects = []
            if phase == 'confirmation':
                rows = json.loads((WORK / (rival + '-primary.json')).read_text())['results']
                projects = sorted({r['project_id'] for r in rows if not r['errors']
                                   and r.get('paired_b_over_a_ci95') and r['paired_b_over_a_ci95'][0] <= MARGIN})
                (WORK / (rival + '-confirmation-projects.json')).write_text(json.dumps(projects, indent=2) + '\n')
                if not projects:
                    continue
            command = ['uv', 'run', '--no-project', 'python', str(REPO / 'scripts/bench-captured-apps.py'),
                       '--capture-root-list', ROOTS,
                       '--linker-a', str(ARMS / 'bald'), '--linker-b', str(ARMS / rival),
                       '--name-a', 'bald-897ff1a8', '--name-b', rival, '--include-incomparable',
                       '--runs', str(runs), '--seed', str(seed),
                       '--timeout', '300', '--output-root', str(WORK / label), '--json', str(WORK / (label + '.json'))]
            if label != 'mold-primary':
                command.extend(['--invocations-from', str(fresh_invocations)])
            for project in projects:
                command.extend(['--project', project])
            (WORK / (label + '-command.json')).write_text(json.dumps(command, indent=2) + '\n')
            print('Starting', label, projects or 'all links', flush=True)
            with (WORK / (label + '.log')).open('w') as log:
                status[label] = subprocess.run(command, cwd=REPO, stdout=log, stderr=subprocess.STDOUT).returncode
            (WORK / 'status.json').write_text(json.dumps(status, indent=2) + '\n')
            print('Finished', label, 'exit', status[label], flush=True)
    # After the timing, so it never overlaps a timed link. The 09-19 report
    # verify-corpus.py replayed by default was pruned; replay this run's.
    verify = ['uv', 'run', '--no-project', 'python', '-I', str(ROOT.parent / 'captured-fixes-2026-09-19/verify-corpus.py'),
              '--candidate', str(ARMS / 'bald'), '--baseline', str(BASELINE), '--invocations', str(fresh_invocations),
              '--output-dir', str(WORK / 'correctness'), '--json', str(WORK / 'verification.json')]
    if not (WORK / 'verification.json').exists():
        print('Starting correctness replay', flush=True)
        with (WORK / 'verification.log').open('w') as log:
            status['verification'] = subprocess.run(verify, cwd=REPO, stdout=log, stderr=subprocess.STDOUT).returncode
        (WORK / 'status.json').write_text(json.dumps(status, indent=2) + '\n')
    print('Qualification measurements complete', flush=True)


if __name__ == '__main__':
    main()
