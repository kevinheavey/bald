"""Diagnostic Bald A/B using one byte-identical reused output inode per case.

This isolates binary changes from persistent differences between two output
allocations. It is not suitable for rivals that produce different layouts.
"""
import argparse, hashlib, json, statistics, subprocess, sys, tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from bench_env import controlled_environment
from bench_exec import run
from bench_host import assert_no_compilers
from bench_stats import balanced_pair_orders, paired_ratio
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--candidate', required=True)
p.add_argument('--control', required=True)
p.add_argument('--rounds', required=True, type=int)
p.add_argument('--workloads', default='blender-release,godot-debug')
p.add_argument('--json', required=True, type=Path)
p.add_argument('--name', required=True)
p.add_argument('--no-fork', action='store_true')
a = p.parse_args()
assert a.rounds >= 4 and a.rounds % 2 == 0
def digest(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()
bins = {'base': str(Path(a.control).resolve()), 'candidate': str(Path(a.candidate).resolve())}
env = controlled_environment(); env['BALD_CACHE'] = 'off'
report = {'configuration': vars(a) | {'json': str(a.json)},
          'binaries': {k: {'path': v, 'sha256': digest(v)} for k,v in bins.items()},
          'mode': 'ext4 reused output; shared inode; caller latency',
          'fork': not a.no_fork,
          'cells': [], 'complete': False}
def save(): a.json.write_text(json.dumps(report, indent=2)+'\n')
save()
with tempfile.TemporaryDirectory(prefix='bald-shared-inode-', dir='/tmp') as tmp:
    assert subprocess.check_output(['findmnt', '-n', '-o', 'FSTYPE', '-T', tmp], text=True).strip() == 'ext4'
    for work in a.workloads.split(','):
        out = Path(tmp)/'shared.out'; cwd = Path('/dev/shm/bald-article-inputs/bench')/work
        commands = {arm: [binary, '@rsp', '-o', str(out)] + (['--no-fork'] if a.no_fork else []) for arm,binary in bins.items()}
        hashes = {}; identity = None
        for arm in bins:
            assert_no_compilers()
            _, code, drained, err = run(commands[arm], cwd=cwd, environment=env, timeout=300)
            assert code == 0 and drained, (arm, err)
            hashes[arm] = digest(out)
            actual = (out.stat().st_dev, out.stat().st_ino, out.stat().st_size)
            assert identity is None or identity == actual
            identity = actual
        assert hashes['base'] == hashes['candidate'], 'shared output requires identical bytes'
        key = a.name+'.'+work+'.shared.reuse.'+('no-fork' if a.no_fork else 'fork')
        orders = balanced_pair_orders(a.rounds, key); samples = []
        for index, order in enumerate(orders):
            for ch in order:
                arm = 'base' if ch == 'A' else 'candidate'
                assert_no_compilers()
                ms, code, drained, err = run(commands[arm], cwd=cwd, environment=env, timeout=300)
                assert_no_compilers()
                assert code == 0 and drained, (arm, err)
                assert identity == (out.stat().st_dev, out.stat().st_ino, out.stat().st_size)
                samples.append({'round': index, 'arm': arm, 'ms': ms})
                if index == a.rounds-1: assert digest(out) == hashes[arm]
        values = {arm: [s['ms'] for s in samples if s['arm']==arm] for arm in bins}
        cell = {'key': key, 'commands': commands, 'orders': orders, 'samples': samples,
                'hashes': hashes, 'identity': identity,
                'medians_ms': {arm: statistics.median(v) for arm,v in values.items()},
                'base_over_candidate': paired_ratio(values['candidate'], values['base'], key)}
        report['cells'].append(cell); save(); print(key, cell['base_over_candidate'], flush=True)
        out.unlink()
for arm, binary in report['binaries'].items():
    assert digest(binary['path']) == binary['sha256']
report['complete'] = True; save()
