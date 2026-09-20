"""Short symbol-work benchmarks; run only after builds and tests have finished."""
import argparse
import gzip
import hashlib
import importlib.util
import json
import statistics
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[2]
sys.path.insert(0, str(REPO / 'scripts'))
import bench_exec
import bench_env
import bench_stats

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--candidate', required=True, type=Path)
parser.add_argument('--label', required=True)
parser.add_argument('--runs', type=int, default=12)
parser.add_argument('--prepare', action='store_true')
parser.add_argument('--only', action='append')
args = parser.parse_args()
work = Path('/tmp/bald-symbol-ideas')
work.mkdir(exist_ok=True)
assert subprocess.check_output(['findmnt', '-n', '-o', 'FSTYPE', '-T', str(work)], text=True).strip() == 'ext4'
baseline = Path('/home/user/reference/bald-captured-apps/linkers/optimization-20260919-v2/bald/ld')
arms = {'A': baseline, 'B': args.candidate.resolve()}
env = bench_env.controlled_environment()
env['BALD_CACHE'] = '0'
rows = []
for count in (1024, 4096, 16384, 262144):
    obj = work / f'scale-{count}.o'
    if args.prepare or not obj.exists():
        source = obj.with_suffix('.s')
        subprocess.run([sys.executable, str(REPO / 'scripts/gen-scale-symbols.py'), str(source), '--symbols', str(count)], check=True, stdout=subprocess.DEVNULL)
        subprocess.run(['cc', '-c', '-fPIC', str(source), '-o', str(obj)], check=True)
    rows.append(dict(name=f'scale-{count}-auto', cwd=str(work), argv=['-shared', '--hash-style=gnu', str(obj)]))
    if count in (4096, 262144):
        rows.append(dict(name=f'scale-{count}-t1', cwd=str(work), argv=['-shared', '--hash-style=gnu', '--threads=1', str(obj)]))
showcase = Path('/home/user/reference/bench/linker-showcase-v1')
for name in ('shared-registry', 'generated-api-server'):
    directory = showcase / name
    for width in ('auto', '1'):
        argv = ['@' + str(directory / 'link.rsp'), '--hash-style=gnu']
        if width != 'auto':
            argv.append('--threads=' + width)
        rows.append(dict(name=name + '-' + width, cwd=str(directory), argv=argv))
spec = importlib.util.spec_from_file_location('captured', REPO / 'scripts/bench-captured-apps.py')
captured = importlib.util.module_from_spec(spec)
sys.modules['captured'] = captured
spec.loader.exec_module(captured)
with gzip.open(ROOT.parent / 'captured-optimization-2026-09-19/mold.json.gz', 'rt') as source:
    corpus = json.load(source)['results']
for name in ('xplr', 'cargo-udeps', 'onefetch'):
    row = next(r for r in corpus if r['project_id'] == name and r['lto_stratum'] == 'non-lto')
    inv = captured.cached_invocation(row['a_invocation'], driver=baseline.parent, output=work / 'out')
    rows.append(dict(name=name, cwd=str(inv['cwd']), argv=inv['command'][1:], environment=inv['environment']))
if args.prepare:
    print('Fixtures ready; no measurements taken.')
    raise SystemExit(0)
if args.only:
    rows = [row for row in rows if row['name'] in args.only]
    assert len(rows) == len(args.only)
report = dict(runs=args.runs, filesystem='ext4', arms={key: {'path': str(path), 'sha256': hashlib.sha256(path.read_bytes()).hexdigest()} for key, path in arms.items()}, results=[])
for row in rows:
    samples = {key: [] for key in arms}
    orders = bench_stats.balanced_pair_orders(args.runs, row['name'])
    hashes = {}
    for trial, order in enumerate(['AB'] + orders):
        for key in order:
            output = work / 'out'
            captured.clean_output(output)
            command = [str(arms[key]), *row['argv'], '-o', str(output)]
            elapsed, rc, drained, diagnostic = bench_exec.run(command, cwd=row['cwd'], environment=row.get('environment', env), timeout=300)
            assert drained and captured.validate_elf(output, rc)[0], (row['name'], key, diagnostic)
            if trial:
                samples[key].append(elapsed)
            else:
                hashes[key] = hashlib.sha256(output.read_bytes()).hexdigest()
            captured.clean_output(output)
    assert hashes['A'] == hashes['B'], (row['name'], hashes)
    ratio = bench_stats.paired_ratio(samples['B'], samples['A'], row['name'])
    record = dict(name=row['name'], cwd=row['cwd'], argv=row['argv'], orders=orders,
                  samples_ms=samples, median_ms={k: statistics.median(v) for k, v in samples.items()},
                  baseline_over_candidate=ratio, output_sha256=hashes['A'])
    report['results'].append(record)
    (ROOT / (args.label + '.json')).write_text(json.dumps(report, indent=2) + '\n')
    print(row['name'], record['median_ms'], ratio, flush=True)
