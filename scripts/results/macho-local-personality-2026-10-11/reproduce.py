#!/usr/bin/env python3
"""Fixed-count release checks for Mach-O incremental personality resolution.

Build both revisions with scripts/build-release.sh -p bald first. Linux cross
links inspect unwind records; this is not a native macOS runtime benchmark.
"""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'scripts'))
import bench_env
import bench_exec
import bench_stats

parser = argparse.ArgumentParser()
parser.add_argument('baseline', type=Path)
parser.add_argument('candidate', type=Path)
parser.add_argument('--baseline-revision', required=True)
parser.add_argument('--candidate-revision', required=True)
parser.add_argument('--rounds', type=int, default=3000)
parser.add_argument('--case', help='Restrict an independently sampled follow-up')
parser.add_argument('--alpha', type=float, default=0.025)
parser.add_argument('--output', type=Path, default=Path(__file__).with_name('measurements.json'))
args = parser.parse_args()
work = Path('/tmp/bald-macho-personality-perf')
work.mkdir(exist_ok=True)
bins = dict(zip(('base', 'cand'), (args.baseline.resolve(), args.candidate.resolve())))
sha = lambda path: hashlib.sha256(Path(path).read_bytes()).hexdigest()
env = bench_env.controlled_environment()
env['RAYON_NUM_THREADS'] = '1'
fixtures = {}
for kind, count in [('ordinary', 1), ('external', 1), ('local', 1), ('local-many', 256)]:
    directory = work / kind
    directory.mkdir(exist_ok=True)
    src = directory / 'handlers.cpp'
    versions = []
    for version in (1, 2):
        source = ('extern "C" int __gxx_personality_v0(int,int,unsigned long,void*,void*) '
                  '{ return 0; }\n') if kind.startswith('local') else ''
        source += 'void may_throw(int);\n'
        for index in range(count):
            source += (f'int user{index}(int x) {{ '
                       + (f'try {{ may_throw(x + {index}); }} catch (int i) {{ return i; }} '
                          if kind != 'ordinary' else '')
                       + f'return x + {version}; }}\n')
        src.write_text(source)
        obj = directory / f'version{version}.o'
        subprocess.run(['clang++', '-target', 'arm64-apple-macos11', '-O2', '-c', str(src), '-o', str(obj)], check=True)
        versions.append(obj.read_bytes())
    edit = directory / 'edit.o'
    edit.write_bytes(versions[0])
    fixtures[kind] = (edit, versions)
cases = {'cold-ordinary': ('cold', 'ordinary'), 'null-ordinary': ('null', 'ordinary'),
         'patch-ordinary': ('patch', 'ordinary'), 'patch-external': ('patch', 'external'),
         'patch-local': ('patch', 'local'), 'patch-local-many': ('patch', 'local-many')}
if args.case:
    cases = {args.case: cases[args.case]}
report = {'baseline_revision': args.baseline_revision, 'candidate_revision': args.candidate_revision,
          'build_recipe': 'scripts/build-release.sh -p bald; matched plain release builds',
          'build_sha256': {arm: sha(path) for arm, path in bins.items()},
          'scope': 'Linux arm64 Mach-O cross links; warm input cache, --no-fork, one Rayon worker',
          'platform': subprocess.check_output(['uname', '-a'], text=True).strip(),
          'rustc': subprocess.check_output(['rustc', '--version'], text=True).strip(),
          'filesystem': subprocess.check_output(['findmnt', '-T', str(work), '-n', '-o', 'FSTYPE'], text=True).strip(),
          'input_sha256': {str(path): sha(path) for path in work.glob('*/version*.o')},
          'rounds': args.rounds, 'suite_alpha': args.alpha, 'margin_percent': 1,
          'load_start': os.getloadavg(), 'cases': {}}

def save():
    args.output.write_text(json.dumps(report, indent=2) + '\n')

def commands(name, kind):
    commands = {}
    for arm in bins:
        directory = work / arm / name
        directory.mkdir(parents=True, exist_ok=True)
        commands[arm] = [str(bins[arm]), '--incremental', '--no-fork', '--stats', '-dylib',
                         '-arch', 'arm64', '-platform_version', 'macos', '14', '14',
                         '-install_name', '/usr/lib/handlers.dylib', '-undefined', 'dynamic_lookup',
                         '-o', str(directory / 'handlers.dylib'), str(fixtures[kind][0])]
    return commands

def environment(name, arm, mode):
    return dict(env, BALD_CACHE='0' if mode == 'cold' else str(work / arm / name / 'cache'))

def initialize(name, kind, argv):
    fixtures[kind][0].write_bytes(fixtures[kind][1][0])
    for arm in bins:
        directory = work / arm / name
        for path in directory.glob('cache*'):
            path.unlink()
        result = subprocess.run(argv[arm], cwd=work, env=environment(name, arm, 'initial'), capture_output=True, text=True)
        assert result.returncode == 0, result.stderr

def validate(mode, text):
    expected = {'null': 'null-link', 'patch': 'patch-link:'}.get(mode)
    if expected:
        assert expected in text, text
    else:
        assert 'null-link' not in text and 'patch-link:' not in text, text

def run(name, arm, mode, argv):
    if mode == 'cold':
        bench_exec.remove_output(work / arm / name / 'handlers.dylib')
    ms, code, drained, diagnostic = bench_exec.run(argv, cwd=work, environment=environment(name, arm, mode))
    assert code == 0 and drained, diagnostic
    validate(mode, diagnostic)
    return ms

# Profiles precede timing; timings have a fixed, seeded, balanced AB/BA count.
for name, (mode, kind) in cases.items():
    argv = commands(name, kind)
    row = report['cases'][name] = {'argv': argv, 'mode': mode, 'kind': kind,
                                  'instructions': {arm: [] for arm in bins}}
    for repeat in range(3):
        initialize(name, kind, argv)
        if mode == 'patch':
            fixtures[kind][0].write_bytes(fixtures[kind][1][1])
        for arm in (tuple(bins) if repeat % 2 == 0 else tuple(reversed(bins))):
            log = work / f'{name}-{arm}.cg'
            result = subprocess.run(['taskset', '-c', str(min(os.sched_getaffinity(0))),
                'valgrind', '--tool=callgrind', '--fair-sched=yes', f'--callgrind-out-file={log}', *argv[arm]],
                cwd=work, env=environment(name, arm, mode), capture_output=True, text=True)
            assert result.returncode == 0, result.stderr
            validate(mode, result.stderr)
            row['instructions'][arm].append(int(re.search(r'^summary: (\d+)', log.read_text(), re.M)[1]))
    row['instruction_delta_percent'] = 100 * (statistics.median(row['instructions']['cand']) / statistics.median(row['instructions']['base']) - 1)
    print(name, 'instruction delta', row['instruction_delta_percent'], flush=True)
    save()

for name, row in report['cases'].items():
    mode, kind, argv = row['mode'], row['kind'], row['argv']
    initialize(name, kind, argv)
    orders = bench_stats.balanced_pair_orders(args.rounds, f'local-personality:{name}:{args.rounds}')
    samples = {arm: [] for arm in bins}
    for index in range(10 + args.rounds):
        if mode == 'patch':
            fixtures[kind][0].write_bytes(fixtures[kind][1][(index + 1) % 2])
        for letter in ('AB' if index < 10 else orders[index - 10]):
            arm = 'base' if letter == 'A' else 'cand'
            ms = run(name, arm, mode, argv[arm])
            if index >= 10:
                samples[arm].append(ms)
        if not kind.startswith('local'):
            assert sha(work / 'base' / name / 'handlers.dylib') == sha(work / 'cand' / name / 'handlers.dylib'), name
    # The buggy baseline omits local personality indices. Enforce the fixed
    # candidate's indices and a fresh-link oracle instead of equating outputs.
    if mode == 'patch' and kind.startswith('local'):
        cached = work / 'cand' / name / 'handlers.dylib'
        scratch = work / 'scratch' / name / 'handlers.dylib'
        scratch.parent.mkdir(parents=True, exist_ok=True)
        command = argv['cand'].copy()
        command[command.index('-o') + 1] = str(scratch)
        subprocess.run(command, env=dict(env, BALD_CACHE='0'), check=True, capture_output=True)
        def encodings(path):
            text = subprocess.check_output(['llvm-objdump', '--macho', '--unwind-info', str(path)], text=True)
            return sorted(int(value, 16) & 0xff000000 for value in re.findall(r', encoding=0x([0-9a-fA-F]+)', text))
        assert encodings(cached) == encodings(scratch)
        assert sum(value & 0x30000000 == 0x10000000 for value in encodings(cached)) == (256 if kind == 'local-many' else 1)
    logs = bench_stats.paired_log_ratios(samples['base'], samples['cand'])
    error = statistics.stdev(logs) / math.sqrt(len(logs))
    p = bench_stats.t_cdf((statistics.mean(logs) - math.log(1.01)) / error, len(logs) - 1)
    row.update(samples_ms=samples, pair_orders=orders,
               candidate_over_baseline_95ci=bench_stats.paired_ratio(samples['base'], samples['cand']),
               noninferiority_p_1_percent=p)
    print(name, 'wall ratio and CI', row['candidate_over_baseline_95ci'], flush=True)
    save()
names = list(report['cases'])
cleared = bench_stats.holm([report['cases'][name]['noninferiority_p_1_percent'] for name in names], alpha=args.alpha)
report['noninferiority'] = {'cleared': [name for name, ok in zip(names, cleared) if ok],
                          'inconclusive': [name for name, ok in zip(names, cleared) if not ok]}
report['load_end'] = os.getloadavg()
save()
