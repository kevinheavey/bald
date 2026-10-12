#!/usr/bin/env python3
"""Matched PE DLL-input profiles and paired native latency measurements."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import re
import statistics
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'scripts'))
import bench_env
import bench_exec
import bench_stats

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('baseline', type=Path)
p.add_argument('candidate', type=Path)
p.add_argument('--baseline-revision', required=True)
p.add_argument('--candidate-revision', required=True)
p.add_argument('--work-dir', type=Path, required=True)
p.add_argument('--output', type=Path, required=True)
p.add_argument('--rounds', type=int, default=3000)
p.add_argument('--cpu', type=int, required=True)
p.add_argument('--phase', choices=['profile', 'timing'], required=True)
p.add_argument('--runtime-validation', type=Path)
a = p.parse_args()
os.sched_setaffinity(0, {a.cpu})
work = a.work_dir.resolve()
work.mkdir(exist_ok=True)
bins = {'base': a.baseline.resolve(), 'cand': a.candidate.resolve()}
env = bench_env.controlled_environment()
env.update(RAYON_NUM_THREADS='1', BALD_CACHE='0')

def run(argv):
    return subprocess.run(list(map(str, argv)), env=env, capture_output=True, check=True)

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def save():
    a.output.write_text(json.dumps(report, indent=2) + '\n')

if a.phase == 'profile':
    report = {
        'baseline_revision': a.baseline_revision,
        'candidate_revision': a.candidate_revision,
        'binary_sha256': {arm: {name: sha(directory/name) for name in ('bald', 'bald-pe')} for arm, directory in bins.items()},
        'environment': {cmd: subprocess.check_output(cmd.split(), text=True).strip() for cmd in ('uname -a', 'rustc --version', 'clang --version', 'lld-link --version', 'valgrind --version')},
        'cpu_affinity': sorted(os.sched_getaffinity(0)),
        'build_recipe': 'scripts/build-release.sh -p bald -p bald-pe; canonical releases, no PGO',
        'scope': 'Linux cross-link latency; valid byte-identical PE32/PE32+ outputs, warm inputs, fresh outputs, one worker, cache off, fixed timestamp, equal-length executable directories',
        'margin_percent': 1, 'suite_alpha': .025,
        'follow_up': 'Fresh fixed 4000-pair confirmation at alpha .025 for an inconclusive comparison; no pooling or early stopping.',
        'input_sha256': {}, 'cases': {},
    }
    for arch, target, emulation in [('x64', 'x86_64-pc-windows-msvc', 'i386pep'), ('i386', 'i686-pc-windows-msvc', 'i386pe')]:
        plain = work/f'{arch}-plain.c'
        plain.write_text('int entry(void) { return 42; }\n')
        run(['clang', '-target', target, '-O1', '-c', plain, '-o', plain.with_suffix('.obj')])
        inputs = [('ordinary', [plain.with_suffix('.obj')], None)]
        for count in (64, 4096):
            source = work/f'{arch}-provider-{count}.c'
            source.write_text(''.join(f'int f{i:04d}(void){{return {19 if i == 0 else 23 if i == count-1 else i % 101};}}\n' for i in range(count)))
            run(['clang', '-target', target, '-O1', '-c', source, '-o', source.with_suffix('.obj')])
            dll = source.with_suffix('.dll')
            rsp = source.with_suffix('.rsp')
            rsp.write_text('\n'.join(['/dll', '/noentry', '/nodefaultlib', '/safeseh:no', '/timestamp:0', '/opt:noref,noicf', f'/out:{dll}', str(source.with_suffix('.obj'))] + [f'/export:f{i:04d}' for i in range(count)]))
            run(['lld-link', '@' + str(rsp)])
            root = work/f'{arch}-root-{count}.c'
            root.write_text(f'int f0000(void); __declspec(dllimport) int f{count-1:04d}(void); int entry(void){{return f0000()+f{count-1:04d}();}}\n')
            run(['clang', '-target', target, '-O1', '-c', root, '-o', root.with_suffix('.obj')])
            # An independent reference links the corresponding explicit import
            # library. The runtime model is 19+23=42 for every DLL workload.
            reference = root.with_suffix('.reference.exe')
            run(['lld-link', '/entry:entry', '/subsystem:console', '/nodefaultlib', '/safeseh:no', f'/out:{reference}', root.with_suffix('.obj'), source.with_suffix('.lib')])
            exports = run(['llvm-readobj', '--coff-exports', dll]).stdout.decode()
            assert len(re.findall(r'^Export \{', exports, re.M)) == count
            inputs.append((f'dll-{count}', [root.with_suffix('.obj'), dll], reference))
        for binary in ('bald', 'bald-pe'):
            for label, objects, reference in inputs:
                name = f'{binary}-{arch}-{label}'
                row = report['cases'][name] = {'rounds': a.rounds, 'argv': {}, 'instructions': {arm: [] for arm in bins}, 'reference': str(reference) if reference else None}
                for arm, directory in bins.items():
                    output = work/arm/f'{name}.exe'
                    output.parent.mkdir(exist_ok=True)
                    argv = [str(directory/binary), '--no-fork', '--threads=1', '-m', emulation, '-e', '_entry' if arch == 'i386' else 'entry', '--subsystem', 'console', '--disable-auto-import', '--no-insert-timestamp', *map(str, objects), '-o', str(output)]
                    run(argv)
                    row['argv'][arm] = argv
                row['output_sha256'] = sha(row['argv']['base'][-1])
                assert sha(row['argv']['cand'][-1]) == row['output_sha256']
                for repeat in range(3):
                    for arm in (tuple(bins) if repeat % 2 == 0 else tuple(reversed(bins))):
                        profile = work/f'{name}-{arm}-{repeat}.cg'
                        run(['valgrind', '--tool=callgrind', f'--callgrind-out-file={profile}', *row['argv'][arm]])
                        row['instructions'][arm].append(int(re.search(r'^summary: (\d+)', profile.read_text(), re.M)[1]))
                row['instruction_delta_percent'] = 100*(statistics.median(row['instructions']['cand'])/statistics.median(row['instructions']['base'])-1)
                print(name, 'byte-identical; instruction change', row['instruction_delta_percent'], flush=True)
                save()
    report['input_sha256'] = {f.name: sha(f) for f in work.iterdir() if f.is_file() and f.suffix != '.cg'}
    save()
    sys.exit(0)

report = json.loads(a.output.read_text())
assert report['baseline_revision'] == a.baseline_revision and report['candidate_revision'] == a.candidate_revision
assert report['cpu_affinity'] == sorted(os.sched_getaffinity(0))
for arm, directory in bins.items():
    assert {name: sha(directory/name) for name in ('bald', 'bald-pe')} == report['binary_sha256'][arm]
assert a.runtime_validation is not None
validation = json.loads(a.runtime_validation.read_text())
assert set(validation['cases']) == set(report['cases'])
for name, row in report['cases'].items():
    assert validation['cases'][name]['output_sha256'] == row['output_sha256']
    assert validation['cases'][name]['expected_exit'] == 42
    assert validation['cases'][name]['all_passed']
report['runtime_validation_sha256'] = sha(a.runtime_validation)
for name, row in report['cases'].items():
    samples = {arm: [] for arm in bins}
    orders = bench_stats.balanced_pair_orders(a.rounds, f'pe-dll-inputs:{name}:{a.rounds}')
    for i in range(10 + a.rounds):
        for letter in ('AB' if i < 10 else orders[i-10]):
            arm = 'base' if letter == 'A' else 'cand'
            argv = row['argv'][arm]
            bench_exec.remove_output(argv[-1])
            ms, code, drained, diagnostic = bench_exec.run(argv, cwd=work, environment=env)
            assert code == 0 and drained, diagnostic
            assert sha(argv[-1]) == row['output_sha256']
            if i >= 10:
                samples[arm].append(ms)
    logs = bench_stats.paired_log_ratios(samples['base'], samples['cand'])
    error = statistics.stdev(logs)/math.sqrt(len(logs))
    pvalue = bench_stats.t_cdf((statistics.mean(logs)-math.log(1.01))/error, len(logs)-1)
    row.update(samples_ms=samples, pair_orders=orders, candidate_over_baseline_95ci=bench_stats.paired_ratio(samples['base'], samples['cand']), noninferiority_p_1_percent=pvalue)
    print(name, row['candidate_over_baseline_95ci'], flush=True)
    save()
names = list(report['cases'])
cleared = bench_stats.holm([report['cases'][n]['noninferiority_p_1_percent'] for n in names], alpha=.025)
report['noninferiority'] = {'cleared': [n for n, ok in zip(names, cleared) if ok], 'inconclusive': [n for n, ok in zip(names, cleared) if not ok]}
save()
print(report['noninferiority'], flush=True)
