#!/usr/bin/env python3
"""Verify needed-library deduplication and measure unaffected valid links."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import re
import statistics
import struct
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
parser.add_argument('--case')
parser.add_argument('--output', type=Path, required=True)
args = parser.parse_args()
work = Path('/tmp/bald-macho-needed-perf')
work.mkdir(exist_ok=True)
bins = {'base': args.baseline.resolve(), 'cand': args.candidate.resolve()}
env = bench_env.controlled_environment()
env.update(RAYON_NUM_THREADS='1', BALD_CACHE='0')

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def run(argv):
    return subprocess.run(list(map(str, argv)), env=env, check=True, capture_output=True)

def dependencies(path):
    data = path.read_bytes()
    assert struct.unpack_from('<I', data)[0] == 0xfeedfacf
    offset = 32
    names = []
    for _ in range(struct.unpack_from('<I', data, 16)[0]):
        cmd, size = struct.unpack_from('<II', data, offset)
        assert size >= 8 and offset + size <= len(data)
        if cmd in (0xc, 0x80000018, 0x8000001f):
            start = offset + struct.unpack_from('<I', data, offset + 8)[0]
            end = data.index(b'\0', start, offset + size)
            names.append((cmd, data[start:end].decode()))
        offset += size
    return names

source = work / 'main.c'
source.write_text('int answer(void) { return 42; }\n')
lib = work / 'dep.c'
lib.write_text('int dep(void) { return 1; }\n')
validation = []
for arch in ('arm64', 'x86_64'):
    directory = work / arch
    directory.mkdir(exist_ok=True)
    main = directory / 'main.o'
    dep = directory / 'dep.o'
    for src, out in ((source, main), (lib, dep)):
        run(['clang', '-target', f'{arch}-apple-macos11', '-O2', '-c', src, '-o', out])
    common = ['-arch', arch, '-platform_version', 'macos', '11', '11', '-dylib', '-install_name', '/x/libout.dylib']
    library = directory / 'dep.dylib'
    run(['ld64.lld', '-arch', arch, '-platform_version', 'macos', '11', '11', '-dylib', '-install_name', '/x/libdep.dylib', dep, '-o', library])
    copies = [library, directory / 'copy1.dylib', directory / 'copy2.dylib']
    for copy in copies[1:]:
        copy.write_bytes(library.read_bytes())
    for needed in (None, 0, 1, 2):
        flags = ['-dead_strip_dylibs']
        for index, path in enumerate(copies):
            if index == needed:
                flags.append('-needed_library')
            flags.append(str(path))
        expected = [] if needed is None else [(0xc, '/x/libdep.dylib')]
        for arm, binary in [*bins.items(), ('llvm', Path('ld64.lld'))]:
            output = directory / f'{arm}-needed-{needed}.dylib'
            run([binary, *common, main, *flags, '-o', output])
            actual = dependencies(output)
            correct = actual == expected
            assert correct if arm != 'base' else correct == (needed in (None, 0))
            validation.append({'arch': arch, 'needed_position': needed, 'arm': arm, 'correct': correct, 'dependencies': actual, 'expected': expected, 'output_sha256': sha(output)})

# Fixed install names make output equality independent of output paths.
arm64 = work / 'arm64'
libs = []
for index in range(128):
    path = work / f'lib{index:03d}.tbd'
    path.write_text(f'--- !tapi-tbd-v3\narchs: [ arm64 ]\nplatform: macosx\ninstall-name: /x/lib{index:03d}.dylib\nexports:\n  - archs: [ arm64 ]\n    symbols: [ _dep ]\n...\n')
    libs.append(str(path))
flags = ['-arch', 'arm64', '-platform_version', 'macos', '11', '11', '-dylib', '-install_name', '/x/libout.dylib', '--no-fork', '--threads=1', str(arm64 / 'main.o')]
cases = {
    'no-dylibs': [],
    'one-dylib': [str(arm64 / 'dep.dylib')],
    'three-duplicate-dylibs': [str(arm64 / name) for name in ('dep.dylib', 'copy1.dylib', 'copy2.dylib')],
    '128-distinct-dylibs': libs,
    '128-duplicate-dylibs': ['-dead_strip_dylibs', '-needed_library', libs[0], *([libs[0]] * 127)],
}
if args.case:
    cases = {args.case: cases[args.case]}
report = {
    'baseline_revision': args.baseline_revision,
    'candidate_revision': args.candidate_revision,
    'baseline_build_note': 'Saved binary built at 8c92f9da; b416e724 only adds verification artifacts.',
    'build_recipe': 'scripts/build-release.sh -p bald',
    'binary_sha256': {arm: sha(binary) for arm, binary in bins.items()},
    'scope': 'Linux arm64 Mach-O cross-link latency, warm inputs, fresh output, one worker, cache disabled',
    'suite_alpha': 0.025,
    'margin_percent': 1,
    'follow_up': 'Fresh fixed-count 4000-pair samples at alpha 0.025 if inconclusive; no pooling or early stopping.',
    'validation': validation,
    'environment': {cmd: subprocess.check_output(cmd.split(), text=True).strip() for cmd in ('uname -a', 'rustc --version', 'clang --version', 'ld64.lld --version', 'valgrind --version')},
    'input_sha256': {str(path.relative_to(work)): sha(path) for path in work.rglob('*') if path.suffix in ('.c', '.o', '.tbd') or path.name in ('dep.dylib', 'copy1.dylib', 'copy2.dylib')},
    'cases': {},
}

def save():
    args.output.write_text(json.dumps(report, indent=2) + '\n')

for name, extra in cases.items():
    row = report['cases'][name] = {'rounds': args.rounds, 'argv': {}, 'instructions': {arm: [] for arm in bins}}
    expected_count = 0 if name == 'no-dylibs' else 128 if name == '128-distinct-dylibs' else 1
    for arm, binary in bins.items():
        output = work / arm / f'{name}.dylib'
        output.parent.mkdir(exist_ok=True)
        argv = [str(binary), *flags, *extra, '-o', str(output)]
        run(argv)
        assert len(dependencies(output)) == expected_count
        row['argv'][arm] = argv
    row['output_sha256'] = sha(row['argv']['base'][-1])
    assert sha(row['argv']['cand'][-1]) == row['output_sha256']
    for repeat in range(3):
        for arm in (tuple(bins) if repeat % 2 == 0 else tuple(reversed(bins))):
            profile = work / f'{name}-{arm}.cg'
            run(['taskset', '-c', str(min(os.sched_getaffinity(0))), 'valgrind', '--tool=callgrind', f'--callgrind-out-file={profile}', *row['argv'][arm]])
            row['instructions'][arm].append(int(re.search(r'^summary: (\d+)', profile.read_text(), re.M)[1]))
    row['instruction_delta_percent'] = 100 * (statistics.median(row['instructions']['cand']) / statistics.median(row['instructions']['base']) - 1)
    print(name, 'oracles pass; instruction delta', row['instruction_delta_percent'], flush=True)
    save()

# All compilation, correctness checks, and profiling precede native timing.
for name, row in report['cases'].items():
    samples = {arm: [] for arm in bins}
    orders = bench_stats.balanced_pair_orders(args.rounds, f'macho-needed:{name}:{args.rounds}')
    for index in range(10 + args.rounds):
        for letter in ('AB' if index < 10 else orders[index - 10]):
            arm = 'base' if letter == 'A' else 'cand'
            argv = row['argv'][arm]
            bench_exec.remove_output(argv[-1])
            ms, code, drained, diagnostic = bench_exec.run(argv, cwd=work, environment=env)
            assert code == 0 and drained, diagnostic
            assert sha(argv[-1]) == row['output_sha256']
            if index >= 10:
                samples[arm].append(ms)
    logs = bench_stats.paired_log_ratios(samples['base'], samples['cand'])
    error = statistics.stdev(logs) / math.sqrt(len(logs))
    p = bench_stats.t_cdf((statistics.mean(logs) - math.log(1.01)) / error, len(logs) - 1)
    row.update(samples_ms=samples, pair_orders=orders, candidate_over_baseline_95ci=bench_stats.paired_ratio(samples['base'], samples['cand']), noninferiority_p_1_percent=p)
    print(name, row['candidate_over_baseline_95ci'], flush=True)
    save()
names = list(report['cases'])
cleared = bench_stats.holm([report['cases'][name]['noninferiority_p_1_percent'] for name in names], alpha=0.025)
report['noninferiority'] = {'cleared': [name for name, ok in zip(names, cleared) if ok], 'inconclusive': [name for name, ok in zip(names, cleared) if not ok]}
save()
print(report['noninferiority'], flush=True)
