#!/usr/bin/env python3
"""Check private common round trips and matched-release latency."""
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
work = Path('/tmp/bald-macho-private-common-perf')
work.mkdir(exist_ok=True)
bins = {'base': args.baseline.resolve(), 'cand': args.candidate.resolve()}
env = bench_env.controlled_environment()
env.update(RAYON_NUM_THREADS='1', BALD_CACHE='0')

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def run(argv):
    return subprocess.run(list(map(str, argv)), env=env, check=True, capture_output=True)

def symbols(path):
    data = path.read_bytes()
    assert struct.unpack_from('<I', data)[0] == 0xfeedfacf
    offset = 32
    for _ in range(struct.unpack_from('<I', data, 16)[0]):
        cmd, size = struct.unpack_from('<II', data, offset)
        assert size >= 8 and offset + size <= len(data)
        if cmd == 2:
            symoff, count, stroff, strsize = struct.unpack_from('<IIII', data, offset + 8)
            out = {}
            for i in range(count):
                pos, ty, sect, desc, value = struct.unpack_from('<IBBHQ', data, symoff + 16*i)
                name = data[stroff+pos:data.index(b'\0', stroff+pos, stroff+strsize)].decode()
                out[name] = {'type': ty, 'section': sect, 'desc': desc, 'value': value}
            return out
        offset += size
    raise ValueError('missing symbol table')

def exports(path):
    text = run(['llvm-objdump', '--macho', '--exports-trie', path]).stdout.decode()
    return [line.split()[-1] for line in text.splitlines() if line.startswith('0x')]

validation = []
llvm_controls = []
for arch in ('arm64', 'x86_64'):
    directory = work / arch
    directory.mkdir(exist_ok=True)
    definitions = []
    for count, align in ((4, 32), (8, 64)):
        for private in (False, True):
            source = directory / f'common-{count}-{private}.c'
            visibility = '__attribute__((visibility("hidden")))' if private else ''
            source.write_text(f'{visibility} int secret[{count}] __attribute__((aligned({align})));\n')
            run(['clang', '-target', f'{arch}-apple-macos11', '-fcommon', '-c', source, '-o', source.with_suffix('.o')])
            definitions.append(source.with_suffix('.o'))
    caller = directory / 'caller.c'
    caller.write_text('extern int secret[]; int get(void) { return secret[0]; }\n')
    run(['clang', '-target', f'{arch}-apple-macos11', '-c', caller, '-o', caller.with_suffix('.o')])
    for case, (a, b, private) in enumerate(((1, 3, True), (1, 2, False), (0, 3, False))):
        for reverse in (False, True):
            inputs = [caller.with_suffix('.o'), *([definitions[b], definitions[a]] if reverse else [definitions[a], definitions[b]])]
            common = ['-arch', arch, '-platform_version', 'macos', '11', '11', '-dylib', '-install_name', '/x/output.dylib']
            for arm, binary in bins.items():
                prefix = directory / f'{arm}-{case}-{reverse}'
                direct = prefix.with_suffix('.direct.dylib')
                run([binary, *common, *inputs, '-o', direct])
                expected = sorted(['_get'] + ([] if private else ['_secret']))
                assert sorted(exports(direct)) == expected
                current = inputs
                for stage in (1, 2):
                    partial = prefix.with_suffix(f'.stage{stage}.o')
                    final = prefix.with_suffix(f'.stage{stage}.dylib')
                    run([binary, '-arch', arch, '-r', *current, '-o', partial])
                    s = symbols(partial)['_secret']
                    assert s['value'] == 32 and s['section'] == 0 and (s['desc'] >> 8) & 15 == 6
                    assert s['type'] & 0x0e == 0
                    run([binary, *common, partial, '-o', final])
                    observed = exports(final)
                    correct = bool(s['type'] & 0x10) == private and sorted(observed) == expected
                    assert correct if arm == 'cand' else correct == (not private)
                    validation.append({'arch': arch, 'case': case, 'reverse': reverse, 'private': private, 'stage': stage, 'arm': arm, 'correct': correct, 'symbol': s, 'exports': observed, 'expected_exports': expected, 'partial_sha256': sha(partial), 'final_sha256': sha(final)})
                    current = [partial]
            # LLVM has no relocatable Mach-O support. Its direct all-private
            # link still corroborates that the hidden common is not exported.
            if private:
                output = directory / f'llvm-{reverse}.dylib'
                run(['ld64.lld', *common, *inputs, '-o', output])
                observed = exports(output)
                assert sorted(observed) == expected
                llvm_controls.append({'arch': arch, 'reverse': reverse, 'exports': observed, 'output_sha256': sha(output)})

arm64 = work / 'arm64'
plain = work / 'plain.c'
plain.write_text('int answer(void) { return 42; }\n')
sources = [plain]
for count in (1, 256, 4096):
    source = work / f'commons-{count}.c'
    source.write_text(''.join(f'int common{i:05d};\n' for i in range(count)))
    sources.append(source)
for private in (False, True):
    source = work / f'mixed-{private}.c'
    source.write_text(''.join(('__attribute__((visibility("hidden"))) ' if private else '') + f'int common{i:05d}[{4 if private else 8}] __attribute__((aligned(64)));\n' for i in range(64)))
    sources.append(source)
for source in sources:
    run(['clang', '-target', 'arm64-apple-macos11', '-fcommon', '-O2', '-c', source, '-o', source.with_suffix('.o')])
cases = {
    'ordinary-final': ([plain.with_suffix('.o')], False),
    'ordinary-partial': ([plain.with_suffix('.o')], True),
    'public-common-1': ([work/'commons-1.o'], True),
    'public-common-256': ([work/'commons-256.o'], True),
    'public-common-4096': ([work/'commons-4096.o'], True),
    'mixed-64-public-private': ([work/'mixed-False.o', work/'mixed-True.o'], True),
}
if args.case:
    cases = {args.case: cases[args.case]}
report = {
    'baseline_revision': args.baseline_revision,
    'candidate_revision': args.candidate_revision,
    'baseline_build_note': 'Saved binary built at 0d9cc882; dcfad4dc only adds validation artifacts.',
    'build_recipe': 'scripts/build-release.sh -p bald',
    'binary_sha256': {arm: sha(binary) for arm, binary in bins.items()},
    'scope': 'Linux arm64 Mach-O cross links, warm inputs, fresh output, one worker, cache disabled',
    'suite_alpha': 0.025,
    'margin_percent': 1,
    'follow_up': 'Fresh fixed-count 4000-pair samples at alpha 0.025 if inconclusive; no pooling or early stopping.',
    'validation': validation,
    'llvm_direct_controls': llvm_controls,
    'environment': {cmd: subprocess.check_output(cmd.split(), text=True).strip() for cmd in ('uname -a', 'rustc --version', 'clang --version', 'ld64.lld --version', 'valgrind --version')},
    'input_sha256': {str(path.relative_to(work)): sha(path) for path in work.rglob('*') if path.suffix=='.c' or (path.suffix=='.o' and path.name.startswith(('common-', 'caller', 'commons-', 'mixed-', 'plain')))},
    'cases': {},
}

def save():
    args.output.write_text(json.dumps(report, indent=2) + '\n')

for name, (inputs, partial) in cases.items():
    row = report['cases'][name] = {'rounds': args.rounds, 'argv': {}, 'instructions': {arm: [] for arm in bins}}
    for arm, binary in bins.items():
        output = work / arm / f'{name}.o'
        output.parent.mkdir(exist_ok=True)
        flags = ['-r'] if partial else ['-dylib', '-install_name', '/x/output.dylib']
        argv = [str(binary), '-arch', 'arm64', *flags, '--no-fork', '--threads=1', *map(str, inputs), '-o', str(output)]
        run(argv)
        if partial:
            commons = {n:s for n,s in symbols(output).items() if s['type'] & 0x0e==0 and s['value']}
            expected_count = 64 if name.startswith('mixed') else int(name.split('-')[-1]) if name.startswith('public') else 0
            assert len(commons)==expected_count and all(s['type'] & 0x10==0 for s in commons.values())
            if name.startswith('mixed'):
                assert all(s['value']==32 and (s['desc']>>8)&15==6 for s in commons.values())
            final = output.with_suffix('.dylib')
            run([binary,'-arch','arm64','-dylib','-install_name','/x/output.dylib',output,'-o',final])
            assert set(commons).issubset(exports(final))
        row['argv'][arm] = argv
    row['output_sha256'] = sha(row['argv']['base'][-1])
    assert sha(row['argv']['cand'][-1]) == row['output_sha256']
    for repeat in range(3):
        for arm in (tuple(bins) if repeat%2==0 else tuple(reversed(bins))):
            profile=work/f'{name}-{arm}.cg'
            run(['taskset','-c',str(min(os.sched_getaffinity(0))),'valgrind','--tool=callgrind',f'--callgrind-out-file={profile}',*row['argv'][arm]])
            row['instructions'][arm].append(int(re.search(r'^summary: (\d+)',profile.read_text(),re.M)[1]))
    row['instruction_delta_percent']=100*(statistics.median(row['instructions']['cand'])/statistics.median(row['instructions']['base'])-1)
    print(name,'oracles pass; instruction delta',row['instruction_delta_percent'],flush=True)
    save()

# All compilation, correctness checks and profiling precede native timing.
for name,row in report['cases'].items():
    samples={arm:[] for arm in bins}
    orders=bench_stats.balanced_pair_orders(args.rounds,f'macho-common:{name}:{args.rounds}')
    for index in range(10+args.rounds):
        for letter in ('AB' if index<10 else orders[index-10]):
            arm='base' if letter=='A' else 'cand';argv=row['argv'][arm]
            bench_exec.remove_output(argv[-1])
            ms,code,drained,diagnostic=bench_exec.run(argv,cwd=work,environment=env)
            assert code==0 and drained,diagnostic
            assert sha(argv[-1])==row['output_sha256']
            if index>=10:samples[arm].append(ms)
    logs=bench_stats.paired_log_ratios(samples['base'],samples['cand'])
    error=statistics.stdev(logs)/math.sqrt(len(logs))
    p=bench_stats.t_cdf((statistics.mean(logs)-math.log(1.01))/error,len(logs)-1)
    row.update(samples_ms=samples,pair_orders=orders,candidate_over_baseline_95ci=bench_stats.paired_ratio(samples['base'],samples['cand']),noninferiority_p_1_percent=p)
    print(name,row['candidate_over_baseline_95ci'],flush=True);save()
names=list(report['cases']);cleared=bench_stats.holm([report['cases'][name]['noninferiority_p_1_percent'] for name in names],alpha=0.025)
report['noninferiority']={'cleared':[name for name,ok in zip(names,cleared) if ok],'inconclusive':[name for name,ok in zip(names,cleared) if not ok]}
save();print(report['noninferiority'],flush=True)
