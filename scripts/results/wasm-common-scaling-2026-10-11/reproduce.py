#!/usr/bin/env python3
"""Matched release checks for common-symbol scaling and ordinary Wasm links."""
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

parser = argparse.ArgumentParser()
parser.add_argument('baseline', type=Path)
parser.add_argument('candidate', type=Path)
parser.add_argument('--baseline-revision', required=True)
parser.add_argument('--candidate-revision', required=True)
parser.add_argument('--mode', choices=('full', 'partial'), default='full')
parser.add_argument('--baseline-build-note', default='Built from the named revision; identified by SHA-256.')
parser.add_argument('--ordinary-rounds', type=int, default=3000)
parser.add_argument('--case')
parser.add_argument('--output', type=Path, default=Path(__file__).with_name('measurements.raw.json'))
args = parser.parse_args()
work = Path('/tmp/bald-wasm-common-perf')
work.mkdir(exist_ok=True)
bins = dict(zip(('base', 'cand'), (args.baseline.resolve(), args.candidate.resolve())))
env = bench_env.controlled_environment()
env.update(RAYON_NUM_THREADS='1', BALD_CACHE='0')

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def uleb(value):
    result = bytearray()
    while value > 127:
        result.append((value & 127) | 128)
        value >>= 7
    result.append(value)
    return bytes(result)

def common_object(count):
    path = work / f'commons-{count}.o'
    symbols = bytearray(uleb(count))
    for i in range(count):
        name = f'common{i:05d}'.encode()
        symbols.extend(bytes([1, 3]) + uleb(len(name)) + name + uleb(16) + uleb(4))
    linking = b'\x07linking\x02\x08' + uleb(len(symbols)) + symbols
    path.write_bytes(b'\0asm\1\0\0\0\0' + uleb(len(linking)) + linking)
    return path

plain = work / 'plain.c'
plain.write_text('int answer(void){return 42;}\n')
data = work / 'data.c'
data.write_text(''.join(f'int value{i}={i+1};\n' for i in range(256)))
for source in (plain, data):
    subprocess.run(['clang', '--target=wasm32', '-O2', '-c', str(source), '-o', str(source.with_suffix('.o'))], check=True, capture_output=True)
commons = {n: common_object(n) for n in (1, 8, 9, 512, 4096, 16384, 8192)}
mixed = None
if args.mode == 'partial':
    mixed = work / 'mixed.c'
    mixed.write_text(''.join(f'int value{i}={i+1};\n' for i in range(8192)))
    subprocess.run(['clang', '--target=wasm32', '-O2', '-c', str(mixed), '-o', str(mixed.with_suffix('.o'))], check=True, capture_output=True)
cases = {
    'ordinary-code': (plain.with_suffix('.o'), ['--export=answer'], args.ordinary_rounds, 'answer'),
    'ordinary-data-256': (data.with_suffix('.o'), ['--export-all'], args.ordinary_rounds, 'data'),
}
for n in (1, 8, 9, 512, 4096, 16384):
    rounds = args.ordinary_rounds if n <= 9 else 500 if n == 512 else 100 if n == 4096 else 40
    cases[f'commons-{n}'] = (commons[n], ['--export-all'], rounds, n)
if args.mode == 'full':
    for retained in (2, 9):
        cases[f'commons-8192-live-{retained}'] = (commons[8192], [f'--export=common{i:05d}' for i in range(retained)], 1000, retained)
else:
    for retained in (1, 9):
        cases[f'mixed-8192-common-{retained}'] = ((commons[retained], mixed.with_suffix('.o')), ['--export-all'], 1000, {'data': 8192, 'commons': retained})
if args.case:
    cases = {args.case: cases[args.case]}
r = {
    'baseline_revision': args.baseline_revision,
    'candidate_revision': args.candidate_revision,
    'build_sha256': {arm: sha(path) for arm, path in bins.items()},
    'build_recipe': 'scripts/build-release.sh -p bald; matched plain releases',
    'scope': f'Linux wasm32 {args.mode} links, warm inputs, one worker, fresh output each invocation',
    'mode': args.mode,
    'baseline_build_note': args.baseline_build_note,
    'platform': subprocess.check_output(['uname', '-a'], text=True).strip(),
    'rustc': subprocess.check_output(['rustc', '--version'], text=True).strip(),
    'input_sha256': {str(path): sha(path) for path in [plain, plain.with_suffix('.o'), data, data.with_suffix('.o'), *commons.values(), *([mixed, mixed.with_suffix('.o')] if mixed else [])]},
    'suite_alpha': 0.025,
    'margin_percent': 1,
    'follow_up': 'If inconclusive, use fresh fixed-count 4000-pair samples at alpha 0.025, without pooling or early stopping.',
    'cases': {},
}

def save():
    args.output.write_text(json.dumps(r, indent=2) + '\n')

for name, (obj, flags, rounds, oracle) in cases.items():
    row = r['cases'][name] = {'rounds': rounds, 'argv': {}, 'instructions': {arm: [] for arm in bins}}
    for arm, binary in bins.items():
        directory = work / arm / args.mode / name
        directory.mkdir(parents=True, exist_ok=True)
        out = directory / ('fixture.wasm' if args.mode == 'full' else 'fixture.o')
        inputs = obj if isinstance(obj, tuple) else (obj,)
        argv = [str(binary), '-m', 'wasm32', *(['--no-entry'] if args.mode == 'full' else ['-r']), '--threads=1', *flags, *map(str, inputs), '-o', str(out)]
        row['argv'][arm] = argv
        subprocess.run(argv, env=env, check=True, capture_output=True)
        checked = out
        if args.mode == 'partial':
            checked = directory / 'checked.wasm'
            subprocess.run([str(binary), '-m', 'wasm32', '--no-entry', '--threads=1', *flags, str(out), '-o', str(checked)], env=env, check=True, capture_output=True)
        if isinstance(oracle, dict):
            check = f'let v=new DataView(e.memory.buffer);for(let i=0;i<{oracle["data"]};i++){{if(v.getInt32(e["value"+i].value,true)!==i+1)throw Error("mixed data");}}'
            check += f'for(let i=0;i<{oracle["commons"]};i++){{if(e["common"+String(i).padStart(5,"0")].value!==1024+{oracle["data"]}*4+16*i)throw Error("mixed common address");}}'
        elif oracle == 'answer':
            check = 'if(e.answer()!==42) throw Error("answer");'
        elif oracle == 'data':
            check = 'let v=new DataView(e.memory.buffer);for(let i=0;i<256;i++){if(v.getInt32(e["value"+i].value,true)!==i+1)throw Error("data");}'
        else:
            check = f'for(let i=0;i<{oracle};i++){{if(e["common"+String(i).padStart(5,"0")].value!==1024+16*i)throw Error("common address");}}'
            check += f'if(!new Uint8Array(e.memory.buffer,1024,{oracle}*16).every(x=>x===0))throw Error("common contents");'
            if not name.startswith('commons-8192'):
                check += f'if(e.__data_end.value!==1024+{oracle}*16)throw Error("common extent");'
        js = 'let bytes=require("fs").readFileSync(process.argv[1]);if(!WebAssembly.validate(bytes))throw Error("invalid");let e=new WebAssembly.Instance(new WebAssembly.Module(bytes)).exports;' + check
        subprocess.run(['node', '-e', js, str(checked)], check=True, capture_output=True)
    outs = {arm: Path(argv[-1]) for arm, argv in row['argv'].items()}
    assert sha(outs['base']) == sha(outs['cand']), name
    row['output_sha256'] = sha(outs['base'])
    if name not in ('commons-4096', 'commons-16384'):
        for repeat in range(3):
            for arm in (tuple(bins) if repeat % 2 == 0 else tuple(reversed(bins))):
                profile = work / f'{name}-{arm}.cg'
                proc = subprocess.run(['taskset', '-c', str(min(os.sched_getaffinity(0))), 'valgrind', '--tool=callgrind', f'--callgrind-out-file={profile}', *row['argv'][arm]], env=env, capture_output=True, text=True)
                assert proc.returncode == 0, proc.stderr
                row['instructions'][arm].append(int(re.search(r'^summary: (\d+)', profile.read_text(), re.M)[1]))
        row['instruction_delta_percent'] = 100 * (statistics.median(row['instructions']['cand']) / statistics.median(row['instructions']['base']) - 1)
    print(name, 'output/runtime oracles pass; instruction delta', row.get('instruction_delta_percent', 'scaling-only'), flush=True)
    save()

# All compilation, runtime checks, and instruction profiles precede timing.
for name, row in r['cases'].items():
    samples = {arm: [] for arm in bins}
    orders = bench_stats.balanced_pair_orders(row['rounds'], f'wasm-common:{name}:{row["rounds"]}')
    for index in range(10 + row['rounds']):
        for letter in ('AB' if index < 10 else orders[index - 10]):
            arm = 'base' if letter == 'A' else 'cand'
            argv = row['argv'][arm]
            out = Path(argv[-1])
            bench_exec.remove_output(out)
            ms, code, drained, diagnostic = bench_exec.run(argv, cwd=work, environment=env)
            assert code == 0 and drained, diagnostic
            assert sha(out) == row['output_sha256'], name
            if index >= 10:
                samples[arm].append(ms)
    logs = bench_stats.paired_log_ratios(samples['base'], samples['cand'])
    error = statistics.stdev(logs) / math.sqrt(len(logs))
    p = bench_stats.t_cdf((statistics.mean(logs) - math.log(1.01)) / error, len(logs) - 1)
    row.update(samples_ms=samples, pair_orders=orders, candidate_over_baseline_95ci=bench_stats.paired_ratio(samples['base'], samples['cand']), noninferiority_p_1_percent=p)
    print(name, 'latency ratio and CI', row['candidate_over_baseline_95ci'], flush=True)
    save()
names = list(r['cases'])
cleared = bench_stats.holm([r['cases'][name]['noninferiority_p_1_percent'] for name in names], alpha=0.025)
r['noninferiority'] = {'cleared': [name for name, ok in zip(names, cleared) if ok], 'inconclusive': [name for name, ok in zip(names, cleared) if not ok]}
save()
print(r['noninferiority'], flush=True)
