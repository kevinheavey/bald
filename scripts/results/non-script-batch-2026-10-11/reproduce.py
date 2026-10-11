#!/usr/bin/env python3
"""Matched-release performance checks for the larger Mach-O/Wasm batch."""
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
sys.path.insert(0, str(ROOT/'scripts'))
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
work = Path('/tmp/bald-large-batch-perf-2026101107')
work.mkdir(exist_ok=True)
bins = {'base': args.baseline.resolve(), 'cand': args.candidate.resolve()}
env = bench_env.controlled_environment()
env.update(RAYON_NUM_THREADS='1', BALD_CACHE='0')
inputs = []

def run(argv):
    return subprocess.run(list(map(str, argv)), env=env, check=True, capture_output=True)

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def compile_input(label, text, target, suffix='c'):
    source = work/f'{label}.{suffix}'
    source.write_text(text)
    obj = source.with_suffix('.o')
    run(['clang', '-target', target, '-O1', '-c', source, '-o', obj])
    inputs.extend((source, obj))
    return obj

plain_macho = compile_input('macho-plain', 'int answer(void){return 42;}\n', 'arm64-apple-macos11')
pinned = compile_input('macho-pinned', ''.join(
    f'.text\n.globl _keep{i:05d}\n.private_extern _keep{i:05d}\n.weak_definition _keep{i:05d}\n.no_dead_strip _keep{i:05d}\n_keep{i:05d}:\nmov w0, #42\nret\n'
    for i in range(256)) + '.subsections_via_symbols\n', 'arm64-apple-macos11', 's')
plain_wasm = compile_input('wasm-plain', 'int answer(void){return 42;}\n', 'wasm32')
dynamic = {count: compile_input(f'wasm-dynamic-{count}', ''.join(
    f'__attribute__((visibility("default"))) int value{i}(void){{return {i};}}'
    for i in range(count)), 'wasm32') for count in (256, 4096)}
named = {count: compile_input(f'wasm-named-{count}', ''.join(
    f'__attribute__((export_name("export{i}"))) int func{i}(void){{return {i};}}'
    for i in range(count)), 'wasm32') for count in (8, 9, 4096, 16384)}
cases = {
    'macho-ordinary-final': ('macho', False, plain_macho, 0),
    'macho-ordinary-partial': ('macho', True, plain_macho, 0),
    'macho-pinned-weak-256-final': ('macho', False, pinned, 256),
    'macho-pinned-weak-256-partial': ('macho', True, pinned, 256),
    'wasm-ordinary-final': ('wasm', False, plain_wasm, 0),
    'wasm-ordinary-partial': ('wasm', True, plain_wasm, 0),
    **{f'wasm-dynamic-{n}': ('wasm', False, o, n) for n,o in dynamic.items()},
    **{f'wasm-named-{n}-partial': ('wasm', True, o, n) for n,o in named.items()},
}
if args.case:
    cases = {args.case: cases[args.case]}
report = {
    'baseline_revision': args.baseline_revision,
    'candidate_revision': args.candidate_revision,
    'build_recipe': 'scripts/build-release.sh -p bald, same worktree and target directory for both arms',
    'binary_sha256': {arm: sha(binary) for arm,binary in bins.items()},
    'scope': 'Linux cross links, warm inputs, fresh outputs, cache disabled, one worker; native timings cover valid byte-identical outputs',
    'suite_alpha': 0.025, 'margin_percent': 1,
    'follow_up': 'Fresh fixed 4000-pair confirmation at alpha 0.025 for an inconclusive comparison; no pooling or early stopping.',
    'input_sha256': {str(p.relative_to(work)): sha(p) for p in inputs},
    'environment': {cmd: subprocess.check_output(cmd.split(),text=True).strip() for cmd in ('uname -a','rustc --version','clang --version','wasm-ld --version','ld64.lld --version','valgrind --version')},
    'cases': {},
}

def save():
    args.output.write_text(json.dumps(report,indent=2)+'\n')

for name,(format,partial,obj,count) in cases.items():
    row = report['cases'][name] = {'rounds': args.rounds, 'argv': {}, 'instructions': {arm: [] for arm in bins}}
    for arm,binary in bins.items():
        output = work/arm/f'{name}.out'
        output.parent.mkdir(exist_ok=True)
        if format == 'macho':
            flags = ['-arch','arm64','--no-fork','--threads=1']
            flags += ['-r'] if partial else ['-dylib','-dead_strip','-install_name','/x/output.dylib']
        else:
            flags = ['--wasm','--threads=1']
            flags += ['-r'] if partial else ['--no-entry', '--export-dynamic' if count else '--export=answer']
        argv = [str(binary),*flags,str(obj),'-o',str(output)]
        run(argv)
        final = output.with_suffix('.final') if partial else output
        if partial:
            final_flags = ['-arch','arm64','-dylib','-dead_strip'] if format=='macho' else ['--wasm','--no-entry'] + ([] if count else ['--export=answer'])
            run([binary,*final_flags,output,'-o',final])
        if format == 'wasm':
            # Independently check every named function's value in the engine.
            prefix = 'export' if partial and count else 'value' if count else 'answer'
            script = 'const e=new WebAssembly.Instance(new WebAssembly.Module(require("fs").readFileSync(process.argv[1]))).exports;'
            script += f'const names=Object.keys(e).filter(n=>n.startsWith("{prefix}")); if(names.length!=={count or 1}) throw Error("export count");'
            script += f'for(let i=0;i<{count or 1};i++) if(e[{json.dumps(prefix)}+({count}>0?i:"")]()!==({count}>0?i:42)) throw Error("function value");'
            run(['node','-e',script,final])
        else:
            nm = run(['llvm-nm','-m',final]).stdout.decode()
            if count:
                assert len([line for line in nm.splitlines() if re.search(r' _keep\d+$',line)]) == count
            else:
                assert any(line.endswith(' _answer') for line in nm.splitlines())
        row['argv'][arm] = argv
    row['output_sha256'] = sha(row['argv']['base'][-1])
    assert sha(row['argv']['cand'][-1]) == row['output_sha256']
    for repeat in range(3):
        for arm in (tuple(bins) if repeat%2==0 else tuple(reversed(bins))):
            profile = work/f'{name}-{arm}.cg'
            run(['taskset','-c',str(min(os.sched_getaffinity(0))),'valgrind','--tool=callgrind',f'--callgrind-out-file={profile}',*row['argv'][arm]])
            row['instructions'][arm].append(int(re.search(r'^summary: (\d+)',profile.read_text(),re.M)[1]))
    row['instruction_delta_percent'] = 100*(statistics.median(row['instructions']['cand'])/statistics.median(row['instructions']['base'])-1)
    print(name,'valid and byte-identical; instruction delta',row['instruction_delta_percent'],flush=True)
    save()

# Correctness, input construction, compilation and profiling precede timing.
for name,row in report['cases'].items():
    samples = {arm: [] for arm in bins}
    orders = bench_stats.balanced_pair_orders(args.rounds,f'large-batch:{name}:{args.rounds}')
    for index in range(10+args.rounds):
        for letter in ('AB' if index<10 else orders[index-10]):
            arm = 'base' if letter=='A' else 'cand'
            argv = row['argv'][arm]
            bench_exec.remove_output(argv[-1])
            ms,code,drained,diagnostic = bench_exec.run(argv,cwd=work,environment=env)
            assert code==0 and drained,diagnostic
            assert sha(argv[-1]) == row['output_sha256']
            if index>=10:
                samples[arm].append(ms)
    logs = bench_stats.paired_log_ratios(samples['base'],samples['cand'])
    error = statistics.stdev(logs)/math.sqrt(len(logs))
    p = bench_stats.t_cdf((statistics.mean(logs)-math.log(1.01))/error,len(logs)-1)
    row.update(samples_ms=samples,pair_orders=orders,candidate_over_baseline_95ci=bench_stats.paired_ratio(samples['base'],samples['cand']),noninferiority_p_1_percent=p)
    print(name,row['candidate_over_baseline_95ci'],flush=True)
    save()
names = list(report['cases'])
cleared = bench_stats.holm([report['cases'][name]['noninferiority_p_1_percent'] for name in names],alpha=0.025)
report['noninferiority'] = {'cleared': [name for name,ok in zip(names,cleared) if ok], 'inconclusive': [name for name,ok in zip(names,cleared) if not ok]}
save()
print(report['noninferiority'],flush=True)
