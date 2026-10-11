#!/usr/bin/env python3
"""Profile and time matched canonical PE releases on valid zero-addend links."""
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
import tempfile

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'scripts'))
import bench_env
import bench_exec
import bench_stats

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('baseline', type=Path, help='directory containing bald and bald-pe')
p.add_argument('candidate', type=Path)
p.add_argument('--baseline-revision', required=True)
p.add_argument('--candidate-revision', required=True)
p.add_argument('--phase', choices=['profile', 'all'], default='all')
p.add_argument('--rounds', type=int, default=3000)
p.add_argument('--case')
p.add_argument('--work-dir', type=Path)
p.add_argument('--cpu', type=int, help='native CPU; defaults to first allowed CPU')
p.add_argument('--output', type=Path, required=True)
a = p.parse_args()
cpu = min(os.sched_getaffinity(0)) if a.cpu is None else a.cpu
os.sched_setaffinity(0, {cpu})
work = a.work_dir or Path(tempfile.mkdtemp(prefix='bald-pe-branch-perf-'))
work.mkdir(exist_ok=True)
bins = {'base': a.baseline.resolve(), 'cand': a.candidate.resolve()}
env = bench_env.controlled_environment()
env.update(RAYON_NUM_THREADS='1', BALD_CACHE='0')

def run(argv):
    return subprocess.run(list(map(str, argv)), env=env, capture_output=True, check=True)

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

inputs = []

def compile_input(name, text, target, suffix='s'):
    src = work / f'{name}.{suffix}'
    src.write_text(text)
    obj = src.with_suffix('.obj')
    run(['clang', '-target', target, '-O1', '-c', src, '-o', obj])
    inputs.extend((src, obj))
    return obj

small = {}
for label, target in [('x64', 'x86_64-pc-windows-msvc'), ('arm64', 'aarch64-pc-windows-msvc')]:
    small[label] = compile_input(label, 'int entry(void){return 42;}\n', target, 'c')
branches = {}
target_obj = compile_input('branch-target', '.text\n.globl target\ntarget:\n mov w0,#42\n ret\n.section .rdata,"dr"\n.quad target\n', 'aarch64-pc-windows-msvc')
for kind, instruction in [('26', 'b'), ('19', 'b.eq'), ('14', 'tbz w0,#3,')]:
    text = '.text\n.globl entry\nentry:\n mov w0,#0\n cmp w0,#0\n'
    text += f' {instruction} target\n' * 4096
    branches[kind] = compile_input('branch' + kind, text, 'aarch64-pc-windows-msvc')
    relocs = run(['llvm-readobj', '--relocations', branches[kind]]).stdout
    assert relocs.count(f'IMAGE_REL_ARM64_BRANCH{kind}'.encode()) == 4096
cases = {}
for binary in ('bald', 'bald-pe'):
    for arch, obj in small.items():
        cases[f'{binary}-{arch}-ordinary'] = (binary, [obj], None)
    for kind, obj in branches.items():
        cases[f'{binary}-branch{kind}-4096'] = (binary, [obj, target_obj], kind)
if a.case:
    cases = {a.case: cases[a.case]}
report = {
    'baseline_revision': a.baseline_revision, 'candidate_revision': a.candidate_revision,
    'binary_sha256': {arm: {name: sha(directory/name) for name in ('bald','bald-pe')} for arm,directory in bins.items()},
    'build_recipe': 'scripts/build-release.sh -p bald -p bald-pe, same worktree and target for both arms',
    'scope': 'Linux cross links; ordinary x64/ARM64 and 4096 zero-addend branches, universal and standalone frontends; valid byte-identical outputs, warm inputs, fresh outputs, one worker, cache off, timestamp fixed',
    'environment': {cmd: subprocess.check_output(cmd.split(),text=True).strip() for cmd in ('uname -a','rustc --version','clang --version','lld-link --version','valgrind --version')},
    'input_sha256': {src.name: sha(src) for src in inputs},
    'margin_percent': 1, 'suite_alpha': .025,
    'cpu_affinity': sorted(os.sched_getaffinity(0)),
    'follow_up': 'An inconclusive case gets a fresh fixed 4000-pair confirmation at alpha .025, without pooling or early stopping.',
    'cases': {},
}

def save():
    a.output.write_text(json.dumps(report, indent=2) + '\n')

def sections(image):
    data = Path(image).read_bytes()
    pe = struct.unpack_from('<I', data, 60)[0]
    base = struct.unpack_from('<Q', data, pe + 48)[0]
    table = pe + 24 + struct.unpack_from('<H', data, pe + 20)[0]
    result = {}
    for i in range(struct.unpack_from('<H', data, pe + 6)[0]):
        at = table + i * 40
        label = data[at:at+8].rstrip(b'\0').decode()
        vsize, rva, rawsize, raw = struct.unpack_from('<IIII', data, at + 8)
        result[label] = (rva, data[raw:raw + min(vsize, rawsize)])
    return base, result

def check(image, kind):
    base, secs = sections(image)
    text_rva, text = secs['.text']
    if kind is None:
        return text
    target = struct.unpack_from('<Q', secs['.rdata'][1])[0] - base
    assert text[target-text_rva:target-text_rva+8] == bytes.fromhex('40058052c0035fd6')
    width = int(kind) if kind != '26' else 26
    lsb = 0 if kind == '26' else 5
    mask = (1 << width) - 1
    expected_opcode = {'26':0x14000000, '19':0x54000000, '14':0x36180000}[kind]
    for i in range(4096):
        at = 8 + i * 4
        word = int.from_bytes(text[at:at+4], 'little')
        assert word & ~(mask << lsb) == expected_opcode
        imm = (word >> lsb) & mask
        if imm & (1 << (width-1)):
            imm -= 1 << width
        assert text_rva + at + imm * 4 == target
    return None

for name, (binary, objects, kind) in cases.items():
    row = report['cases'][name] = {'rounds': a.rounds, 'argv': {}, 'instructions': {arm: [] for arm in bins}}
    flags = ['/entry:entry', '/subsystem:console', '/opt:noref,noicf', '/timestamp:0']
    ref = work / f'{name}-lld.exe'
    run(['lld-link', *flags, '/nodefaultlib', f'/out:{ref}', *objects])
    expected = check(ref, kind)
    for arm, directory in bins.items():
        out = work / arm / f'{name}.exe'
        out.parent.mkdir(exist_ok=True)
        argv = [str(directory/binary), '--no-fork', '--threads=1', *flags, *map(str, objects), '-o', str(out)]
        run(argv)
        assert check(out, kind) == expected
        row['argv'][arm] = argv
    row['output_sha256'] = sha(row['argv']['base'][-1])
    assert sha(row['argv']['cand'][-1]) == row['output_sha256']
    for repeat in range(3):
        for arm in (tuple(bins) if repeat % 2 == 0 else tuple(reversed(bins))):
            profile = work / f'{name}-{arm}-{repeat}.cg'
            run(['taskset','-c',str(min(os.sched_getaffinity(0))),'valgrind','--tool=callgrind',f'--callgrind-out-file={profile}',*row['argv'][arm]])
            row['instructions'][arm].append(int(re.search(r'^summary: (\d+)',profile.read_text(),re.M)[1]))
    row['instruction_delta_percent'] = 100*(statistics.median(row['instructions']['cand'])/statistics.median(row['instructions']['base'])-1)
    print(name, 'valid and byte-identical; instruction change', row['instruction_delta_percent'], flush=True)
    save()
if a.phase == 'profile':
    sys.exit(0)

# All compilation, model checking and profiling precede native timing.
for name, row in report['cases'].items():
    samples = {arm: [] for arm in bins}
    orders = bench_stats.balanced_pair_orders(a.rounds, f'pe-branch:{name}:{a.rounds}')
    for i in range(10 + a.rounds):
        for letter in ('AB' if i < 10 else orders[i - 10]):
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
    pvalue = bench_stats.t_cdf((statistics.mean(logs)-math.log(1.01))/error,len(logs)-1)
    row.update(samples_ms=samples,pair_orders=orders,candidate_over_baseline_95ci=bench_stats.paired_ratio(samples['base'],samples['cand']),noninferiority_p_1_percent=pvalue)
    print(name,row['candidate_over_baseline_95ci'],flush=True)
    save()
names = list(report['cases'])
cleared = bench_stats.holm([report['cases'][n]['noninferiority_p_1_percent'] for n in names],alpha=.025)
report['noninferiority'] = {'cleared':[n for n,ok in zip(names,cleared) if ok], 'inconclusive':[n for n,ok in zip(names,cleared) if not ok]}
save()
print(report['noninferiority'],flush=True)
