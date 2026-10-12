#!/usr/bin/env python3
"""Reproduce binding, signed-range, and truncated-field comparisons."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('baseline', type=Path)
p.add_argument('candidate', type=Path)
p.add_argument('--work-dir', type=Path, required=True)
p.add_argument('--output', type=Path, required=True)
a = p.parse_args()
a.work_dir.mkdir(parents=True, exist_ok=True)
env = {**os.environ, 'BALD_CACHE': '0', 'RAYON_NUM_THREADS': '1'}
linkers = {'base': [str(a.baseline.resolve()), '--no-fork', '--threads=1'],
           'cand': [str(a.candidate.resolve()), '--no-fork', '--threads=1'],
           'gnu': ['aarch64-linux-gnu-ld'], 'lld': ['ld.lld']}
def run(argv):
    return subprocess.run(list(map(str, argv)), env=env, capture_output=True, text=True, timeout=30,
                          preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_CORE, (0, 0)))
def compile(name, source):
    src = a.work_dir/(name+'.s')
    src.write_text(source)
    obj = src.with_suffix('.o')
    r = run(['clang', '-target', 'aarch64-linux-gnu', '-c', src, '-o', obj])
    assert r.returncode == 0, r
    return obj

def compare(name, objects, flags):
    results = {}
    for arm, command in linkers.items():
        out = a.work_dir/f'{name}-{arm}.elf'
        argv = [*command, '-m', 'aarch64linux', '-e', '_start', *flags, *objects, '-o', out]
        r = run(argv)
        result = results[arm] = dict(argv=list(map(str, argv)), code=r.returncode, stderr=r.stderr)
        if r.returncode == 0:
            result['relocations'] = run(['llvm-readelf', '-r', out]).stdout
            result['output_sha256'] = hashlib.sha256(out.read_bytes()).hexdigest()
    return results

provider = compile('provider', '.text\n.globl func\n.type func,@function\nfunc:mov w0,42\nret\n.data\n.globl data\n.type data,@object\n.size data,4\ndata:.word 42\n')
library = a.work_dir/'libprovider.so'
assert run(['ld.lld', '-m', 'aarch64linux', '-shared', '-soname', library.name, provider, '-o', library]).returncode == 0
forms = {'p64': ('R_AARCH64_PREL64', '.xword 0'), 'p32': ('R_AARCH64_PREL32', '.word 0'),
         'p16': ('R_AARCH64_PREL16', '.hword 0'), 'cond': ('R_AARCH64_CONDBR19', '.inst 0x54000000'),
         'test': ('R_AARCH64_TSTBR14', '.inst 0x36000000')}
report = dict(bindings=[], ranges=[], storage=[])
for name, (rtype, field) in forms.items():
    for target in ['func', 'data']:
        for visibility in ['import', 'default', 'hidden']:
            for location in (['read-only', 'writable'] if name.startswith('p') else ['code']):
                source = '.text\n.globl _start\n_start:\n'
                if location != 'code':
                    source += 'ret\n.section .fields,"'+('aw' if location == 'writable' else 'a')+'",@progbits\n'
                source += f'.reloc .,{rtype},{target}\n{field}\n'
                if visibility != 'import':
                    source += '.text\n.globl func\n.type func,@function\nfunc:mov w0,42\nret\n.data\n.globl data\n.type data,@object\n.size data,4\ndata:.word 42\n'
                    if visibility == 'hidden':
                        source += '.hidden func\n.hidden data\n'
                label = '-'.join([name, target, visibility, location])
                obj = compile(label, source)
                for mode in (['exe', 'pie'] if visibility == 'import' else ['shared']):
                    flags = {'exe': [], 'pie': ['-pie'], 'shared': ['-shared']}[mode]
                    results = compare(label+'-'+mode, [obj, *([library] if visibility == 'import' else [])], flags)
                    report['bindings'].append(dict(case=label, mode=mode, results=results))
for bits, field in [(16, '.hword 0'), (32, '.word 0')]:
    obj = compile(f'range{bits}', f'.text\n.globl _start\n_start:ret\n.data\n.reloc .,R_AARCH64_PREL{bits},target\n{field}\n')
    bound = 1 << (bits-1)
    for delta in [-bound-1, -bound, -1, 0, 1, bound-1, bound, 2*bound-1, 2*bound]:
        results = compare(f'range{bits}-{delta}', [obj], ['--section-start=.data=0x100000000', f'--defsym=target={0x100000000+delta}'])
        assert (results['cand']['code'] == 0) == (-bound <= delta < bound)
        assert results['cand']['code'] == results['gnu']['code']
        report['ranges'].append(dict(bits=bits, delta=delta, results=results))
for length in range(4, 9):
    obj = compile(f'short{length}', f'.text\n.globl _start\n_start:ret\n.data\n.reloc .,R_AARCH64_PREL64,_start\n.zero {length}\n')
    results = compare(f'short{length}', [obj], [])
    assert results['cand']['code'] == (0 if length == 8 else 1)
    assert 'panicked' not in results['cand']['stderr']
    report['storage'].append(dict(length=length, results=results))
report['input_sha256'] = {path.name: hashlib.sha256(path.read_bytes()).hexdigest() for path in a.work_dir.glob('*.o')}
report['binary_sha256'] = {arm: hashlib.sha256(Path(linkers[arm][0]).read_bytes()).hexdigest() for arm in ['base', 'cand']}
a.output.write_text(json.dumps(report, indent=2)+'\n')
print({key: len(report[key]) for key in ['bindings', 'ranges', 'storage']})
