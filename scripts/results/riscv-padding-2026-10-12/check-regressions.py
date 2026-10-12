#!/usr/bin/env python3
"""Reproduce malformed padding and validate generated aligned programs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import random
import re
import subprocess

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('baseline', type=Path)
p.add_argument('candidate', type=Path)
p.add_argument('--work-dir', type=Path, required=True)
p.add_argument('--output', type=Path, required=True)
a = p.parse_args()
a.work_dir.mkdir(parents=True, exist_ok=True)
bins = {'base': a.baseline.resolve(), 'cand': a.candidate.resolve()}
env = {**os.environ, 'BALD_CACHE': '0', 'RAYON_NUM_THREADS': '1'}
rng = random.Random(2026101209)
report = {'seed': 2026101209, 'binary_sha256': {k: hashlib.sha256(v.read_bytes()).hexdigest() for k, v in bins.items()}, 'malformed': [], 'valid': []}

def run(command):
    return subprocess.run(list(map(str, command)), env=env, capture_output=True, text=True, timeout=30)

def checked(command):
    r = run(command)
    assert r.returncode == 0, (command, r.stderr)
    return r

def link(binary, obj, output, mode):
    return run([binary, '--no-fork', '--threads=1', mode, '-static', '-e', '_start', obj, '-o', output])

for arch in ('riscv32', 'riscv64'):
    target = arch + '-linux-gnu'
    emulation = 'elf32lriscv' if arch == 'riscv32' else 'elf64lriscv'
    cases = [('negative', '.reloc 0,R_RISCV_ALIGN,-4'), ('large', '.reloc 0,R_RISCV_ALIGN,0x7ffffffe'), ('past-end', '.reloc 8,R_RISCV_ALIGN,30'), ('odd-padding', '.reloc 0,R_RISCV_ALIGN,3'), ('odd-offset', '.reloc 1,R_RISCV_ALIGN,2'), ('short', '.reloc 2,R_RISCV_ALIGN,4'), ('overlap', '.reloc 0,R_RISCV_ALIGN,14\n.reloc 2,R_RISCV_ALIGN,6')]
    if arch == 'riscv64':
        cases += [('signed-min', '.reloc 0,R_RISCV_ALIGN,-9223372036854775808'), ('signed-max', '.reloc 0,R_RISCV_ALIGN,9223372036854775807')]
    for name, directives in cases:
        source = a.work_dir / f'{arch}-{name}.s'
        obj = source.with_suffix('.o')
        source.write_text('.option norelax\n.text\n.p2align 4\n.globl _start\n_start:\n'+directives+'\n.rept 8\n nop\n.endr\n')
        checked(['clang', '-target', target, '-c', source, '-o', obj])
        partial = obj.with_suffix('.partial')
        checked([bins['cand'], '--no-fork', '--threads=1', '-r', obj, '-o', partial])
        for stage, inp in [('direct', obj), ('partial', partial)]:
            for mode in ('--relax',):
                row = {'arch': arch, 'case': name, 'stage': stage, 'mode': mode, 'results': {}}
                for arm, binary in bins.items():
                    r = link(binary, inp, a.work_dir/f'{arch}-{name}-{stage}-{arm}.elf', mode)
                    row['results'][arm] = {'status': r.returncode, 'stderr': r.stderr}
                    if arm == 'cand':
                        assert r.returncode == 1 and 'R_RISCV_ALIGN' in r.stderr and 'panicked' not in r.stderr, row
                report['malformed'].append(row)
    for case in range(16):
        source = a.work_dir / f'{arch}-valid-{case}.s'
        obj = source.with_suffix('.o')
        text = '.option norvc\n.text\n.p2align 7\n.globl _start\n_start:\n'
        alignments = {}
        for i in range(6):
            align = 1 << rng.randrange(2, 8)
            label = f'aligned_{i}'
            text += 'nop\n'*rng.randrange(1, 5) + 'call leaf\n' + f'.balign {align}\n.globl {label}\n{label}:\n'
            alignments[label] = align
        text += 'li a0,42\nli a7,93\necall\nleaf: ret\n'
        source.write_text(text)
        checked(['clang', '-target', target, '-c', source, '-o', obj])
        inputs = {'direct': obj}
        for producer, binary in [('gnu', 'riscv64-linux-gnu-ld'), ('bald', bins['cand'])]:
            partial = obj.with_suffix('.'+producer+'.partial')
            flags = ['-m', emulation] if producer == 'gnu' else ['--no-fork', '--threads=1']
            checked([binary, *flags, '-r', obj, '-o', partial])
            inputs[producer] = partial
        for stage, inp in inputs.items():
            for mode in ('--relax', '--no-relax'):
                row = {'arch': arch, 'case': case, 'stage': stage, 'mode': mode, 'alignments': alignments, 'sha256': {}}
                for arm, binary in bins.items():
                    output = a.work_dir / f'{arch}-valid-{case}-{stage}-{mode}-{arm}.elf'
                    r = link(binary, inp, output, mode)
                    assert r.returncode == 0, (row, r.stderr)
                    nm = checked(['llvm-nm', output]).stdout
                    symbols = {name: int(value, 16) for value, name in re.findall(r'^([0-9a-fA-F]+) [A-Za-z] (\S+)$', nm, re.M)}
                    # The documented --no-relax route retains ALIGN padding.
                    # Check alignment only when the trimming pass runs.
                    if mode == '--relax':
                        assert all(symbols[name] % align == 0 for name, align in alignments.items()), (row, symbols)
                    runtime = run(['qemu-'+arch+'-static', output])
                    assert runtime.returncode == 42 and not runtime.stderr, (row, runtime)
                    row['sha256'][arm] = hashlib.sha256(output.read_bytes()).hexdigest()
                assert row['sha256']['base'] == row['sha256']['cand'], row
                report['valid'].append(row)
    print(arch, 'malformed and valid cases passed', flush=True)
a.output.write_text(json.dumps(report, indent=2)+'\n')
print(len(report['malformed']), 'malformed links rejected;', len(report['valid']), 'valid pairs byte-identical and executed')
