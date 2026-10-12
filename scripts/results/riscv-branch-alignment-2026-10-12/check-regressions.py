#!/usr/bin/env python3
"""Independent range/alignment oracle, GNU differential, and partial links."""
import argparse
import hashlib
import json
from pathlib import Path
import random
import struct
import subprocess

FORMS = {
    'branch': ('R_RISCV_BRANCH', 12, '.4byte 0x00050063'),
    'jal': ('R_RISCV_JAL', 20, '.4byte 0x0000006f'),
    'cb': ('R_RISCV_RVC_BRANCH', 8, '.2byte 0xc101'),
    'cj': ('R_RISCV_RVC_JUMP', 11, '.2byte 0xa001'),
}

def text_bytes(path):
    data = path.read_bytes()
    wide = data[4] == 2
    if wide:
        off = struct.unpack_from('<Q', data, 40)[0]
        size, count, names = struct.unpack_from('<HHH', data, 58)
        fmt = '<IIQQQQIIQQ'
    else:
        off = struct.unpack_from('<I', data, 32)[0]
        size, count, names = struct.unpack_from('<HHH', data, 46)
        fmt = '<IIIIIIIIII'
    sections = [struct.unpack_from(fmt, data, off + i * size) for i in range(count)]
    strings = sections[names]
    strings = data[strings[4]:strings[4] + strings[5]]
    for row in sections:
        if strings[row[0]:].split(b'\0', 1)[0] == b'.text':
            return data[row[4]:row[4] + row[5]]
    raise AssertionError('missing .text')

def displacement(name, data):
    x = int.from_bytes(data[:2 if name in ('cb', 'cj') else 4], 'little')
    if name == 'branch':
        value = ((x >> 31) & 1) << 12 | ((x >> 7) & 1) << 11 | ((x >> 25) & 63) << 5 | ((x >> 8) & 15) << 1
    elif name == 'jal':
        value = ((x >> 31) & 1) << 20 | ((x >> 12) & 255) << 12 | ((x >> 20) & 1) << 11 | ((x >> 21) & 1023) << 1
    elif name == 'cb':
        value = ((x >> 12) & 1) << 8 | ((x >> 5) & 3) << 6 | ((x >> 2) & 1) << 5 | ((x >> 10) & 3) << 3 | ((x >> 3) & 3) << 1
    else:
        value = ((x >> 12) & 1) << 11 | ((x >> 8) & 1) << 10 | ((x >> 9) & 3) << 8 | ((x >> 6) & 1) << 7 | ((x >> 7) & 1) << 6 | ((x >> 2) & 1) << 5 | ((x >> 11) & 1) << 4 | ((x >> 3) & 7) << 1
    width = FORMS[name][1] + 1
    return value - (1 << width) if value & (1 << (width - 1)) else value

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('baseline', type=Path)
p.add_argument('candidate', type=Path)
p.add_argument('--work-dir', type=Path, required=True)
p.add_argument('--output', type=Path, required=True)
a = p.parse_args()
a.work_dir.mkdir(parents=True, exist_ok=True)
rows = []
partial_rows = []
rng = random.Random(2026101207)
def link(ld, obj, out, flags):
    return subprocess.run([str(ld), '--no-fork', *flags, '-e', '_start', str(obj), '-o', str(out)] if ld != 'riscv64-linux-gnu-ld' else [ld, *flags, '-e', '_start', str(obj), '-o', str(out)], capture_output=True, text=True, timeout=20)
for arch, emu in [('riscv32', 'elf32lriscv'), ('riscv64', 'elf64lriscv')]:
    for name, (reloc, bits, instruction) in FORMS.items():
        limit = 1 << bits
        offsets = [-limit-2, -limit-1, -limit, -limit+1, -limit+2, -3, -2, -1, 0, 1, 2, 3, limit-2, limit-1, limit, limit+1, limit+2]
        offsets += [rng.randint(-limit-8, limit+8) for _ in range(48)]
        for i, offset in enumerate(offsets):
            stem = f'{arch}-{name}-{i}'
            src = a.work_dir / (stem + '.s')
            obj = src.with_suffix('.o')
            # Split the displacement between symbol value and signed addend.
            addend = rng.choice([-3, -1, 0, 1, 3])
            padding = max(0, -offset + 8)
            src.write_text(f'.option norelax\n.text\n.space {padding}\n.globl _start\n_start:\n.reloc _start,{reloc},target+({addend})\n{instruction}\n.globl target\n.set target,_start+({offset-addend})\n')
            subprocess.run(['clang', '-target', arch+'-linux-gnu', '-c', str(src), '-o', str(obj)], check=True, capture_output=True)
            valid = -limit <= offset < limit and offset % 2 == 0
            for mode in ['--no-relax', '--relax']:
                row = dict(arch=arch, form=name, offset=offset, addend=addend, mode=mode, valid=valid, results={})
                for arm, ld in [('gnu', 'riscv64-linux-gnu-ld'), ('base', a.baseline), ('cand', a.candidate)]:
                    out = a.work_dir / (stem + '-' + arm + '-' + mode[2:])
                    r = link(ld, obj, out, ['-m', emu, mode])
                    assert 'panicked' not in r.stderr and r.returncode >= 0, r.stderr
                    if arm != 'base':
                        assert (r.returncode == 0) == valid, (row, arm, r.stderr)
                    elif valid or offset % 2 == 0 or not -limit <= offset < limit:
                        assert (r.returncode == 0) == valid, (row, arm, r.stderr)
                    else:
                        assert r.returncode == 0, (row, arm, r.stderr)
                    result = row['results'][arm] = dict(exit_code=r.returncode)
                    if r.returncode == 0:
                        decoded = displacement(name, text_bytes(out)[padding:])
                        assert decoded == (offset if valid else offset-1), (row, decoded)
                        result.update(decoded=decoded, sha256=hashlib.sha256(out.read_bytes()).hexdigest())
                        out.unlink()
                if valid:
                    assert row['results']['base']['sha256'] == row['results']['cand']['sha256']
                rows.append(row)
            if i < 17:
                for producer, ld in [('gnu', 'riscv64-linux-gnu-ld'), ('cand', a.candidate)]:
                    partial = a.work_dir / (stem + '-' + producer + '.partial')
                    r = link(ld, obj, partial, ['-m', emu, '-r'])
                    assert r.returncode == 0, r.stderr
                    for consumer, ld2 in [('gnu', 'riscv64-linux-gnu-ld'), ('cand', a.candidate)]:
                        out = partial.with_suffix('.final')
                        r = link(ld2, partial, out, ['-m', emu, '--no-relax'])
                        assert (r.returncode == 0) == valid, (producer, consumer, offset, r.stderr)
                        if valid:
                            assert displacement(name, text_bytes(out)[padding:]) == offset
                            out.unlink()
                        partial_rows.append(dict(arch=arch, form=name, offset=offset, producer=producer, consumer=consumer, valid=valid, exit_code=r.returncode))
                    partial.unlink()
report = dict(seed=2026101207, baseline_sha256=hashlib.sha256(a.baseline.read_bytes()).hexdigest(), candidate_sha256=hashlib.sha256(a.candidate.read_bytes()).hexdigest(), rows=rows, partial_rows=partial_rows, cases=len(rows), partial_cases=len(partial_rows), baseline_silent_errors=sum(not row['valid'] and row['results']['base']['exit_code']==0 for row in rows), status='passed')
a.output.write_text(json.dumps(report, indent=2)+'\n')
print({k:v for k,v in report.items() if k not in ('rows', 'partial_rows')})
