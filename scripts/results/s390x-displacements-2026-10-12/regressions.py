#!/usr/bin/env python3
"""Compare effective 20-bit boundaries and execute negative-field programs."""
import argparse
import json
from pathlib import Path
import re
import subprocess

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('baseline', type=Path)
p.add_argument('candidate', type=Path)
p.add_argument('--work-dir', type=Path, required=True)
a = p.parse_args()
a.work_dir.mkdir(parents=True, exist_ok=True)
bins = {'base': str(a.baseline.resolve()), 'cand': str(a.candidate.resolve()), 'lld': 'ld.lld-18'}

def run(argv):
    return subprocess.run(list(map(str, argv)), capture_output=True, text=True, timeout=120)

def compile(name, source):
    src = a.work_dir / (name + '.s')
    src.write_text(source)
    obj = src.with_suffix('.o')
    out = run(['clang', '--target=s390x-linux-gnu', '-c', src, '-o', obj])
    assert out.returncode == 0, out.stderr
    return obj

def link(arm, obj, out, flags):
    result = run([bins[arm], *(['--no-fork', '--threads=1'] if arm != 'lld' else []), *flags, obj, '-o', out])
    return result

def displacement(image):
    syms = run(['llvm-readelf-18', '-sW', image])
    address = int(next(line.split()[1] for line in syms.stdout.splitlines() if line.split() and line.split()[-1] == 'field'), 16) + 2
    segments = run(['llvm-readelf-18', '-lW', image])
    segment = next(line.split() for line in segments.stdout.splitlines() if line.strip().startswith('LOAD') and int(line.split()[2],16) <= address < int(line.split()[2],16)+int(line.split()[4],16))
    offset = int(segment[1],16) + address-int(segment[2],16)
    b = image.read_bytes()[offset:offset+4]
    assert b[0] & 240 == 192 and b[3] == 4, b
    value = (b[0] & 15)*256 + b[1] + b[2]*4096
    return value if value < 524288 else value-1048576

def source(rtype, addend):
    symbol = '' if rtype == 'R_390_20' else 'data'
    section = '.section .tdata,"awT",@progbits\n.type data,@tls_object\n' if rtype == 'R_390_TLS_GOTIE20' else '.data\n.type data,@object\n'
    return f'.text\n.globl _start\n_start:lghi %r2,42\nlghi %r1,1\nsvc 0\n.globl field\nfield:.byte 0xe3,0x10,0xc0,0,0,4\n.reloc field+2,{rtype},{symbol}{addend:+}\n{section}.globl data\n.size data,8\ndata:.quad 42\n'

report = {'ranges': [], 'runtime': [], 'reference_policy': []}
for rtype in ['R_390_20','R_390_GOT20','R_390_GOTPLT20','R_390_TLS_GOTIE20']:
    for mode,flags in [('exe',[]),('pie',['-pie'])]:
        for arm in bins:
            name = f'{rtype}-{mode}-{arm}'
            obj = compile(name+'-zero', source(rtype,0))
            image = a.work_dir/(name+'-zero.elf')
            result = link(arm,obj,image,flags)
            if arm == 'lld' and mode == 'pie' and rtype == 'R_390_20':
                assert result.returncode != 0 and 'recompile with -fPIC' in result.stderr
                report['reference_policy'].append(dict(arm=arm,mode=mode,rtype=rtype,status=result.returncode,stderr=result.stderr))
                continue
            assert result.returncode == 0, result.stderr
            base = displacement(image)
            for value in [-524289,-524288,-1,0,524287,524288,1048575]:
                obj = compile(name+str(value),source(rtype,value-base))
                image = obj.with_suffix('.elf')
                result = link(arm,obj,image,flags)
                row = dict(rtype=rtype, mode=mode, arm=arm, desired_displacement=value, zero_addend_displacement=base, addend=value-base, status=result.returncode, stderr=result.stderr)
                if result.returncode == 0:
                    row['actual_displacement'] = displacement(image)
                if arm != 'base':
                    assert (result.returncode == 0) == (-524288 <= value <= 524287), row
                    if result.returncode == 0:
                        assert row['actual_displacement'] == value, row
                report['ranges'].append(row)
for name,code,relocation in [
    ('absolute', 'lghi %r3,84\nfield:lay %r2,0(%r3)\n', 'R_390_20,-42'),
    ('got', 'larl %r12,_GLOBAL_OFFSET_TABLE_\nagfi %r12,524288\nfield:lg %r3,0(%r12)\nlg %r2,0(%r3)\n', 'R_390_GOT20,data-524288'),
]:
    obj = compile(name,f'.text\n.globl _start\n_start:\n{code}\n.reloc field+2,{relocation}\nlghi %r1,1\nsvc 0\n.data\n.globl data\n.type data,@object\n.size data,8\ndata:.quad 42\n')
    for arm in bins:
        image = a.work_dir/(name+'-'+arm+'.elf')
        result = link(arm,obj,image,[])
        row = dict(name=name,arm=arm,link_status=result.returncode,stderr=result.stderr)
        if result.returncode == 0:
            row['runtime_status'] = run(['qemu-s390x-static',image]).returncode
        assert row['link_status'] != 0 if arm == 'base' else row.get('runtime_status') == 42, row
        report['runtime'].append(row)
(a.work_dir/'regressions.json').write_text(json.dumps(report,indent=2)+'\n')
print(f"{len(report['ranges'])} boundary checks; {sum('runtime_status' in row for row in report['runtime'])} QEMU executions")
