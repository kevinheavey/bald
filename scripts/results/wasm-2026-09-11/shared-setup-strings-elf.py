#!/usr/bin/env python3
"""Compare ELF merge scanning before/after sharing NUL-string validation."""
import csv
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess
import tempfile
import time

root = Path(__file__).resolve().parents[3]
packages = {
    'before': root/'target/dist/bald-wasm-interned-symbols/bin/bald',
    'after': root/'target/dist/bald-wasm-shared-setup-strings/bin/bald',
}
env = {**os.environ, 'RAYON_NUM_THREADS': '2', 'BALD_CACHE': '0', 'LC_ALL': 'C'}
results = {name: {'instructions': [], 'elapsed_seconds': [], 'counter_running_percent': [],
                 'binary_sha256': hashlib.sha256(tool.read_bytes()).hexdigest()}
           for name, tool in packages.items()}
with tempfile.TemporaryDirectory(prefix='bald-merge-compare-') as tmp:
    directory = Path(tmp)
    objects = []
    for unit in range(4):
        source = directory/f'{unit}.s'
        with source.open('w') as f:
            if unit == 0:
                f.write('.text\n.globl _start\n_start:\nmov $60, %eax\nmov $42, %edi\nsyscall\n')
            f.write('.section .rodata.str1.1,"aMS",@progbits,1\n')
            for i in range(20000):
                f.write('.asciz "string-%05d-%s"\n' % (i, 'x'*(i % 160)))
        obj = source.with_suffix('.o')
        subprocess.run(['/usr/bin/clang-18', '-c', str(source), '-o', str(obj)], check=True)
        objects.append(str(obj))
    output = directory/'output'
    args = ['--no-fork', '--threads=2', '--no-gc-sections', '--build-id=none',
            '-e', '_start', '-o', str(output), *objects]
    for name, tool in packages.items():
        subprocess.run([str(tool), *args], env=env, check=True, capture_output=True)
        assert subprocess.run([str(output)]).returncode == 42
        results[name]['output_sha256'] = hashlib.sha256(output.read_bytes()).hexdigest()
    assert results['before']['output_sha256'] == results['after']['output_sha256']
    for metric in ['instructions', 'elapsed_seconds']:
        for sample in range(7):
            order = list(packages)
            if sample % 2:
                order.reverse()
            for name in order:
                output.unlink(missing_ok=True)
                command = [str(packages[name]), *args]
                if metric == 'instructions':
                    counters = directory/'counters.csv'
                    subprocess.run(['perf', 'stat', '--no-big-num', '-x', ',', '-o', str(counters),
                                    '-e', 'instructions:u', '--', *command],
                                   env=env, check=True, capture_output=True)
                    event = next(row for row in csv.reader(counters.read_text().splitlines())
                                 if len(row) > 4 and row[2] == 'instructions:u')
                    results[name][metric].append(int(event[0]))
                    results[name]['counter_running_percent'].append(float(event[4]))
                else:
                    start = time.perf_counter()
                    subprocess.run(command, env=env, check=True, capture_output=True)
                    results[name][metric].append(time.perf_counter() - start)
    for result in results.values():
        for metric in ['instructions', 'elapsed_seconds']:
            result['median_'+metric] = statistics.median(result[metric])
report = {'fixture': 'ELF x86-64, four objects, 20000 repeated strings each, varying lengths',
          'threads': 2, 'samples': 7, 'runtime_exit': 42, 'results': results}
Path(__file__).with_suffix('.json').write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps(report, indent=2))
