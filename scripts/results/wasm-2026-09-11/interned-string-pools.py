#!/usr/bin/env python3
"""Compare Wasm string pools with repeated and mostly unique inputs."""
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
tools = {
    'before': root/'target/dist/bald-wasm-shared-setup-strings/bin/bald-wasm',
    'after': root/'target/dist/bald-wasm-interned-strings-final/bin/bald-wasm',
}
env = {**os.environ, 'RAYON_NUM_THREADS': '2', 'LC_ALL': 'C'}
report = {'samples': 7, 'threads': 2, 'scope': 'linker only, warm inputs, fresh output',
          'cpu_affinity': sorted(os.sched_getaffinity(0)), 'cases': []}
for case in ['duplicate_short', 'duplicate_long', 'unique_long']:
    with tempfile.TemporaryDirectory(prefix='bald-wasm-strings-') as tmp:
        directory = Path(tmp)
        objects = []
        for unit in range(4):
            source = directory/f'{unit}.c'
            values = []
            for i in range(2000):
                identity = i + (unit*2000 if case == 'unique_long' else 0)
                values.append('"prefix%04d%ssuffix"' % (identity, '' if case == 'duplicate_short' else 'x'*120))
            source.write_text('const char *strings%d[]={%s};\n%s' % (
                unit, ','.join(values), 'int result(void){return strings0[0][0];}' if unit == 0 else ''))
            obj = source.with_suffix('.o')
            subprocess.run(['/usr/bin/clang-18', '--target=wasm32', '-O1',
                            '-c', str(source), '-o', str(obj)], check=True)
            objects.append(str(obj))
        output = directory/'program.wasm'
        args = ['--threads=2', '--no-entry', '--no-gc-sections', '--export=result',
                '-O2', '-o', str(output), *objects]
        results = {name: {'instructions': [], 'elapsed_seconds': [], 'counter_running_percent': [],
                         'binary_sha256': hashlib.sha256(tool.read_bytes()).hexdigest()}
                   for name, tool in tools.items()}
        for name, tool in tools.items():
            subprocess.run([str(tool), *args], env=env, check=True)
            results[name]['output_sha256'] = hashlib.sha256(output.read_bytes()).hexdigest()
            results[name]['output_bytes'] = output.stat().st_size
            subprocess.run(['node', '-e',
                'WebAssembly.instantiate(require("fs").readFileSync(process.argv[1]),{}).then(({instance})=>{if(instance.exports.result()!==112)process.exit(1)}).catch(()=>process.exit(1))',
                str(output)], check=True)
        assert results['before']['output_sha256'] == results['after']['output_sha256']
        for metric in ['instructions', 'elapsed_seconds']:
            for sample in range(7):
                order = list(tools)
                if sample % 2:
                    order.reverse()
                for name in order:
                    output.unlink(missing_ok=True)
                    command = [str(tools[name]), *args]
                    if metric == 'instructions':
                        counters = directory/'perf.csv'
                        subprocess.run(['perf', 'stat', '--no-big-num', '-x', ',', '-o', str(counters),
                                        '-e', 'instructions:u', '--', *command],
                                       env=env, check=True, capture_output=True)
                        event = next(row for row in csv.reader(counters.read_text().splitlines())
                                     if len(row) > 4 and row[2] == 'instructions:u')
                        results[name][metric].append(int(event[0]))
                        results[name]['counter_running_percent'].append(float(event[4]))
                    else:
                        start = time.perf_counter()
                        subprocess.run(command, env=env, check=True)
                        results[name][metric].append(time.perf_counter()-start)
        for result in results.values():
            for metric in ['instructions', 'elapsed_seconds']:
                result['median_'+metric] = statistics.median(result[metric])
        report['cases'].append({'case': case, 'runtime_result': 112, 'results': results})
Path(__file__).with_suffix('.json').write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps(report, indent=2))
