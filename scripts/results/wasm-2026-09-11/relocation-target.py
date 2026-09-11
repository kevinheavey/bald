#!/usr/bin/env python3
"""Compare single target resolution per Wasm relocation."""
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
    'before': root/'target/dist/bald-wasm-borrowed-layout/bin/bald-wasm',
    'after': root/'target/dist/bald-wasm-relocation-target/bin/bald-wasm',
}
env = {**os.environ, 'RAYON_NUM_THREADS': '2', 'LC_ALL': 'C'}
report = {'samples': 7, 'threads': 2, 'scope': 'linker only, warm inputs, fresh output',
          'cpu_affinity': sorted(os.sched_getaffinity(0)), 'cases': []}
for case in ['sparse', 'dense', 'no_gc', 'dense_stripped', 'dense_compressed']:
    with tempfile.TemporaryDirectory(prefix='bald-wasm-live-') as tmp:
        directory = Path(tmp)
        objects = []
        depth = 1999 if case in ['dense', 'dense_stripped', 'dense_compressed'] else 8
        expected = 4 * depth * (depth + 1) // 2
        for unit in range(4):
            source = directory/f'{unit}.c'
            lines = []
            for i in range(2000):
                previous = f'f{unit}_{i-1}()' if i else '0'
                lines.append(f'int d{unit}_{i}={i}; __attribute__((noinline)) '
                             f'int f{unit}_{i}(void){{return d{unit}_{i}+{previous};}}')
            if unit == 0:
                lines.extend(f'extern int f{other}_{depth}(void);' for other in range(1, 4))
                lines.append('int result(void){return '+
                             '+'.join(f'f{other}_{depth}()' for other in range(4))+';}')
            source.write_text('\n'.join(lines))
            obj = source.with_suffix('.o')
            subprocess.run(['/usr/bin/clang-18', '--target=wasm32', '-O1',
                            '-ffunction-sections', '-fdata-sections',
                            '-c', str(source), '-o', str(obj)], check=True)
            objects.append(str(obj))
        output = directory/'program.wasm'
        args = ['--threads=2', '--no-entry', '--no-gc-sections' if case == 'no_gc' else '--gc-sections', '--export=result',
                '-O2', '-o', str(output), *objects]
        if case == 'dense_stripped':
            args.append('--strip-all')
        if case == 'dense_compressed':
            args.extend(['--strip-all', '--compress-relocations', '--emit-relocs'])
        results = {name: {'instructions': [], 'elapsed_seconds': [], 'counter_running_percent': [],
                         'binary_sha256': hashlib.sha256(tool.read_bytes()).hexdigest()}
                   for name, tool in tools.items()}
        for name, tool in tools.items():
            subprocess.run([str(tool), *args], env=env, check=True)
            results[name]['output_sha256'] = hashlib.sha256(output.read_bytes()).hexdigest()
            results[name]['output_bytes'] = output.stat().st_size
            subprocess.run(['node', '-e',
                'WebAssembly.instantiate(require("fs").readFileSync(process.argv[1]),{}).then(({instance})=>{if(instance.exports.result()!==Number(process.argv[2]))process.exit(1)}).catch(()=>process.exit(1))',
                str(output), str(expected)], check=True)
        assert results['before']['output_sha256'] == results['after']['output_sha256']
        for name, tool in tools.items():
            peak = directory/'rss.txt'
            subprocess.run(['/usr/bin/time', '-f', '%M', '-o', str(peak),
                            str(tool), *args], env=env, check=True)
            results[name]['max_rss_kib'] = int(peak.read_text())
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
        report['cases'].append({'case': case, 'runtime_result': expected, 'results': results})
Path(__file__).with_suffix('.json').write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps(report, indent=2))
