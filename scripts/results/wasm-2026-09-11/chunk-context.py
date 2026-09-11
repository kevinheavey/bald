#!/usr/bin/env python3
"""Compare explicit chunk context for shared-library data relocations."""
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
    'before': root/'target/dist/bald-wasm-relocation-target/bin/bald-wasm',
    'after': root/'target/dist/bald-wasm-chunk-context/bin/bald-wasm',
}
env = {**os.environ, 'RAYON_NUM_THREADS': '2', 'LC_ALL': 'C'}
report = {'samples': 7, 'threads': 2, 'scope': 'linker only, warm inputs, fresh output',
          'cpu_affinity': sorted(os.sched_getaffinity(0)), 'cases': []}
for count in [64, 512, 2048]:
    case = f'shared_{count}_chunks_per_object'
    with tempfile.TemporaryDirectory(prefix='bald-wasm-live-') as tmp:
        directory = Path(tmp)
        objects = []
        expected = 336
        for unit in range(4):
            source = directory/f'{unit}.c'
            lines = ['static int value=42;']
            for i in range(count):
                lines.append(f'int *p{unit}_{i}[16]={{'+','.join(['&value']*16)+'};')
            lines.append(f'int result{unit}(void){{return *p{unit}_0[0]+*p{unit}_{count-1}[15];}}')
            if unit == 0:
                lines.extend(f'extern int result{other}(void);' for other in range(1,4))
                lines.append('int result(void){return result0()+result1()+result2()+result3();}')
            source.write_text('\n'.join(lines))
            obj = source.with_suffix('.o')
            subprocess.run(['/usr/bin/clang-18', '--target=wasm32', '-O1', '-fPIC',
                            '-fvisibility=hidden', '-ffunction-sections', '-fdata-sections',
                            '-c', str(source), '-o', str(obj)], check=True)
            objects.append(str(obj))
        output = directory/'program.wasm'
        args = ['--threads=2', '--shared', '--no-gc-sections', '--export=result',
                '-O2', '-o', str(output), *objects]
        results = {name: {'instructions': [], 'elapsed_seconds': [], 'counter_running_percent': [],
                         'binary_sha256': hashlib.sha256(tool.read_bytes()).hexdigest()}
                   for name, tool in tools.items()}
        for name, tool in tools.items():
            subprocess.run([str(tool), *args], env=env, check=True)
            results[name]['output_sha256'] = hashlib.sha256(output.read_bytes()).hexdigest()
            results[name]['output_bytes'] = output.stat().st_size
            subprocess.run(['node', '-e',
                "const fs=require('fs');const m=new WebAssembly.Module(fs.readFileSync(process.argv[1]));"
                "const memory=new WebAssembly.Memory({initial:32});"
                "const table=new WebAssembly.Table({initial:128,element:'anyfunc'});"
                "const e=new WebAssembly.Instance(m,{env:{memory,__indirect_function_table:table,"
                "__memory_base:4096,__table_base:0,__table_base32:0,"
                "__stack_pointer:new WebAssembly.Global({value:'i32',mutable:true},2000000)}}).exports;"
                "e.__wasm_apply_data_relocs?.();e.__wasm_call_ctors?.();"
                "if(e.result()!==Number(process.argv[2]))process.exit(1);",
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
