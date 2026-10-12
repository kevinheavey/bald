#!/usr/bin/env python3
"""Fixed-count native paired timings and QEMU checks for s390x signed long displacement repair."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'scripts'))
import bench_env
import bench_exec
import bench_stats

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('baseline', type=Path)
p.add_argument('candidate', type=Path)
p.add_argument('--work-dir', type=Path, required=True)
p.add_argument('--output', type=Path, required=True)
p.add_argument('--phase', choices=['profile', 'timing'], required=True)
p.add_argument('--rounds', type=int, default=3000)
p.add_argument('--cpu', type=int, default=0)
a = p.parse_args()
os.sched_setaffinity(0, {a.cpu})
a.work_dir.mkdir(parents=True, exist_ok=True)
env = bench_env.cold_link_environment()
env['RAYON_NUM_THREADS'] = '1'
bins = dict(base=a.baseline.resolve(), cand=a.candidate.resolve())
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def save():
    a.output.write_text(json.dumps(report, indent=2)+'\n')
def run(command):
    return subprocess.run(list(map(str, command)), env=env, capture_output=True, text=True, check=True, timeout=120)
def invoke(row, arm):
    Path(row['output'][arm]).unlink(missing_ok=True)
    ms, code, drained, error = bench_exec.run(row['argv'][arm], cwd=a.work_dir, environment=env)
    assert code == 0 and drained, error
    assert sha(Path(row['output'][arm])) == row['output_sha256'], error
    return ms
if a.phase == 'profile':
    report = dict(binary_sha256={arm:{name:sha(directory/name) for name in ['bald', 'bald-dynamic']} for arm,directory in bins.items()}, build_recipe='CARGO_TARGET_DIR=/tmp/bald-audit-target RUSTFLAGS=-Clink-arg=-Wl,-z,pack-relative-relocs cargo build --offline --release --locked -p bald (same target cache and recipe)', cpu_affinity=sorted(os.sched_getaffinity(0)), rounds=a.rounds, margin_percent=1, suite_alpha=.025, follow_up='Fresh fixed 4000 pairs with suite alpha .025 for inconclusive cells; no pooling or early stopping.', scope='Warm inputs, fresh output links, five independently copied release pairs per 2000 pairs, one worker, cache disabled, no fork; native host latency, QEMU runtime validation; not a universal no-overhead claim.', cases={})
    workloads = [('static-tiny', 1), ('static-absolute', 32768), ('static-got', 32768), ('static-gotplt', 32768), ('static-tls', 32768), ('pie-mixed', 8192), ('shared-mixed', 8192)]
    types = {'absolute':'R_390_20', 'got':'R_390_GOT20', 'gotplt':'R_390_GOTPLT20', 'tls':'R_390_TLS_GOTIE20'}
    for name,count in workloads:
        src = a.work_dir/(name+'.s')
        obj = src.with_suffix('.o')
        source = '.text\n.globl _start\n_start: lghi %r2,0\nlghi %r1,1\nsvc 0\n'
        forms = list(types) if name.endswith('mixed') else [name.split('-')[1] if name != 'static-tiny' else 'absolute']
        for form in forms:
            symbol = '0' if form == 'absolute' else 'tls' if form == 'tls' else 'data'
            source += f'.reloc .+2,{types[form]},{symbol}\n.byte 0xe3,0x10,0xc0,0,0,0x04\n'*count
        source += '.data\n.globl data\n.hidden data\n.type data,@object\n.size data,8\ndata:.quad 42\n.section .tdata,"awT",@progbits\n.globl tls\n.hidden tls\n.type tls,@tls_object\n.size tls,8\ntls:.quad 42\n'
        src.write_text(source)
        run(['clang','--target=s390x-linux-gnu','-c',src,'-o',obj])
        row = report['cases'][name] = dict(argv={}, output={}, instructions={arm:[] for arm in bins})
        mode = name.split('-')[0]
        for arm,directory in bins.items():
            out = a.work_dir/arm/(name+'.elf')
            out.parent.mkdir(parents=True,exist_ok=True)
            row['output'][arm] = str(out)
            flags = {'static':['-static'], 'pie':['-pie','--no-dynamic-linker'], 'shared':['-shared']}[mode]
            row['argv'][arm] = [str(directory/'bald'),'--no-fork','--threads=1',*flags,'-e','_start',str(obj),'-o',str(out)]
            out.unlink(missing_ok=True)
            run(row['argv'][arm])
            digest = sha(out)
            assert 'output_sha256'not in row or digest==row['output_sha256']
            row['output_sha256'] = digest
            if mode!='shared':
                r=run(['qemu-s390x-static',out])
                assert not r.stdout and not r.stderr,(name,r)
        for repeat in range(3):
            for arm in (list(bins) if repeat%2==0 else list(reversed(bins))):
                log = a.work_dir/f'{name}-{arm}-{repeat}.cg'
                Path(row['output'][arm]).unlink(missing_ok=True)
                run(['valgrind','--tool=callgrind',f'--callgrind-out-file={log}',*row['argv'][arm]])
                assert sha(Path(row['output'][arm]))==row['output_sha256']
                row['instructions'][arm].append(int(re.search(r'^summary: (\d+)',log.read_text(),re.M)[1]))
        row['instruction_delta_percent']=100*(statistics.median(row['instructions']['cand'])/statistics.median(row['instructions']['base'])-1)
        print(name,'instruction delta',row['instruction_delta_percent'],flush=True)
        save()
    report['input_sha256'] = {path.name:sha(path) for path in a.work_dir.glob('*.o')}
    save()
else:
    report = json.loads(a.output.read_text())
    assert report['binary_sha256'] == {arm:{name:sha(directory/name) for name in ['bald', 'bald-dynamic']} for arm,directory in bins.items()}
    report['rounds'] = a.rounds
    report['load_start'] = os.getloadavg()
    for name,row in report['cases'].items():
        orders = bench_stats.balanced_pair_orders(a.rounds, f's390x-displacements:{name}:{a.rounds}')
        samples = {arm:[] for arm in bins}
        row['copy_blocks'] = []
        for pair,order in enumerate(orders):
            if pair % 400 == 0:
                copies = {}
                for arm,directory in bins.items():
                    clone = a.work_dir/'copies'/name/str(pair//400)/arm
                    clone.mkdir(parents=True,exist_ok=True)
                    for binary in ['bald','bald-dynamic']:
                        shutil.copyfile(directory/binary, clone/binary)
                        (clone/binary).chmod(0o755)
                        assert sha(clone/binary) == report['binary_sha256'][arm][binary]
                    row['argv'][arm][0] = str(clone/'bald')
                    copies[arm] = str(clone)
                row['copy_blocks'].append(dict(start_pair=pair, directories=copies))
                for _ in range(10):
                    for arm in bins:
                        invoke(row,arm)
            for letter in order:
                arm = 'base' if letter == 'A' else 'cand'
                samples[arm].append(invoke(row, arm))
        logs = bench_stats.paired_log_ratios(samples['base'], samples['cand'])
        se = statistics.stdev(logs)/math.sqrt(len(logs))
        row.update(samples_ms=samples, pair_orders=orders, candidate_over_baseline_95ci=bench_stats.paired_ratio(samples['base'],samples['cand']), noninferiority_p_1_percent=bench_stats.t_cdf((statistics.mean(logs)-math.log(1.01))/se, len(logs)-1))
        print(name, row['candidate_over_baseline_95ci'], flush=True)
        save()
    names = list(report['cases'])
    cleared = bench_stats.holm([report['cases'][name]['noninferiority_p_1_percent'] for name in names], alpha=.025)
    report['noninferiority'] = dict(cleared=[name for name,ok in zip(names,cleared) if ok], inconclusive=[name for name,ok in zip(names,cleared) if not ok])
    report['load_end'] = os.getloadavg()
    save()
