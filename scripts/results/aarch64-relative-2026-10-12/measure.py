#!/usr/bin/env python3
"""Fixed-count native paired timings and QEMU checks for AArch64 relative-field and conditional-branch repair."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import re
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
    report = dict(binary_sha256={arm:{name:sha(directory/name) for name in ['bald', 'bald-dynamic']} for arm,directory in bins.items()}, build_recipe='CARGO_TARGET_DIR=/tmp/bald-audit-target RUSTFLAGS=-Clink-arg=-Wl,-z,pack-relative-relocs cargo build --offline --release --locked -p bald (same target cache and recipe)', cpu_affinity=sorted(os.sched_getaffinity(0)), rounds=a.rounds, margin_percent=1, suite_alpha=.025, follow_up='Fresh fixed 4000 pairs with suite alpha .025 for inconclusive cells; no pooling or early stopping.', scope='Warm inputs, fresh output links, one worker, cache disabled, no fork; native host latency, QEMU runtime validation; not a universal no-overhead claim.', cases={})
    provider = a.work_dir/'provider.s'
    provider.write_text('.text\n.globl func\n.type func,@function\nfunc: mov w0,42\nret\n')
    provider_object = provider.with_suffix('.o')
    library = a.work_dir/'libprovider.so'
    run(['clang','-target','aarch64-linux-gnu','-c',provider,'-o',provider_object])
    run(['ld.lld','-m','aarch64linux','-shared','-soname',library.name,provider_object,'-o',library])
    workloads = [('static-tiny', 1), ('static-prel16', 32768), ('static-prel32', 32768), ('static-prel64', 32768), ('static-branches', 16384), ('pie-mixed', 8192), ('shared-mixed', 8192), ('dynamic-mixed', 8192), ('shared-calls', 16384), ('shared-hidden', 16384)]
    for name,count in workloads:
        src = a.work_dir/(name+'.s')
        obj = src.with_suffix('.o')
        source = '.text\n.globl _start\n_start: mov w0,0\ncmp w0,w0\n'
        if name.startswith('dynamic'):
            source += 'bl func\nmov w0,0\ncmp w0,w0\n'
        if name in ['shared-calls','shared-hidden']:
            source += 'bl func\n'*count
        elif not name.startswith('static-prel'):
            source += '.reloc .,R_AARCH64_CONDBR19,.+4\n.inst 0x54000000\n.reloc .,R_AARCH64_TSTBR14,.+4\n.inst 0x36000000\n'*count
        source += 'mov w0,0\nmov x8,93\nsvc 0\n'
        if name in ['shared-calls','shared-hidden']:
            source += '.globl func\n.type func,@function\nfunc:mov w0,42\nret\n'
            if name=='shared-hidden':
                source += '.hidden func\n'
        source += '.data\n'
        for bits,width,directive in [(16,2,'.hword'),(32,4,'.word'),(64,8,'.xword')]:
            if name.startswith('static-prel') and name!=f'static-prel{bits}':
                continue
            if name in ['static-branches','shared-calls']:
                continue
            if name=='shared-hidden':
                if bits==16:
                    continue
                source += f'.reloc .,R_AARCH64_PREL{bits},func\n{directive} 0\n'*count
            else:
                source += f'.reloc .,R_AARCH64_PREL{bits},.+{width}\n{directive} 0\n'*count
        src.write_text(source)
        run(['clang','-target','aarch64-linux-gnu','-c',src,'-o',obj])
        row = report['cases'][name] = dict(argv={}, output={}, instructions={arm:[] for arm in bins})
        mode = name.split('-')[0]
        for arm,directory in bins.items():
            out = a.work_dir/arm/(name+'.elf')
            out.parent.mkdir(parents=True,exist_ok=True)
            row['output'][arm] = str(out)
            flags = {'static':['-static'], 'pie':['-pie','--no-dynamic-linker'], 'shared':['-shared'], 'dynamic':['--no-pie','-rpath',str(a.work_dir),'--dynamic-linker=/lib/ld-linux-aarch64.so.1']}[mode]
            row['argv'][arm] = [str(directory/'bald'),'--no-fork','--threads=1',*flags,'-e','_start',str(obj),*([str(library)]if mode=='dynamic'else []),'-o',str(out)]
            out.unlink(missing_ok=True)
            run(row['argv'][arm])
            digest = sha(out)
            assert 'output_sha256'not in row or digest==row['output_sha256']
            row['output_sha256'] = digest
            if mode!='shared':
                r=run(['qemu-aarch64-static',*(['-L','/usr/aarch64-linux-gnu']if mode=='dynamic'else []),out])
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
        for _ in range(10):
            for arm in bins:
                invoke(row, arm)
        orders = bench_stats.balanced_pair_orders(a.rounds, f'aarch64-relative:{name}:{a.rounds}')
        samples = {arm:[] for arm in bins}
        for order in orders:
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
