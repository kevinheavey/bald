#!/usr/bin/env python3
"""Fixed-count native paired timings and QEMU checks for canonical PC-relative imported addresses."""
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
p.add_argument('--tool-root', type=Path, required=True)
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
    targets=[('i386','i386','mov $1,%eax\nxor %ebx,%ebx\nint $0x80\n',None),
      ('arm','armv7-unknown-linux-gnueabihf','.syntax unified\n.arm\nmov r0,#0\nmov r7,#1\nsvc 0\n',None),
      ('la32','loongarch32','ori $a0,$zero,0\nori $a7,$zero,93\nsyscall 0\n',None),
      ('la64','loongarch64','ori $a0,$zero,0\nori $a7,$zero,93\nsyscall 0\n',None),
      ('s390','s390x','lghi %r2,0\nlghi %r1,1\nsvc 0\n',None),
      ('ppc32','powerpc','li 3,0\nli 0,1\nsc\n',None),
      ('sparc','sparc64','mov 0,%o0\nmov 1,%g1\nta 0x6d\n',None),
      ('m68k','m68k','moveq #0,%d1\nmoveq #1,%d0\ntrap #0\n','m68k'),
      ('sh4','sh4','mov #1,r3\nmov #0,r4\ntrapa #16\nnop\nnop\nnop\nnop\nnop\n','sh4')]
    tool_env=env.copy();tool_env['LD_LIBRARY_PATH']=str(a.tool_root/'usr/lib/x86_64-linux-gnu')
    def assemble(target,tool,src,obj):
        if tool:
            r=subprocess.run([str(a.tool_root/f'usr/bin/{tool}-linux-gnu-as'),*(['--isa=sh4']if tool=='sh4'else []),str(src),'-o',str(obj)],env=tool_env,capture_output=True,text=True)
        else:
            r=subprocess.run(['clang',f'--target={target}'if '-linux-'in target else f'--target={target}-linux-gnu','-c',str(src),'-o',str(obj)],env=env,capture_output=True,text=True)
        assert r.returncode==0,r.stderr
    for tag,target,start_code,tool in targets:
      provider=a.work_dir/f'{tag}-provider.s';provider.write_text('.data\n.globl data\n.type data,%object\n.size data,4\ndata:.long 42\n'if tag=='arm'else '.data\n.globl data\n.type data,@object\n.size data,4\ndata:.long 42\n')
      provider_object=provider.with_suffix('.o');assemble(target,tool,provider,provider_object)
      library=a.work_dir/f'lib{tag}.so'
      linker=str(a.tool_root/f'usr/bin/{tool}-linux-gnu-ld')if tool else 'ld.lld'
      r=subprocess.run([linker,'-shared','-soname',library.name,str(provider_object),'-o',str(library)],env=tool_env if tool else env,capture_output=True,text=True)
      assert r.returncode==0,r.stderr
      for kind,count in [('static-dense',16384),('dynamic-dense',16384),('dynamic-tiny',1)]:
        name=f'{tag}-{kind}';src=a.work_dir/(name+'.s');obj=src.with_suffix('.o')
        field='.reloc .,R_LARCH_32_PCREL,data\n.long 0\n'if tag in ['la32','la64']else '.long data-.\n'
        src.write_text('.text\n.globl _start\n_start:\n'+start_code+'.section .rodata\n'+field*count+(''if kind.startswith('dynamic')else '.data\n.globl data\ndata:.long 42\n'))
        assemble(target,tool,src,obj)
        row=report['cases'][name]=dict(argv={},output={},instructions={arm:[]for arm in bins})
        for arm,directory in bins.items():
            out=a.work_dir/arm/(name+'.elf');out.parent.mkdir(parents=True,exist_ok=True);row['output'][arm]=str(out)
            flags=['-pie','--no-dynamic-linker']if kind.startswith('dynamic')else ['-static']
            row['argv'][arm]=[str(directory/'bald'),'--no-fork','--threads=1',*flags,'-e','_start',str(obj),*([str(library)]if kind.startswith('dynamic')else []),'-o',str(out)]
            out.unlink(missing_ok=True);run(row['argv'][arm]);digest=sha(out)
            assert 'output_sha256'not in row or digest==row['output_sha256'],name
            row['output_sha256']=digest
            if kind.startswith('dynamic'):
                relocs=run(['readelf','-rW',out]).stdout
                assert '_COPY' in relocs,(name,arm,relocs)
        for repeat in range(3):
            for arm in (list(bins)if repeat%2==0 else list(reversed(bins))):
                log=a.work_dir/f'{name}-{arm}-{repeat}.cg';Path(row['output'][arm]).unlink(missing_ok=True)
                run(['valgrind','--tool=callgrind',f'--callgrind-out-file={log}',*row['argv'][arm]])
                assert sha(Path(row['output'][arm]))==row['output_sha256']
                row['instructions'][arm].append(int(re.search(r'^summary: (\d+)',log.read_text(),re.M)[1]))
        row['instruction_delta_percent']=100*(statistics.median(row['instructions']['cand'])/statistics.median(row['instructions']['base'])-1)
        print(name,'instruction delta',row['instruction_delta_percent'],flush=True);save()
    report['input_sha256'] = {path.name:sha(path) for path in a.work_dir.glob('*.o')}
    save()
else:
    report = json.loads(a.output.read_text())
    assert report['binary_sha256'] == {arm:{name:sha(directory/name) for name in ['bald', 'bald-dynamic']} for arm,directory in bins.items()}
    report['rounds'] = a.rounds
    report['load_start'] = os.getloadavg()
    for name,row in report['cases'].items():
        orders = bench_stats.balanced_pair_orders(a.rounds, f'pcrel-canonical:{name}:{a.rounds}')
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
