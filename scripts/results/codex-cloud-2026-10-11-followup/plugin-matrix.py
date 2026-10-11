"""Fresh-process plugin timings; compare the complete static handoff with a dynamic baseline."""
import argparse,json,math,os,statistics,struct,sys
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud')
import run as c
p=argparse.ArgumentParser();p.add_argument('--label',required=True);p.add_argument('--after',required=True)
p.add_argument('--before',default='/workspace/bench-cloud/host-tuning/bald-before')
p.add_argument('--blocks',type=int,default=16);p.add_argument('--rounds-per-block',type=int,default=16)
p.add_argument('--cpu-limit',type=int,default=4);p.add_argument('--dynamic')
a=p.parse_args();root=Path('/workspace/bench-cloud/host-tuning');fixtures=root/'lto-check'
os.sched_setaffinity(0,sorted(os.sched_getaffinity(0))[:a.cpu_limit]);env=c.bench_env.cold_link_environment()
tmp=root/(a.label+'-tmp');tmp.mkdir();env['TMPDIR']=str(tmp)
linkers={'before':Path(a.before),'after':Path(a.after)}
if a.dynamic:linkers['direct-dynamic']=Path(a.dynamic)
cases=[('gcc', ['-e','_start',str(fixtures/'start.o')]),
       ('llvmgold',['--plugin','/workspace/tooling/llvm/usr/lib/llvm-22/lib/LLVMgold.so','-e','_start',str(fixtures/'elf-llvm.bc')]),
       ('llvm-pe-full',['-shared','/nodefaultlib','--lto-library','/workspace/tooling/llvm/usr/lib/llvm-22/lib/libLTO.so.22.1',
                       '--lto-adapter','/workspace/bald/target/release/build/bald-lto-built-d5e9695296f27bf1/out/libbald-lto-22.so',str(fixtures/'answer-full.bc'),'/export:answer'])]
def verify(name,out):
 if name!='llvm-pe-full':return c.bench_exec.verify_output(str(out),42,env)
 data=out.read_bytes();pe=struct.unpack_from('<I',data,0x3c)[0]
 count=struct.unpack_from('<H',data,pe+6)[0];optional=struct.unpack_from('<H',data,pe+20)[0]
 for i in range(count):
  section=pe+24+optional+i*40
  if data[section:section+8].rstrip(b'\0')==b'.text':
   offset=struct.unpack_from('<I',data,section+20)[0];return data[offset:offset+6]==b'\xb8\x2a\0\0\0\xc3'
 return False
def cpu_stat():return {k:int(v) for k,v in (line.split() for line in Path('/sys/fs/cgroup/cpu.stat').read_text().splitlines())}
report=dict(arguments=vars(a),method='fresh no-fork links, balanced paired orders clustered by independent warm-CPU blocks',
            script_sha256=c.bench_manifest.sha256(Path(__file__)),disk=c.bench_host.assert_output_space(c.OUT),
            binaries={k:{'path':str(v),'sha256':c.bench_manifest.sha256(v)} for k,v in linkers.items()},rows=[],samples=[],blocks=[])
for threads in [1,4]:
 for name,args in cases:
  logs={arm:[] for arm in linkers if arm!='before'}
  for block in range(a.blocks):
   c.bench_host.assert_no_compilers();busy_start=c.bench_host.wait_for_quiet_host(timeout=10)
   if busy_start>1:raise RuntimeError('host busy before block')
   start=cpu_stat();values={k:[] for k in linkers}
   for i,order in enumerate(c.bench_stats.balanced_arm_orders(list(linkers),a.rounds_per_block,f'{a.label}:{name}:{threads}:{block}')):
    for arm in order:
     out=c.OUT/f'{a.label}-{name}-{threads}-{block}-{i}-{arm}'
     cmd=[str(linkers[arm]),'--no-fork',f'--threads={threads}',*args,'-o',str(out)]
     wall,rc,drained,error=c.bench_exec.run(cmd,cwd=str(fixtures),environment=env)
     if rc or not drained or not verify(name,out):raise RuntimeError(f'{name}/{arm}: {rc} {error}')
     c.bench_exec.remove_output(str(out))
     if list(tmp.iterdir()):raise RuntimeError('plugin temporaries leaked')
     values[arm].append(wall);report['samples'].append(dict(case=name,threads=threads,block=block,round=i,arm=arm,wall_ms=wall,verified=True))
   end=cpu_stat();c.bench_host.assert_no_compilers();busy_end=c.bench_host.wait_for_quiet_host(timeout=10)
   if busy_end>1 or end['nr_throttled']!=start['nr_throttled']:
    report['status']='invalid-interference';report['invalid_block']={'case':name,'threads':threads,'block':block,'busy_end':busy_end,'cpu_start':start,'cpu_end':end}
    (root/(a.label+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    raise RuntimeError('host interference or quota throttling: '+json.dumps(report['invalid_block']))
   for arm in logs:logs[arm].append(statistics.mean(math.log(b/a) for a,b in zip(values[arm],values['before'])))
   report['blocks'].append(dict(case=name,threads=threads,block=block,log_ratio={arm:xs[-1] for arm,xs in logs.items()},busy_start=busy_start,busy_end=busy_end,cpu_delta={k:end[k]-start[k] for k in end}))
  for arm,xs in logs.items():
   ratio=c.bench_stats.paired_ratio([1.0]*len(xs),[math.exp(x) for x in xs]);row=dict(case=name,threads=threads,candidate=arm,ratio=ratio,verdict=c.bench_stats.verdict(ratio))
   report['rows'].append(row);print(json.dumps(row),flush=True)
  (root/(a.label+'.json')).write_text(json.dumps(report,indent=2)+'\n')
report['status']='completed';(root/(a.label+'.json')).write_text(json.dumps(report,indent=2)+'\n');tmp.rmdir()
