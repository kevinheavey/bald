"""Fresh-process diagnostic with paired observations clustered by measurement block.
No outlier removal, persistent processes, output reuse, or altered exec boundary.
"""
import argparse,json,math,os,statistics,sys
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud')
import run as c
p=argparse.ArgumentParser()
p.add_argument('--label',required=True)
p.add_argument('--after',required=True)
p.add_argument('--before',default='/workspace/bench-cloud/host-tuning/bald-before')
p.add_argument('--cases',default='chain-9')
p.add_argument('--blocks',type=int,default=32)
p.add_argument('--rounds-per-block',type=int,default=32)
p.add_argument('--calibration',action='store_true')
p.add_argument('--threads',default='1')
p.add_argument('--two-arm','--no-references',dest='two_arm',action='store_true')
p.add_argument('--original')
p.add_argument('--cpu-limit',type=int,default=3)
a=p.parse_args()
original_workloads = c.workloads
def with_relative_controls():
 cases=original_workloads()
 for case in list(cases):
  if case['name'] in ['chain-9','chain-2000']:
   relative=dict(case)
   relative['name']+='-relative'
   relative['args']=[str(Path(arg).relative_to(case['cwd'])) for arg in case['args']]
   cases.append(relative)
 return cases
original_control_workloads = with_relative_controls
def controls():
 cases=original_control_workloads()
 cases.append(dict(name='version',cwd='/workspace/bald',args=[],kind='version',expected=0))
 return cases
c.workloads=controls
original_command=c.command
original_verify=c.verify
def command(case,arm,threads,out):
 if case['kind']=='version':return [str(c.LINKERS[arm]),'--version']
 return original_command(case,arm,threads,out)
def verify(case,out,env):
 if case['kind']=='version':return True
 return original_verify(case,out,env)
c.command=command
c.verify=verify

root=Path('/workspace/bench-cloud/args-paths-2026-10-11')
os.sched_setaffinity(0,sorted(os.sched_getaffinity(0))[:a.cpu_limit])
env=c.bench_env.cold_link_environment()
linkers={'before':Path(a.before),'after':Path(a.after)}
if a.original:linkers['original']=Path(a.original)
if not (a.calibration or a.two_arm):linkers.update(wild=c.LINKERS['wild'],mold=c.LINKERS['mold'])
def cpu_stat():
 return {k:int(v) for k,v in (line.split() for line in Path('/sys/fs/cgroup/cpu.stat').read_text().splitlines())}
c.bench_host.assert_output_space(c.OUT)
report=dict(affinity=sorted(os.sched_getaffinity(0)),method='paired log ratios averaged within independent measurement blocks',timing='unchanged bench_exec ready/go, each link a fresh process and output',quiet='before and after every block; no idle sleep between individual links',arguments=vars(a),script_sha256=c.bench_manifest.sha256(Path(__file__)),binaries={k:{'path':str(v),'sha256':c.bench_manifest.sha256(v)} for k,v in linkers.items()},rows=[],samples=[],blocks=[])
for threads in map(int,a.threads.split(',')):
 for case in c.workloads():
  if case['name'] not in a.cases.split(','):continue
  block_logs={arm:[] for arm in linkers if arm!='after'}
  for block in range(a.blocks):
   c.bench_host.assert_no_compilers()
   busy_start=c.bench_host.wait_for_quiet_host(timeout=10)
   if busy_start>1:raise RuntimeError('Host not quiet before block')
   start=cpu_stat();values={arm:[] for arm in linkers}
   for i,order in enumerate(c.bench_stats.balanced_arm_orders(list(linkers),a.rounds_per_block,f'blocked:{a.label}:{case["name"]}:{threads}:{block}')):
    for arm in order:
     out=c.OUT/f'blocked-{a.label}-{case["name"]}-{block}-{i}-{arm}'
     cmd=c.command(case,'bald',threads,out);cmd[0]=str(linkers[arm])
     wall,rc,drained,error=c.bench_exec.run(cmd,cwd=case['cwd'],environment=env)
     if rc or not drained or not c.verify(case,out,env):raise RuntimeError(f'{case["name"]}/{arm}: {rc} {error}')
     c.bench_exec.remove_output(str(out));values[arm].append(wall)
     report['samples'].append(dict(case=case['name'],threads=threads,block=block,round=i,arm=arm,wall_ms=wall,verified=True))
   end=cpu_stat();c.bench_host.assert_no_compilers()
   busy_end=c.bench_host.wait_for_quiet_host(timeout=10)
   if busy_end>1 or end['nr_throttled']!=start['nr_throttled']:
    report['status']='invalid-interference';report['invalid_block']=dict(case=case['name'],threads=threads,block=block,busy_end=busy_end,cpu_start=start,cpu_end=end)
    (root/(a.label+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    raise RuntimeError('Host interference or quota throttling invalidates campaign: '+json.dumps(report['invalid_block']))
   for arm in block_logs:block_logs[arm].append(statistics.mean(math.log(b/a) for a,b in zip(values['after'],values[arm])))
   report['blocks'].append(dict(case=case['name'],threads=threads,block=block,busy_start=busy_start,busy_end=busy_end,cpu_delta={k:end[k]-start[k] for k in end}))
   if (block+1)%8==0:
    print(json.dumps(dict(progress=case['name'],blocks=block+1)),flush=True)
    (root/(a.label+'.json')).write_text(json.dumps(report,indent=2)+'\n')
  for arm,logs in block_logs.items():
   ratio=c.bench_stats.paired_ratio([1.0]*len(logs),[math.exp(x) for x in logs])
   row=dict(case=case['name'],threads=threads,rival=arm,ratio=ratio,verdict=c.bench_stats.verdict(ratio))
   report['rows'].append(row);print(json.dumps(row),flush=True)
  (root/(a.label+'.json')).write_text(json.dumps(report,indent=2)+'\n')
report['status']='completed'
(root/(a.label+'.json')).write_text(json.dumps(report,indent=2)+'\n')
