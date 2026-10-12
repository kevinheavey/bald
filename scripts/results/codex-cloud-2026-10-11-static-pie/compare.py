import argparse,json,os,sys,subprocess
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud')
import run as campaign
p=argparse.ArgumentParser()
p.add_argument('--label',required=True)
p.add_argument('--isolated',action='store_true')
p.add_argument('--rounds',type=int,default=40)
p.add_argument('--cases',default='chain-9,chain-61,archive-01-percent,archive-100-percent')
p.add_argument('--threads',default='1')
p.add_argument('--after',default='/workspace/bald/target/release/bald')
a=p.parse_args()
root=Path('/workspace/bench-cloud/host-tuning')
allowed_cpus=sorted(os.sched_getaffinity(0))
os.sched_setaffinity(0,allowed_cpus[:4])
original_popen=subprocess.Popen
child_cpus=set(allowed_cpus[:4])
if a.isolated:
 os.sched_setaffinity(0,{allowed_cpus[0]})
 def isolated_popen(*args,**kwargs):
  process=original_popen(*args,**kwargs)
  if kwargs.get('process_group')==0:
   os.sched_setaffinity(process.pid,child_cpus)
  return process
 subprocess.Popen=isolated_popen
env=campaign.bench_env.cold_link_environment()
(root.parent/'search-fixture.txt').write_text('plain\ncloud marker\nlast\n')
linkers={'before':root/'bald-before','after':Path(a.after),'wild':campaign.LINKERS['wild'],'mold':campaign.LINKERS['mold']}
report=dict(label=a.label,rounds=a.rounds,isolated=a.isolated,allowed_cpus=allowed_cpus,binaries={k:{'path':str(v),'sha256':campaign.bench_manifest.sha256(v)} for k,v in linkers.items()},rows=[],samples=[])
for t in map(int,a.threads.split(',')):
 if a.isolated: child_cpus=set(allowed_cpus[1:2] if t==1 else allowed_cpus[1:5])
 for case in campaign.workloads():
  if case['name'] not in a.cases.split(','):continue
  values={arm:[] for arm in linkers}
  for i,order in enumerate(campaign.bench_stats.balanced_arm_orders(list(linkers),a.rounds,f"tuning:{case['name']}:{t}")):
   for arm in order:
    campaign.bench_host.assert_no_compilers()
    busy=campaign.bench_host.wait_for_quiet_host(timeout=10)
    if busy>1:raise RuntimeError(f'Host stayed busy: {busy}')
    out=campaign.OUT/f"tuning-{a.label}-{case['name']}-{t}-{i}-{arm}"
    cmd=campaign.command(case,'bald',t,out)
    cmd[0]=str(linkers[arm])
    wall,rc,drained,error=campaign.bench_exec.run(cmd,cwd=case['cwd'],environment=env)
    if rc or not drained or not campaign.verify(case,out,env):raise RuntimeError(f'{case["name"]}/{arm}: {rc} {error}')
    campaign.bench_exec.remove_output(str(out))
    values[arm].append(wall)
    report['samples'].append(dict(case=case['name'],threads=t,round=i,arm=arm,wall_ms=wall,verified=True,busy=busy))
  for rival in ['before','wild','mold']:
   ratio=campaign.bench_stats.paired_ratio(values['after'],values[rival])
   row=dict(case=case['name'],threads=t,rival=rival,ratio=ratio,verdict=campaign.bench_stats.verdict(ratio),medians={k:campaign.statistics.median(v) for k,v in values.items()})
   report['rows'].append(row)
   print(json.dumps(row),flush=True)
  (root/f'{a.label}.json').write_text(json.dumps(report,indent=2)+'\n')
report['status']='completed'
(root/f'{a.label}.json').write_text(json.dumps(report,indent=2)+'\n')
