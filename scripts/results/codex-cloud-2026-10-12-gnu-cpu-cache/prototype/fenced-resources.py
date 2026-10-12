"""Diagnostic only: identical binaries, fixed output path, ready/go plus child rusage."""
import argparse,errno,json,math,os,resource,statistics,sys,time
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
p=argparse.ArgumentParser();p.add_argument('--label',default='copy-resources');p.add_argument('--hardlink',action='store_true');a=p.parse_args()
r=Path('/workspace/bench-cloud/cpu-startup-2026-10-11');env=c.bench_env.cold_link_environment();case=c.workloads()[0];out=c.OUT/'cpu-copy-resource-diagnostic'
linkers={'old':'/tmp/bald-startup-cloud-20261011/after1/bald','primary':'/tmp/bald-cpu-cloud-20261011/before/bald','copy00':'/tmp/bald-cpu-replicas-20261011/copy00/before/bald','copy01':'/tmp/bald-cpu-replicas-20261011/copy01/before/bald'}
if a.hardlink:linkers['hardlink']='/tmp/bald-cpu-replicas-20261011/copy02/before/bald'
original=sorted(os.sched_getaffinity(0));samples=[]
rounds=40 if a.hardlink else 32
keys=['ru_utime','ru_stime','ru_minflt','ru_majflt','ru_nvcsw','ru_nivcsw','ru_inblock','ru_oublock']
def image_fence(path):
 start=time.monotonic_ns();deadline=time.monotonic()+10
 while True:
  try:
   fd=os.open(path,os.O_WRONLY|os.O_CLOEXEC);os.close(fd);return time.monotonic_ns()-start
  except OSError as error:
   if error.errno!=errno.ETXTBSY or time.monotonic()>deadline:raise
   time.sleep(.0001)
for cpus in [1,2]:
 os.sched_setaffinity(0,original[:cpus])
 for block in range(8):
  c.bench_host.assert_no_compilers();c.bench_host.wait_for_quiet_host(timeout=10)
  for round_,order in enumerate(c.bench_stats.balanced_arm_orders(list(linkers),rounds,f'copy-resources:{cpus}:{block}')):
   for arm in order:
    cmd=c.command(case,'bald',1,out);cmd[0]=linkers[arm]
    before=resource.getrusage(resource.RUSAGE_CHILDREN)
    wall,rc,drained,error=c.bench_exec.run(cmd,cwd=case['cwd'],environment=env)
    after=resource.getrusage(resource.RUSAGE_CHILDREN)
    fence_ns=image_fence(linkers[arm])
    assert rc==0 and drained and c.verify(case,out,env),(arm,rc,error)
    c.bench_exec.remove_output(str(out))
    samples.append(dict(cpus=cpus,block=block,round=round_,arm=arm,wall_ms=wall,verified=True,fence_ns=fence_ns,usage={k:getattr(after,k)-getattr(before,k) for k in keys}))
report=dict(binaries={arm:{'path':path,'inode':os.stat(path).st_ino} for arm,path in linkers.items()},status='completed',scope='Resource diagnostic; identical executable contents and fixed output pathname; rusage includes launcher initialization outside the timer',samples=samples)
(r/(a.label+'.json')).write_text(json.dumps(report,indent=2)+'\n')
for cpus in [1,2]:
 for arm in linkers:
  group=[s for s in samples if s['cpus']==cpus and s['arm']==arm]
  print(cpus,arm,'wall',round(statistics.median(s['wall_ms'] for s in group),4),'usage',{k:round(statistics.median(s['usage'][k] for s in group),6) for k in keys})
