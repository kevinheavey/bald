"""Ordinary-copy comparison clustered by independent artifact preparation.
No selection of fast copies. Preparation positions and execution orders balanced.
"""
import argparse,hashlib,json,math,os,shutil,statistics,sys
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
p=argparse.ArgumentParser();p.add_argument('--label',default='reference-relative');p.add_argument('--replicas',type=int,default=20);p.add_argument('--blocks',type=int,default=1);p.add_argument('--rounds',type=int,default=10);p.add_argument('--cpu-limit',type=int,default=2);p.add_argument('--dry-run',action='store_true');a=p.parse_args()
r=Path('/workspace/bench-cloud/merged-main-2026-10-12');receipts=json.loads((r/'receipts.json').read_text());sources={x['arm']:x for x in receipts['binaries'] if Path(x['path']).name in ['bald','wild','mold']};sources['control']=sources['before'];sources['after']=sources['after1'];sources['wild']=sources['wild00'];sources['mold']=sources['mold00']
arm_dirs={'before':'before','after':'after1','control':'ctrl00','wild':'wild00','mold':'mold00'};arms=list(arm_dirs)
report=dict(status='running',arguments=vars(a),scope=__doc__,source_commit=receipts['source_commit'],baseline_source_commit=receipts['baseline_source_commit'],script_sha256=c.bench_manifest.sha256(Path(__file__)),preparations=[],samples=[],blocks=[])
assert set(arm_dirs)<=set(sources)
json.dumps(report)
if a.dry_run:print('Metadata serializes; planned links',a.replicas*a.blocks*a.rounds*len(arms));sys.exit()
os.sched_setaffinity(0,sorted(os.sched_getaffinity(0))[:a.cpu_limit]);env=c.bench_env.cold_link_environment();cases=[dict(c.workloads()[0])];cases[0]['name']='chain-9-relative';cases[0]['args']=[str(Path(x).relative_to(cases[0]['cwd'])) for x in cases[0]['args']];c.bench_host.assert_output_space(c.OUT)
root=Path('/tmp/bald-merged-reference-relative-20261012');assert not root.exists();root.mkdir();report['affinity']=sorted(os.sched_getaffinity(0))
prep_orders=c.bench_stats.balanced_arm_orders(arms,a.replicas,'artifact-preparation:'+a.label)
def save():(r/(a.label+'.json')).write_text(json.dumps(report,indent=2)+'\n')
def cpu_stat():return {k:int(v) for k,v in (l.split() for l in Path('/sys/fs/cgroup/cpu.stat').read_text().splitlines())}
def quiet():
 c.bench_host.assert_no_compilers();busy=c.bench_host.wait_for_quiet_host(timeout=10)
 if busy>1:raise RuntimeError('Host not quiet')
 return busy
try:
 for batch_start in range(0,a.replicas,5):
  batch=root/f'batch-{batch_start:02}';batch.mkdir();paths={}
  # Prepare whole balanced batches before collecting timings. Untimed buddies
  # are hardlinks to their frozen matching source; every timed image is copied.
  for replica in range(batch_start,min(batch_start+5,a.replicas)):
   d=batch/f'replica-{replica:02}';d.mkdir();paths[replica]={}
   for arm in prep_orders[replica]:
    receipt=sources[arm];source=Path(receipt['path']);dest=d/arm_dirs[arm]/source.name;dest.parent.mkdir()
    assert c.bench_manifest.sha256(source)==receipt['sha256'];shutil.copy2(source,dest);assert c.bench_manifest.sha256(dest)==receipt['sha256']
    if arm in ['before','after','control']:os.link(source.with_name('bald-dynamic'),dest.with_name('bald-dynamic'))
    paths[replica][arm]=dest
    report['preparations'].append(dict(replica=replica,arm=arm,preparation_order=list(prep_orders[replica]),path=str(dest),source=str(source),sha256=receipt['sha256'],inode=dest.stat().st_ino,bytes=dest.stat().st_size,method='ordinary independent copy; no relinking, padding, stripping or modification'))
  for replica in range(batch_start,min(batch_start+5,a.replicas)):
   for block in range(a.blocks):
    busy_start=quiet();start=cpu_stat()
    for threads in [4]:
     for case in cases:
      for round_,order in enumerate(c.bench_stats.balanced_arm_orders(arms,a.rounds,f'artifact:{a.label}:{replica}:{block}:{threads}:{case["name"]}')):
       for arm in order:
        out=c.OUT/f'artifact-{a.label}-{replica}-{block}-{round_}-{threads}-{case["name"]}-{arm}'
        cmd=c.command(case,'bald',threads,out);cmd[0]=str(paths[replica][arm]);wall,rc,drained,error=c.bench_exec.run(cmd,cwd=case['cwd'],environment=env)
        assert rc==0 and drained and c.verify(case,out,env),(replica,block,arm,rc,error)
        c.bench_exec.remove_output(str(out));report['samples'].append(dict(replica=replica,block=block,round=round_,case=case['name'],threads=threads,arm=arm,wall_ms=wall,verified=True))
    end=cpu_stat();busy_end=quiet()
    if end['nr_throttled']!=start['nr_throttled']:
     report['status']='invalid-interference';report['invalid_block']=dict(replica=replica,block=block,start=start,end=end);raise RuntimeError('Quota throttling invalidates campaign')
    report['blocks'].append(dict(replica=replica,block=block,busy_start=busy_start,busy_end=busy_end,cpu_delta={k:end[k]-start[k] for k in end}))
   save();print(a.label,'completed replicas',replica+1,flush=True)
  # Only this script's generated copies are removed, after their full raw
  # observations and receipts are persisted. No sample or input is removed.
  shutil.rmtree(batch)
 report['status']='completed';save()
except BaseException as error:
 if report['status']=='running':report['status']='failed'
 report['error']=str(error);save();raise
