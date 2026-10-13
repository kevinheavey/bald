"""Independent-copy dense archive diagnostic; all predeclared samples retained."""
import hashlib,json,os,shutil,sys
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
r=Path(__file__).parent;plan=json.loads((r/'plan.json').read_text());receipts=json.loads((r/'receipts.json').read_text())
source={x['arm']:x for x in receipts['binaries'] if Path(x['path']).name=='bald'}
sources={'before':source['before'],'after':source['after1'],'control':source['before']};arms=list(sources)
cpus=sorted(os.sched_getaffinity(0));assert len(cpus)>=2
os.sched_setaffinity(0,cpus[:2]);env=c.bench_env.cold_link_environment();cases=[x for x in c.workloads() if x['name'] in plan['cases']];space=c.bench_host.assert_output_space(c.OUT)
root=Path('/tmp/bald-pack-order-artifacts-20261013');assert not root.exists();root.mkdir()
report=dict(status='running',plan=plan,script_sha256=c.bench_manifest.sha256(Path(__file__)),affinity=cpus[:2],disk=space,preparations=[],samples=[],blocks=[])
def save():(r/'results.json').write_text(json.dumps(report,indent=2)+'\n')
def cpu_stat():return {k:int(v) for k,v in (line.split() for line in Path('/sys/fs/cgroup/cpu.stat').read_text().splitlines())}
def quiet():
 c.bench_host.assert_no_compilers();busy=c.bench_host.wait_for_quiet_host(timeout=10)
 if busy>1:raise RuntimeError('Host not quiet')
 return busy
prep_orders=c.bench_stats.balanced_arm_orders(arms,48,'pack-order-preparation')
affinity_orders=c.bench_stats.balanced_pair_orders(48,'pack-order-case-order')
quiet();campaign_start=cpu_stat();report['campaign_start']=campaign_start
try:
 for replica in range(48):
  os.sched_setaffinity(0,cpus[:2]);batch=root/f'replica-{replica:02}';batch.mkdir();paths={}
  for arm in prep_orders[replica]:
   receipt=sources[arm];src=Path(receipt['path']);dst=batch/arm/'bald';dst.parent.mkdir()
   assert c.bench_manifest.sha256(src)==receipt['sha256'];shutil.copy2(src,dst);assert c.bench_manifest.sha256(dst)==receipt['sha256']
   buddy=src.with_name('bald-dynamic');dest_buddy=dst.with_name('bald-dynamic');(shutil.copy2 if arm=='after' else os.link)(buddy,dest_buddy);assert c.bench_manifest.sha256(dest_buddy)==c.bench_manifest.sha256(buddy);paths[arm]=dst
   report['preparations'].append(dict(replica=replica,arm=arm,path=str(dst),source=str(src),sha256=receipt['sha256'],inode=dst.stat().st_ino,order=list(prep_orders[replica]),method='ordinary independent copy'))
  for block in range(4):
   order=list(cases) if affinity_orders[replica]=='AB' else list(reversed(cases))
   if block%2:order.reverse()
   for case in order:
    name=case['name']
    os.sched_setaffinity(0,cpus[:2]);busy_start=quiet();start=cpu_stat()
    for round_,arm_order in enumerate(c.bench_stats.balanced_arm_orders(arms,24,f'dense:{replica}:{block}:{name}')):
     for position,arm in enumerate(arm_order):
      out=c.OUT/f'dense-artifact-{replica}-{block}-{name}-{round_}-{arm}'
      cmd=c.command(case,'bald',1,out);cmd[0]=str(paths[arm]);wall,rc,drained,error=c.bench_exec.run(cmd,cwd=case['cwd'],environment=env)
      assert rc==0 and drained and c.verify(case,out,env),(replica,block,name,arm,rc,error)
      c.bench_exec.remove_output(out);report['samples'].append(dict(replica=replica,block=block,case=name,round=round_,position=position,arm=arm,wall_ms=wall,verified=True))
    end=cpu_stat();busy_end=quiet()
    if end['nr_throttled']!=start['nr_throttled']:
     report['status']='invalid-interference';report['invalid_block']=dict(replica=replica,block=block,case=name,start=start,end=end);raise RuntimeError('Quota throttling invalidates cohort')
    report['blocks'].append(dict(replica=replica,block=block,case=name,busy_start=busy_start,busy_end=busy_end,cpu_delta={k:end[k]-start[k] for k in end}))
  end=cpu_stat()
  if end['nr_throttled']!=campaign_start['nr_throttled']:
   report['status']='invalid-interference';report['invalid_campaign']=dict(start=campaign_start,end=end);raise RuntimeError('Preparation/inter-block quota throttling invalidates cohort')
  save();print('completed preparations',replica+1,flush=True);shutil.rmtree(batch)
 report['campaign_end']=cpu_stat();assert report['campaign_end']['nr_throttled']==campaign_start['nr_throttled'];report['status']='completed';save()
except BaseException as error:
 if report['status']=='running':report['status']='failed'
 report['error']=repr(error);save();raise
