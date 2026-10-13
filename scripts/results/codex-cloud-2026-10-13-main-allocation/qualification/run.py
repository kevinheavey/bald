"""Independent-copy dense archive diagnostic; all predeclared samples retained."""
import gzip,hashlib,json,os,shutil,sys
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
r=Path(__file__).parent;plan=json.loads((r/'plan.json').read_text());receipts=json.loads((r/'receipts.json').read_text())
source={x['arm']:x for x in receipts['binaries'] if Path(x['path']).name=='bald.gz'}
sources={'before':source['before'],'after':source['after1'],'control':source['before']};arms=list(sources)
cpus=sorted(os.sched_getaffinity(0));assert len(cpus)>=2
os.sched_setaffinity(0,cpus[:2]);env=c.bench_env.cold_link_environment();base=c.workloads();cases=list(base)
for case in base:
 if case['name'] in ['chain-9','chain-2000']:
  case=dict(case);case['name']+='-relative';case['args']=[str(Path(arg).relative_to(case['cwd'])) for arg in case['args']];cases.append(case)
cases=[x for x in cases if not plan['cases'] or x['name'] in plan['cases']];cells=[dict(case=x,threads=t) for t in plan['threads'] for x in cases];space=c.bench_host.assert_output_space(c.OUT)
root=Path('/tmp/bald-main-allocation-artifacts-20261013-'+plan['stage']);assert not root.exists();root.mkdir()
report=dict(status='running',plan=plan,script_sha256=c.bench_manifest.sha256(Path(__file__)),affinity=cpus[:2],disk=space,preparations=[],samples=[],blocks=[])
def save():(r/'results.json').write_text(json.dumps(report,indent=2)+'\n')
def cpu_stat():return {k:int(v) for k,v in (line.split() for line in Path('/sys/fs/cgroup/cpu.stat').read_text().splitlines())}
def quiet():
 c.bench_host.assert_no_compilers();busy=c.bench_host.wait_for_quiet_host(timeout=10)
 if busy>1:raise RuntimeError('Host not quiet')
 return busy
prep_orders=c.bench_stats.balanced_arm_orders(arms,plan['replicas'],'allocation-preparation:'+plan['stage'])
affinity_orders=c.bench_stats.balanced_pair_orders(plan['replicas'],'allocation-case-order:'+plan['stage'])
quiet();campaign_start=cpu_stat();report['campaign_start']=campaign_start
def expand(receipt,dest):
 src=Path(receipt['path']);assert c.bench_manifest.sha256(src)==receipt['compressed_sha256']
 with gzip.open(src,'rb') as f,dest.open('wb') as g:shutil.copyfileobj(f,g)
 dest.chmod(receipt['mode']);assert c.bench_manifest.sha256(dest)==receipt['sha256']
try:
 buddies={}
 for source_arm in ['before','after1']:
  receipt=next(x for x in receipts['binaries'] if x['arm']==source_arm and Path(x['path']).name=='bald-dynamic.gz')
  buddies[source_arm]=root/(source_arm+'-buddy');expand(receipt,buddies[source_arm])
 for replica in range(plan['replicas']):
  os.sched_setaffinity(0,cpus[:2]);batch=root/f'replica-{replica:02}';batch.mkdir();paths={}
  for arm in prep_orders[replica]:
   receipt=sources[arm];src=Path(receipt['path']);dst=batch/arm/'bald';dst.parent.mkdir()
   expand(receipt,dst)
   buddy=buddies['after1' if arm=='after' else 'before'];dest_buddy=dst.with_name('bald-dynamic');os.link(buddy,dest_buddy);paths[arm]=dst
   report['preparations'].append(dict(replica=replica,arm=arm,path=str(dst),source=str(src),sha256=receipt['sha256'],inode=dst.stat().st_ino,order=list(prep_orders[replica]),method='ordinary independent file, lossless verified expansion before timing'))
  for block in range(plan['blocks']):
   order=list(cells) if affinity_orders[replica]=='AB' else list(reversed(cells))
   if block%2:order.reverse()
   for cell in order:
    case=cell['case'];threads=cell['threads']
    name=case['name'];key=f'{name}:{threads}'
    os.sched_setaffinity(0,cpus[:2]);busy_start=quiet();start=cpu_stat()
    for round_,arm_order in enumerate(c.bench_stats.balanced_arm_orders(arms,plan['rounds'],f'dense:{replica}:{block}:{key}')):
     for position,arm in enumerate(arm_order):
      out=c.OUT/f'dense-artifact-{replica}-{block}-{key}-{round_}-{arm}'
      cmd=c.command(case,'bald',threads,out);cmd[0]=str(paths[arm]);wall,rc,drained,error=c.bench_exec.run(cmd,cwd=case['cwd'],environment=env)
      assert rc==0 and drained and c.verify(case,out,env),(replica,block,name,arm,rc,error)
      c.bench_exec.remove_output(out);report['samples'].append(dict(replica=replica,block=block,case=name,threads=threads,round=round_,position=position,arm=arm,wall_ms=wall,verified=True))
    end=cpu_stat();busy_end=quiet()
    if end['nr_throttled']!=start['nr_throttled']:
     report['status']='invalid-interference';report['invalid_block']=dict(replica=replica,block=block,case=name,threads=threads,start=start,end=end);raise RuntimeError('Quota throttling invalidates cohort')
    report['blocks'].append(dict(replica=replica,block=block,case=name,threads=threads,busy_start=busy_start,busy_end=busy_end,cpu_delta={k:end[k]-start[k] for k in end}))
  end=cpu_stat()
  if end['nr_throttled']!=campaign_start['nr_throttled']:
   report['status']='invalid-interference';report['invalid_campaign']=dict(start=campaign_start,end=end);raise RuntimeError('Preparation/inter-block quota throttling invalidates cohort')
  save();print('completed preparations',replica+1,flush=True);shutil.rmtree(batch)
 report['campaign_end']=cpu_stat();assert report['campaign_end']['nr_throttled']==campaign_start['nr_throttled'];report['status']='completed';save();shutil.rmtree(root)
except BaseException as error:
 if report['status']=='running':report['status']='failed'
 report['error']=repr(error);save();raise
