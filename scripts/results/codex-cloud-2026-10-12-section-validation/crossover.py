"""Source-only crossover: interleave links and reverse source assignment to backing files.
Each unit includes both assignments; source rewrites/hashes occur outside timing.
"""
import argparse,errno,hashlib,json,math,os,shutil,statistics,sys,time
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
p=argparse.ArgumentParser();p.add_argument('--label',required=True);p.add_argument('--calibration',action='store_true');p.add_argument('--units',type=int,default=128);p.add_argument('--rounds',type=int,default=32);p.add_argument('--cpu-limit',type=int,default=1);p.add_argument('--cases',default='chain-9');p.add_argument('--threads',default='1');p.add_argument('--dry-run',action='store_true');a=p.parse_args()
r=Path('/workspace/bench-cloud/section-validation-2026-10-12');snapshot=Path('/tmp/bald-section-validation-final-20261012');active=Path('/tmp/bald-section-validation-crossover-20261012')
receipts=json.loads((r/'receipts.json').read_text());expected={(x['arm'],Path(x['path']).name):x['sha256'] for x in receipts['binaries']}
base=c.workloads();cases=list(base)
for case in base:
 if case['name'] in ['chain-9','chain-2000']:
  case=dict(case);case['name']+='-relative';case['args']=[str(Path(arg).relative_to(case['cwd'])) for arg in case['args']];cases.append(case)
cases=[case for case in cases if case['name'] in a.cases.split(',')];widths=list(map(int,a.threads.split(',')))
report=dict(status='running',arguments=vars(a),scope=__doc__,source_commit=receipts['source_commit'],baseline_source_commit=receipts['baseline_source_commit'],script_sha256=c.bench_manifest.sha256(Path(__file__)),samples=[],epochs=[],stages=[],rows=[])
json.dumps(report)
if a.dry_run:print('Metadata serializes; cases',len(cases),'units',a.units);sys.exit()
os.sched_setaffinity(0,sorted(os.sched_getaffinity(0))[:a.cpu_limit]);env=c.bench_env.cold_link_environment();c.bench_host.assert_output_space(c.OUT)
active.mkdir(exist_ok=True)
for slot in [0,1]:
 d=active/f'slot{slot:02}';d.mkdir(exist_ok=True)
 if not (d/'bald').exists():shutil.copy2(snapshot/'before/bald',d/'bald')
inodes={slot:(active/f'slot{slot:02}'/'bald').stat().st_ino for slot in [0,1]}
def save():(r/(a.label+'.json')).write_text(json.dumps(report,indent=2)+'\n')
def cpu_stat():return {k:int(v) for k,v in (l.split() for l in Path('/sys/fs/cgroup/cpu.stat').read_text().splitlines())}
def quiet():
 c.bench_host.assert_no_compilers();busy=c.bench_host.wait_for_quiet_host(timeout=10)
 if busy>1:raise RuntimeError('Host not quiet')
 return busy
def stage(slot,arm):
 source_arm='before' if arm=='before' or a.calibration else 'after1';source=snapshot/source_arm/'bald';d=active/f'slot{slot:02}';dest=d/'bald';deadline=time.monotonic()+10
 while True:
  try:writer=dest.open('r+b');break
  except OSError as error:
   if error.errno!=errno.ETXTBSY or time.monotonic()>deadline:raise
   time.sleep(.001)
 with source.open('rb') as src,writer as dst:
  while chunk:=src.read(1<<20):assert dst.write(chunk)==len(chunk)
  dst.truncate(src.tell())
 assert dest.stat().st_ino==inodes[slot]
 assert c.bench_manifest.sha256(dest)==expected[source_arm,'bald']
 buddy=d/'bald-dynamic';temporary=d/'buddy-stage';temporary.unlink(missing_ok=True);os.link(snapshot/source_arm/'bald-dynamic',temporary);os.replace(temporary,buddy);temporary.unlink(missing_ok=True)
 return dict(slot=slot,arm=arm,source=str(source),path=str(dest),sha256=expected[source_arm,'bald'],inode=inodes[slot])
unit_orders=c.bench_stats.balanced_pair_orders(a.units,'crossover-assignment:'+a.label)
try:
 for unit,assignment_order in enumerate(unit_orders):
  for epoch,reverse in enumerate([0,1] if assignment_order=='AB' else [1,0]):
   slots={'before':reverse,'after':1-reverse};busy_start=quiet();start=cpu_stat()
   for arm in ['before','after']:report['stages'].append(dict(unit=unit,epoch=epoch,**stage(slots[arm],arm)))
   quiet()
   for threads in widths:
    for case in cases:
     for round_,order in enumerate(c.bench_stats.balanced_arm_orders(['before','after'],a.rounds,f'crossover:{a.label}:{unit}:{epoch}:{threads}:{case["name"]}')):
      for arm in order:
       out=c.OUT/f'cross-{a.label}-{unit}-{epoch}-{round_}-{threads}-{case["name"]}-{arm}'
       cmd=c.command(case,'bald',threads,out);cmd[0]=str(active/f'slot{slots[arm]:02}'/'bald');wall,rc,drained,error=c.bench_exec.run(cmd,cwd=case['cwd'],environment=env)
       assert rc==0 and drained and c.verify(case,out,env),(unit,epoch,arm,case['name'],threads,rc,error)
       c.bench_exec.remove_output(str(out));report['samples'].append(dict(unit=unit,epoch=epoch,slot=slots[arm],round=round_,case=case['name'],threads=threads,arm=arm,wall_ms=wall,verified=True))
   end=cpu_stat();busy_end=quiet()
   if end['nr_throttled']!=start['nr_throttled']:
    report['status']='invalid-interference';report['invalid_epoch']=dict(unit=unit,epoch=epoch,start=start,end=end);raise RuntimeError('Quota throttling invalidates campaign')
   report['epochs'].append(dict(unit=unit,epoch=epoch,assignment=slots,busy_start=busy_start,busy_end=busy_end,cpu_delta={k:end[k]-start[k] for k in end}))
  if (unit+1)%8==0:save();print(a.label,'units',unit+1,flush=True)
 for threads in widths:
  for case in cases:
   values={(s['unit'],s['epoch'],s['round'],s['arm']):s['wall_ms'] for s in report['samples'] if s['case']==case['name'] and s['threads']==threads}
   logs=[statistics.fmean(math.log(values[u,e,i,'before']/values[u,e,i,'after']) for e in [0,1] for i in range(a.rounds)) for u in range(a.units)]
   ratio=c.bench_stats.paired_ratio([1.0]*len(logs),[math.exp(v) for v in logs]);row=dict(case=case['name'],threads=threads,ratio=ratio,verdict=c.bench_stats.verdict(ratio),unit_log_ratios=logs);report['rows'].append(row);print(case['name'],threads,ratio,row['verdict'],flush=True)
 report['status']='completed';save()
except BaseException as error:
 if report['status']=='running':report['status']='failed'
 report['error']=repr(error);save();raise
