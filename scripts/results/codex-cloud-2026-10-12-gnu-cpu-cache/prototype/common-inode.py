"""Controlled before/after diagnostic using exact ELF bytes in one backing inode.
All links remain fresh processes and outputs. Rewrites, hashing and quiet checks
are outside timing. This isolates source changes; it is not an installation benchmark.
"""
import argparse,hashlib,json,math,os,shutil,statistics,sys
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
p=argparse.ArgumentParser();p.add_argument('--label',required=True);p.add_argument('--calibration',action='store_true');p.add_argument('--cases',default='chain-9');p.add_argument('--blocks',type=int,default=128);p.add_argument('--rounds',type=int,default=64);p.add_argument('--threads',default='1');p.add_argument('--cpu-limit',type=int,default=1);p.add_argument('--dry-run',action='store_true');a=p.parse_args()
r=Path('/workspace/bench-cloud/cpu-startup-2026-10-11');snapshot=Path('/tmp/bald-cpu-cloud-20261011');active=Path('/tmp/bald-cpu-common-inode-20261012')
receipts=json.loads((r/'receipts.json').read_text());expected={(x['arm'],Path(x['path']).name):x['sha256'] for x in receipts['binaries']}
base=c.workloads();cases=list(base)
for case in base:
 if case['name'] in ['chain-9','chain-2000']:
  case=dict(case);case['name']+='-relative';case['args']=[str(Path(arg).relative_to(case['cwd'])) for arg in case['args']];cases.append(case)
cases=[case for case in cases if case['name'] in a.cases.split(',')];widths=list(map(int,a.threads.split(',')))
report=dict(status='running',arguments=vars(a),scope=__doc__,source_commit=receipts['source_commit'],baseline_source_commit=receipts['baseline_source_commit'],script_sha256=c.bench_manifest.sha256(Path(__file__)),samples=[],blocks=[],stages=[],rows=[])
json.dumps(report) # Validate metadata before collecting any observations.
if a.dry_run:print('Metadata serializes; cases',len(cases),'widths',widths);sys.exit()
os.sched_setaffinity(0,sorted(os.sched_getaffinity(0))[:a.cpu_limit]);env=c.bench_env.cold_link_environment();c.bench_host.assert_no_compilers();c.bench_host.assert_output_space(c.OUT)
active.mkdir(exist_ok=True)
for name in ['bald','bald-dynamic']:
 dest=active/name
 if not dest.exists():shutil.copy2(snapshot/'before'/name,dest)
initial_inodes={name:(active/name).stat().st_ino for name in ['bald','bald-dynamic']}
def cpu_stat():return {k:int(v) for k,v in (l.split() for l in Path('/sys/fs/cgroup/cpu.stat').read_text().splitlines())}
def save():(r/(a.label+'.json')).write_text(json.dumps(report,indent=2)+'\n')
def quiet():
 c.bench_host.assert_no_compilers();busy=c.bench_host.wait_for_quiet_host(timeout=10)
 if busy>1:raise RuntimeError('Host not quiet')
 return busy
def stage(arm):
 source_arm='before' if arm=='before' or a.calibration else 'after1';records=[]
 for name in ['bald','bald-dynamic']:
  source=snapshot/source_arm/name;dest=active/name;digest=hashlib.sha256()
  with source.open('rb') as src,dest.open('r+b') as dst:
   while chunk:=src.read(1<<20):
    digest.update(chunk);assert dst.write(chunk)==len(chunk)
   dst.truncate(src.tell())
  assert dest.stat().st_ino==initial_inodes[name]
  # Exact file identity, not padding or header rewriting.
  assert digest.hexdigest()==expected[source_arm,name]
  assert c.bench_manifest.sha256(dest)==expected[source_arm,name]
  records.append(dict(name=name,source=str(source),sha256=expected[source_arm,name],inode=dest.stat().st_ino,bytes=dest.stat().st_size))
 return records
orders=c.bench_stats.balanced_pair_orders(a.blocks,'common-inode:'+a.label)
for block,order in enumerate(orders):
 busy_start=quiet();start=cpu_stat();values={}
 for arm in (['before','after'] if order=='AB' else ['after','before']):
  records=stage(arm);busy=quiet();report['stages'].append(dict(block=block,arm=arm,busy_before_timing=busy,files=records))
  for threads in widths:
   for case in cases:
    values[arm,threads,case['name']]=[]
    for round_ in range(a.rounds):
     out=c.OUT/f'common-{a.label}-{block}-{round_}-{threads}-{case["name"]}-{arm}'
     cmd=c.command(case,'bald',threads,out);cmd[0]=str(active/'bald')
     wall,rc,drained,error=c.bench_exec.run(cmd,cwd=case['cwd'],environment=env)
     assert rc==0 and drained and c.verify(case,out,env),(arm,case['name'],threads,rc,error)
     c.bench_exec.remove_output(str(out));values[arm,threads,case['name']].append(wall)
     report['samples'].append(dict(block=block,round=round_,case=case['name'],threads=threads,arm=arm,wall_ms=wall,verified=True))
 end=cpu_stat();busy_end=quiet()
 if end['nr_throttled']!=start['nr_throttled']:
  report['status']='invalid-interference';report['invalid_block']=dict(block=block,start=start,end=end);save();raise RuntimeError('Quota throttling invalidates entire campaign')
 report['blocks'].append(dict(block=block,order=order,busy_start=busy_start,busy_end=busy_end,cpu_delta={k:end[k]-start[k] for k in end}))
 if (block+1)%8==0:save();print(a.label,'blocks',block+1,flush=True)
for threads in widths:
 for case in cases:
  logs=[]
  for block in range(a.blocks):
   group={(s['arm'],s['round']):s['wall_ms'] for s in report['samples'] if s['block']==block and s['case']==case['name'] and s['threads']==threads}
   logs.append(statistics.fmean(math.log(group['before',i]/group['after',i]) for i in range(a.rounds)))
  ratio=c.bench_stats.paired_ratio([1.0]*len(logs),[math.exp(v) for v in logs]);row=dict(case=case['name'],threads=threads,ratio=ratio,verdict=c.bench_stats.verdict(ratio),block_log_ratios=logs);report['rows'].append(row);print(row['case'],threads,ratio,row['verdict'],flush=True)
report['status']='completed';save()
