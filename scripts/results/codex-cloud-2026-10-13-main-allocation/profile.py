"""Fixed paired Callgrind diagnosis; not native latency qualification."""
import os,sys,json,subprocess,re,hashlib
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
r=Path(__file__).parent;receipts=json.loads((r/'diagnostic-receipts.json').read_text());bins={z['arm']:Path(z['path']) for z in receipts['binaries'] if Path(z['path']).name=='bald'}
os.sched_setaffinity(0,{min(os.sched_getaffinity(0))});env=c.bench_env.cold_link_environment();env['VALGRIND_LIB']='/workspace/tooling/valgrind/usr/libexec/valgrind'
report=dict(scope=__doc__,samples=[],receipts=receipts)
for name in ['archive-100-percent','chain-201','chain-9','shared-library-400']:
 case=next(x for x in c.workloads() if x['name']==name)
 for repeat in range(3):
  for arm in (list(bins) if repeat%2==0 else list(reversed(bins))):
   stem=f'{name}-{arm}-{repeat}';out=c.OUT/stem;cmd=c.command(case,'bald',1,out);cmd[0]=str(bins[arm])
   with (r/(stem+'.stderr')).open('w') as err:
    subprocess.run(['/workspace/tooling/valgrind/usr/bin/valgrind','--tool=callgrind','--callgrind-out-file='+str(r/(stem+'.cg')),*cmd],cwd=case['cwd'],env=env,stdout=subprocess.DEVNULL,stderr=err,timeout=120,check=True)
   assert c.verify(case,out,env);out.unlink();n=int(re.search(r'^summary: (\d+)',(r/(stem+'.cg')).read_text(),re.M)[1]);report['samples'].append(dict(case=name,arm=arm,repeat=repeat,instructions=n,verified=True));print(stem,n,flush=True)
   (r/'profile-results.json').write_text(json.dumps(report,indent=2)+'\n')
