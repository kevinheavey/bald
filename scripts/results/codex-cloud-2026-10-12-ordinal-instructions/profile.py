"""Instruction diagnosis, not latency qualification. Fixed 3 repetitions, two cases."""
import json,os,re,subprocess,sys,hashlib
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
r=Path(__file__).parent
bins={'baseline':Path('/tmp/bald-name-ordinals-final-20261012/before/bald'),'ordinal':Path('/tmp/bald-name-ordinals-final-20261012/after1/bald'),'compact':Path('/workspace/bench-cloud/ordinals-hot-order-2026-10-12/frozen/after1/bald')}
env=c.bench_env.cold_link_environment();env['VALGRIND_LIB']='/workspace/tooling/valgrind/usr/libexec/valgrind'
os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
report={'scope':__doc__,'binary_sha256':{a:hashlib.sha256(p.read_bytes()).hexdigest() for a,p in bins.items()},'samples':[]}
for name in ['archive-100-percent','custom-sections-12288']:
 case=next(x for x in c.workloads() if x['name']==name)
 for repeat in range(3):
  arms=list(bins);arms=arms[repeat:]+arms[:repeat]
  for arm in arms:
   stem=f'{name}-{arm}-{repeat}';out=c.OUT/stem;cmd=c.command(case,'bald',1,out);cmd[0]=str(bins[arm])
   with (r/(stem+'.stderr')).open('w') as err:
    p=subprocess.run(['/workspace/tooling/valgrind/usr/bin/valgrind','--tool=callgrind','--callgrind-out-file='+str(r/(stem+'.cg')),*cmd],cwd=case['cwd'],env=env,stdout=subprocess.DEVNULL,stderr=err,timeout=120)
   assert p.returncode==0 and c.verify(case,out,env),(stem,p.returncode)
   instructions=int(re.search(r'^summary: (\d+)',(r/(stem+'.cg')).read_text(),re.M)[1])
   report['samples'].append(dict(case=name,arm=arm,repeat=repeat,instructions=instructions,verified=True))
   out.unlink();(r/'results.json').write_text(json.dumps(report,indent=2)+'\n');print(stem,instructions,flush=True)
