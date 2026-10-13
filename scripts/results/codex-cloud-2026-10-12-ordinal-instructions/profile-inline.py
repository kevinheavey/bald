import sys,os,subprocess,re,json,statistics
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
r=Path(__file__).parent;env=c.bench_env.cold_link_environment();env['VALGRIND_LIB']='/workspace/tooling/valgrind/usr/libexec/valgrind';os.sched_setaffinity(0,{min(os.sched_getaffinity(0))});rows=[]
for name in ['archive-100-percent','custom-sections-12288']:
 case=next(x for x in c.workloads() if x['name']==name)
 for repeat in range(3):
  stem=f'{name}-inline-{repeat}';out=c.OUT/stem;cmd=c.command(case,'bald',1,out);cmd[0]='/workspace/bench-cloud/ordinals-inline-2026-10-12/frozen/after1/bald'
  with (r/(stem+'.stderr')).open('w') as err:
   subprocess.run(['/workspace/tooling/valgrind/usr/bin/valgrind','--tool=callgrind','--callgrind-out-file='+str(r/(stem+'.cg')),*cmd],cwd=case['cwd'],env=env,stdout=subprocess.DEVNULL,stderr=err,timeout=120,check=True)
  assert c.verify(case,out,env);out.unlink();n=int(re.search(r'^summary: (\d+)',(r/(stem+'.cg')).read_text(),re.M)[1]);rows.append(dict(case=name,repeat=repeat,instructions=n,verified=True));print(stem,n,flush=True)
(r/'inline-results.json').write_text(json.dumps(rows,indent=2)+'\n')
