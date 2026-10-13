"""Untimed whole corpus differential execution and byte identity."""
from pathlib import Path
import sys,os,json,subprocess,hashlib
sys.path.insert(0,'/workspace/bench-cloud');import run as c
r=Path(__file__).parent;env=c.bench_env.cold_link_environment();bins={'before':'/tmp/bald-main-allocation-correctness-before/bald','after1':'/workspace/bald/target/release/bald'};rows=[]
os.sched_setaffinity(0,sorted(os.sched_getaffinity(0))[:2])
for case in c.workloads():
 for threads in [1,4]:
  hashes=[]
  for arm,image in bins.items():
   out=c.OUT/f'allocation-correctness-{case["name"]}-{threads}-{arm}';cmd=c.command(case,'bald',threads,out);cmd[0]=image
   p=subprocess.run(cmd,cwd=case['cwd'],env=env,capture_output=True,timeout=120);assert p.returncode==0and c.verify(case,out,env),(case['name'],arm,p.returncode,p.stderr[-1000:])
   h=hashlib.sha256(out.read_bytes()).hexdigest();hashes.append(h);rows.append(dict(case=case['name'],threads=threads,arm=arm,sha256=h,verified=True));c.bench_exec.remove_output(out)
  assert len(set(hashes))==1,(case['name'],threads,hashes)
  print(case['name'],threads,'byte identical',flush=True);(r/'corpus-correctness.json').write_text(json.dumps(rows,indent=2)+'\n')
print(len(rows),'verified links; all pairs byte identical')
