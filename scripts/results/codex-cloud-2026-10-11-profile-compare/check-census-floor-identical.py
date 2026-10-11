import json,hashlib,sys,os,subprocess
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
os.sched_setaffinity(0,sorted(os.sched_getaffinity(0))[:4]);env=c.bench_env.cold_link_environment();c.bench_host.assert_no_compilers();c.bench_host.assert_output_space(c.OUT)
rows=[]
for case in c.workloads():
 for threads in [1,4]:
  out=c.OUT/'merge-memo-identical';hashes={}
  for arm,binary in [('before','/workspace/bench-cloud/followup-install-root/bin/bald'),('after','/workspace/bald/target/release/bald')]:
   cmd=c.command(case,'bald',threads,out);cmd[0]=binary
   result=subprocess.run(cmd,cwd=case['cwd'],env=env,capture_output=True)
   assert result.returncode==0 and c.verify(case,out,env),(case['name'],threads,arm,result.stderr)
   hashes[arm]=hashlib.sha256(out.read_bytes()).hexdigest();out.unlink()
  assert hashes['before']==hashes['after'],(case['name'],threads,hashes)
  rows.append(dict(case=case['name'],threads=threads,hashes=hashes,identical=True));print(case['name'],threads,'identical',flush=True)
Path('/workspace/bench-cloud/profile-2026-10-11/census-floor-identical.json').write_text(json.dumps({'checks':rows,'verified_links':56,'status':'passed'},indent=2)+'\n')
