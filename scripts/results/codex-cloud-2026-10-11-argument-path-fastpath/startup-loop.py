import os,subprocess,sys
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
env=c.bench_env.cold_link_environment();case=c.workloads()[0];out=c.OUT/'arg-path-profile'
for i in range(512):
 cmd=c.command(case,'bald',1,out);cmd[0]=sys.argv[1]
 p=subprocess.run(cmd,cwd=case['cwd'],env=env,capture_output=True)
 assert p.returncode==0 and c.verify(case,out,env),(i,p.stderr)
 out.unlink()
