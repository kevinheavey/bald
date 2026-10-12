"""Verified fresh-process links for diagnostic sampling, never benchmark input."""
import json,os,subprocess,sys
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
arm,case_name,threads,repeats=sys.argv[1:];os.sched_setaffinity(0,sorted(os.sched_getaffinity(0))[:2]);env=c.bench_env.cold_link_environment();case=next(x for x in c.workloads() if x['name']==case_name)
binary=Path('/tmp/bald-merged-final-20261012')/({'bald':'after1','wild':'wild00'}[arm])/arm
for i in range(int(repeats)):
 out=c.OUT/f'merged-profile-{arm}-{case_name}-{threads}-{i}';cmd=c.command(case,'bald',int(threads),out);cmd[0]=str(binary)
 result=subprocess.run(cmd,cwd=case['cwd'],env=env,capture_output=True)
 if result.returncode or not c.verify(case,out,env):raise RuntimeError((cmd,result.returncode,result.stderr.decode(errors='replace')))
 c.bench_exec.remove_output(str(out))
print(json.dumps(dict(arm=arm,case=case_name,threads=int(threads),verified_links=int(repeats),binary=str(binary))))
