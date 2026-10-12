import sys,os,json,time,subprocess
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud')
import run as c
arm,case_name,threads,repeats=sys.argv[1:]
os.sched_setaffinity(0,sorted(os.sched_getaffinity(0))[:4])
env=c.bench_env.cold_link_environment();case=next(x for x in c.workloads() if x['name']==case_name)
binary={'bald':Path('/workspace/bench-cloud/followup-install-root/bin/bald'),'wild':c.LINKERS['wild']}[arm]
for i in range(int(repeats)):
 out=c.OUT/f'profile-{arm}-{case_name}-{threads}-{i}'
 cmd=c.command(case,arm,int(threads),out);cmd[0]=str(binary)
 result=subprocess.run(cmd,cwd=case['cwd'],env=env,capture_output=True)
 if result.returncode or not c.verify(case,out,env):raise RuntimeError((cmd,result.returncode,result.stderr.decode(errors='replace')))
 c.bench_exec.remove_output(str(out))
print(json.dumps({'arm':arm,'case':case_name,'threads':int(threads),'verified_links':int(repeats)}))
