import sys,subprocess,json,re,os
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
r=Path('/workspace/bench-cloud/startup-threads-2026-10-11');case=c.workloads()[0];env=c.bench_env.cold_link_environment();rows=[]
os.sched_setaffinity(0,{min(os.sched_getaffinity(0))});c.bench_host.assert_no_compilers()
for arm in ['before','after1']:
 out=c.OUT/'startup-trace';binary=Path('/tmp/bald-startup-cloud-20261011')/arm/'bald';trace=r/(arm+'-startup.strace');cmd=c.command(case,'bald',1,out);cmd[0]=str(binary)
 p=subprocess.run(['strace','-f','-o',str(trace),*cmd],cwd=case['cwd'],env=env,capture_output=True,timeout=30)
 assert p.returncode==0 and c.verify(case,out,env),(arm,p.stderr);out.unlink()
 text=trace.read_text();clones=len(re.findall(r'\bclone(?:3)?\(',text));rows.append(dict(arm=arm,thread_clone_syscalls=clones,verified=True))
assert rows[0]['thread_clone_syscalls']>0 and rows[1]['thread_clone_syscalls']==0,rows
(r/'startup-trace.json').write_text(json.dumps(rows,indent=2)+'\n');print(json.dumps(rows))
