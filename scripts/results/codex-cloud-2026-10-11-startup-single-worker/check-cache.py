"""Functional cache smoke; a subreaper drains forked descendants without PID-1 zombies."""
from pathlib import Path
import sys,json,hashlib,ctypes,os,signal,subprocess
sys.path.insert(0,'/workspace/bench-cloud');import run as c
r=Path('/workspace/bench-cloud/startup-threads-2026-10-11');env=c.bench_env.cold_link_environment();rows=[]
libc=ctypes.CDLL(None,use_errno=True);libc.prctl.argtypes=[ctypes.c_int,ctypes.c_ulong,ctypes.c_ulong,ctypes.c_ulong,ctypes.c_ulong]
assert libc.prctl(36,1,0,0,0)==0,ctypes.get_errno()
def timeout(signum,frame):raise TimeoutError('functional child did not complete')
signal.signal(signal.SIGALRM,timeout)
for case in c.workloads():
 if case['name'] not in ['chain-9','chain-61']:continue
 for fork in [False,True]:
  for arm in ['before','after1']:
   out=c.OUT/f'startup-cache-{case["name"]}-{fork}-{arm}';c.bench_exec.remove_output(str(out));cache=Path(str(out)+'.bald-cache');env['BALD_CACHE']=str(cache)
   cmd=c.command(case,'bald',1,out);cmd[0]=str(Path('/tmp/bald-startup-cloud-20261011')/arm/'bald')
   if fork:cmd.remove('--no-fork')
   hashes=[]
   for pass_ in range(3):
    signal.alarm(30);result=subprocess.run(cmd,cwd=case['cwd'],env=env,capture_output=True,timeout=30)
    descendants=[]
    while True:
     try:
      pid,status=os.waitpid(-1,0);assert os.waitstatus_to_exitcode(status)==0,(pid,status);descendants.append(pid)
     except ChildProcessError:break
    signal.alarm(0)
    assert result.returncode==0 and c.verify(case,out,env),(case['name'],fork,arm,pass_,result.stderr)
    hashes.append(hashlib.sha256(out.read_bytes()).hexdigest())
   assert len(set(hashes))==1 and cache.exists(),(case['name'],fork,arm,hashes)
   rows.append(dict(case=case['name'],fork=fork,arm=arm,verified_links=3,identical_repeats=True,cache_written=True,descendants_reaped=True));c.bench_exec.remove_output(str(out))
(r/'cache-smoke.json').write_text(json.dumps(dict(status='passed',rows=rows,verified_links=24,note='Functional only. Initial benchmark-group-drain attempt failed on the unchanged baseline because PID 1 retained an orphan zombie. This checker adopts and reaps children; benchmark timer unchanged.'),indent=2)+'\n')
print('24 cache-enabled links passed with and without fork; all descendants reaped')
