"""Fixed 120 rounds, 2 matched main images, 4 cases; native CPU diagnosis, not qualification."""
from pathlib import Path
import sys,os,json,subprocess,hashlib,tempfile,time
sys.path.insert(0,'/workspace/bench-cloud');import run as c
r=Path(__file__).parent
bins={arm:Path('/tmp/bald-main-allocation-diagnostic')/arm/'bald' for arm in ['before','after1']}
cpus=sorted(os.sched_getaffinity(0));os.sched_setaffinity(0,cpus[:2]);env=c.bench_env.cold_link_environment()
report=dict(scope=__doc__,affinity=cpus[:2],binaries={a:dict(path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest())for a,p in bins.items()},samples=[])
def cpu():return {k:int(v)for k,v in (z.split()for z in Path('/sys/fs/cgroup/cpu.stat').read_text().splitlines())}
assert not (r/'native-diagnostic.json').exists();c.bench_host.assert_no_compilers();assert c.bench_host.wait_for_quiet_host(timeout=10)<=1;start=cpu();report['cpu_start']=start
cases=[next(x for x in c.workloads()if x['name']==name)for name in ['archive-100-percent','chain-201','chain-9','shared-library-400']]
orders=c.bench_stats.balanced_arm_orders(list(bins),120,'native-profile')
for repeat in range(120):
 for case in (cases if repeat%2==0 else list(reversed(cases))):
  for arm in orders[repeat]:
   out=c.OUT/f'native-profile-{repeat}-{case["name"]}-{arm}';cmd=c.command(case,'bald',1,out);cmd[0]=str(bins[arm]);beg=time.perf_counter_ns()
   with tempfile.TemporaryFile() as error:
    p=subprocess.Popen(cmd,cwd=case['cwd'],env=env,stdin=subprocess.DEVNULL,stdout=subprocess.DEVNULL,stderr=error,process_group=0)
    _,status,usage=os.wait4(p.pid,0);p.returncode=os.waitstatus_to_exitcode(status)
    assert p.returncode==0 and c.bench_exec.wait_for_process_group(p.pid)and c.verify(case,out,env),(arm,case,p.returncode)
   out.unlink();report['samples'].append(dict(round=repeat,case=case['name'],arm=arm,pid=p.pid,user_ms=usage.ru_utime*1000,system_ms=usage.ru_stime*1000,minor_faults=usage.ru_minflt,major_faults=usage.ru_majflt,voluntary_switches=usage.ru_nvcsw,involuntary_switches=usage.ru_nivcsw,verified=True))
 if repeat%12==11:print('completed rounds',repeat+1,flush=True)
end=cpu();report['cpu_end']=end;report['cpu_delta']={k:end[k]-start[k]for k in end};report['status']='completed'if end['nr_throttled']==start['nr_throttled']else'invalid-interference';(r/'native-diagnostic.json').write_text(json.dumps(report,indent=2)+'\n');assert report['status']=='completed',report['cpu_delta']
