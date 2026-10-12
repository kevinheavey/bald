"""Account child user/system CPU outside the wall-time scorecard; verify each link."""
import sys,os,resource,subprocess,json,statistics
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
os.sched_setaffinity(0,sorted(os.sched_getaffinity(0))[:4]);env=c.bench_env.cold_link_environment();rows=[]
for name in ['ripgrep-debug','ripgrep-release','chain-2000']:
 case=next(x for x in c.workloads() if x['name']==name)
 for threads in [1,4]:
  samples={arm:[] for arm in ['bald','wild']}
  for iteration in range(8):
   for arm in (['bald','wild'] if iteration%2==0 else ['wild','bald']):
    out=c.OUT/f'cpu-account-{arm}';cmd=c.command(case,arm,threads,out)
    if arm=='bald':cmd[0]='/workspace/bench-cloud/followup-install-root/bin/bald'
    before=resource.getrusage(resource.RUSAGE_CHILDREN)
    result=subprocess.run(cmd,cwd=case['cwd'],env=env,capture_output=True)
    after=resource.getrusage(resource.RUSAGE_CHILDREN)
    assert result.returncode==0 and c.verify(case,out,env),(name,arm,result.stderr)
    samples[arm].append(dict(user_ms=(after.ru_utime-before.ru_utime)*1000,system_ms=(after.ru_stime-before.ru_stime)*1000,minor_faults=after.ru_minflt-before.ru_minflt,major_faults=after.ru_majflt-before.ru_majflt,voluntary_switches=after.ru_nvcsw-before.ru_nvcsw,involuntary_switches=after.ru_nivcsw-before.ru_nivcsw,output_bytes=out.stat().st_size));out.unlink()
  row={'case':name,'threads':threads,'samples':samples,'medians':{arm:{k:statistics.median(x[k] for x in xs) for k in xs[0]} for arm,xs in samples.items()}};rows.append(row);print(json.dumps({k:row[k] for k in ['case','threads','medians']}),flush=True)
Path('/workspace/bench-cloud/profile-2026-10-11/cpu-accounting.json').write_text(json.dumps({'method':__doc__,'affinity':sorted(os.sched_getaffinity(0)),'verified_links':96,'rows':rows,'qualification':'CPU accounting diagnostic, no elapsed-time claim or cgroup-interference qualification'},indent=2)+'\n')
