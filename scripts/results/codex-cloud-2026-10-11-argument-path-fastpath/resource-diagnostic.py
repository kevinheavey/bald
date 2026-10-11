"""Unscored fresh-child resource counters; subprocess boundary differs from benchmark."""
import os,resource,sys,subprocess,json,statistics,time
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
r=Path('/workspace/bench-cloud/args-paths-2026-10-11')
os.sched_setaffinity(0,{min(os.sched_getaffinity(0))});c.bench_host.assert_no_compilers()
env=c.bench_env.cold_link_environment();case=c.workloads()[0];rows=[]
for round_,order in enumerate(c.bench_stats.balanced_arm_orders(['before','after'],256,'arg-paths-resources')):
 for arm in order:
  out=c.OUT/'arg-path-resources';cmd=c.command(case,'bald',1,out)
  cmd[0]=str(r/'baseline/bald') if arm=='before' else '/workspace/bald/target/release/bald'
  a=resource.getrusage(resource.RUSAGE_CHILDREN);start=time.monotonic_ns()
  p=subprocess.run(cmd,cwd=case['cwd'],env=env,capture_output=True)
  wall=(time.monotonic_ns()-start)/1e6;b=resource.getrusage(resource.RUSAGE_CHILDREN)
  assert p.returncode==0 and c.verify(case,out,env);out.unlink()
  rows.append(dict(arm=arm,round=round_,wall_ms=wall,user_ms=(b.ru_utime-a.ru_utime)*1000,system_ms=(b.ru_stime-a.ru_stime)*1000,minflt=b.ru_minflt-a.ru_minflt,majflt=b.ru_majflt-a.ru_majflt,nvcsw=b.ru_nvcsw-a.ru_nvcsw,nivcsw=b.ru_nivcsw-a.ru_nivcsw))
report=dict(note='Unscored subprocess resource diagnostic. Final retained source, equally copied executable preparation. Only link child counters are captured before verification.',samples=rows,medians={arm:{k:statistics.median(x[k] for x in rows if x['arm']==arm) for k in ['wall_ms','user_ms','system_ms','minflt','majflt','nvcsw','nivcsw']} for arm in ['before','after']})
(r/'normalized-resources.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report['medians'],indent=2))
