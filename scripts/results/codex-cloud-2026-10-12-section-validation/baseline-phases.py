import json,os,re,statistics,subprocess,sys
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
r=Path(__file__).parent;os.sched_setaffinity(0,sorted(os.sched_getaffinity(0))[:2]);env=c.bench_env.cold_link_environment();rows=[]
for case in c.workloads():
 if case['name'] not in ['chain-9','chain-201','archive-100-percent','custom-sections-12288']:continue
 for i in range(16):
  out=c.OUT/f'section-validation-phases-{case["name"]}-{i}';cmd=c.command(case,'bald',1,out);cmd[0]='/tmp/bald-section-validation-final-20261012/before/bald';cmd.append('--stats');p=subprocess.run(cmd,cwd=case['cwd'],env=env,capture_output=True,text=True);assert p.returncode==0 and c.verify(case,out,env),(cmd,p.stderr);c.bench_exec.remove_output(str(out));phases={name:float(ms) for name,ms in re.findall(r'bald:\s+([\w-]+):\s+([\d.]+) ms',p.stderr)};assert phases,p.stderr;rows.append(dict(case=case['name'],repeat=i,phases=phases,stderr=p.stderr,verified=True))
summary={}
for name in sorted({x['case'] for x in rows}):
 selected=[x for x in rows if x['case']==name];summary[name]={phase:statistics.median(x['phases'][phase] for x in selected) for phase in selected[0]['phases']}
(r/'baseline-phases.json').write_text(json.dumps(dict(status='completed',source_commit='9e9d31ad1',performance_claim=False,scope='Diagnostic internal phase clocks, 16 runs per case; not a controlled gain comparison and excludes pre-main libc work',rows=rows,median_phase_ms=summary),indent=2)+'\n');print(summary)
