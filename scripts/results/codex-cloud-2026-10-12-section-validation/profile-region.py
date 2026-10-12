import gzip,json,os,shutil,subprocess,sys
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
r=Path(__file__).parent
if len(sys.argv)>1:
 os.sched_setaffinity(0,sorted(os.sched_getaffinity(0))[:2]);env=c.bench_env.cold_link_environment();case=next(x for x in c.workloads() if x['name']==sys.argv[1]);rows=[]
 for i in range(256):
  out=c.OUT/f'section-validation-profile-{case["name"]}-{i}';cmd=c.command(case,'bald',1,out);cmd[0]='/tmp/bald-section-validation-final-20261012/before/bald';p=subprocess.run(cmd,cwd=case['cwd'],env=env,capture_output=True);assert p.returncode==0 and c.verify(case,out,env),(cmd,p.stderr);c.bench_exec.remove_output(str(out));rows.append(dict(repeat=i,verified=True))
 (r/(case['name']+'-profile.json')).write_text(json.dumps(dict(source_commit='9e9d31ad1',performance_claim=False,scope='CPU sampling diagnostic; not a controlled speed comparison',rows=rows),indent=2)+'\n')
else:
 perf='/workspace/tooling/llvm/usr/bin/perf'
 for case in ['archive-100-percent','custom-sections-12288']:
  data=r/(case+'.data')
  with (r/(case+'-perf.log')).open('w') as f:subprocess.run([perf,'record','-q','-e','cpu-clock:u','-F','997','--call-graph','dwarf,4096','-o',str(data),'--',sys.executable,str(Path(__file__).resolve()),case],stdout=f,stderr=f,check=True)
  with (r/(case+'-perf.txt')).open('w') as f:subprocess.run([perf,'report','--stdio','--no-inline','--percentage','relative','--show-nr-samples','--percent-limit','1.0','-i',str(data),'--comms','bald','--no-children','--sort','symbol','-g','none'],stdout=f,check=True)
  with data.open('rb') as src,gzip.open(str(data)+'.gz','wb',compresslevel=1) as dst:shutil.copyfileobj(src,dst)
  data.unlink()
