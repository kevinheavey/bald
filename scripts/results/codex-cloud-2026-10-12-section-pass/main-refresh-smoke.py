import json,os,subprocess,sys
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
r=Path(__file__).parent;os.sched_setaffinity(0,sorted(os.sched_getaffinity(0))[:2]);env=c.bench_env.cold_link_environment();rows=[]
for threads in [1,4]:
 for case in c.workloads():
  out=c.OUT/f'section-pass-main-smoke-{case["name"]}-{threads}';p=subprocess.run(c.command(case,'bald',threads,out),cwd=case['cwd'],env=env,capture_output=True,timeout=120);assert p.returncode==0 and c.verify(case,out,env),(case['name'],threads,p.returncode,p.stderr.decode(errors='replace'));c.bench_exec.remove_output(str(out));rows.append(dict(case=case['name'],threads=threads,verified=True))
assert not subprocess.check_output(['git','diff','bdfd3033c','HEAD','--','crates','Cargo.toml','Cargo.lock','.cargo'],cwd='/workspace/bald',text=True).strip()
metadata=[]
for name in ['bald','bald-dynamic']:
 p=Path('/workspace/bald/target/release')/name;header=subprocess.check_output(['readelf','-h',str(p)],text=True);segments=subprocess.check_output(['readelf','-l',str(p)],text=True);assert 'DYN (Position-Independent Executable file)' in header;assert ('INTERP' in segments)==(name=='bald-dynamic');metadata.append(dict(path=str(p),sha256=c.bench_manifest.sha256(p),bytes=p.stat().st_size,pie=True,has_interpreter='INTERP' in segments))
(r/'main-refresh-smoke.json').write_text(json.dumps(dict(status='passed',source_commit='bdfd3033c',cases=rows,binaries=metadata),indent=2)+'\n');print('Current main: 28 verified corpus smoke links; primary static PIE, companion dynamic PIE')
