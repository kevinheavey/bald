"""Verify current main's ordinary release pair after rejecting the experiment; no timing claims."""
import json,os,subprocess,sys
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
r=Path(__file__).parent;os.sched_setaffinity(0,sorted(os.sched_getaffinity(0))[:2]);env=c.bench_env.cold_link_environment();rows=[]
for threads in [1,4]:
 for case in c.workloads():
  out=c.OUT/f'metadata-main-refresh-{case["name"]}-t{threads}';result=subprocess.run(c.command(case,'bald',threads,out),cwd=case['cwd'],env=env,capture_output=True,timeout=120);assert result.returncode==0 and c.verify(case,out,env),(case['name'],threads,result.returncode,result.stderr.decode(errors='replace'));c.bench_exec.remove_output(str(out));rows.append(dict(case=case['name'],threads=threads,verified=True))
metadata=[]
for name in ['bald','bald-dynamic']:
 p=Path('/workspace/bald/target/release')/name;header=subprocess.check_output(['readelf','-h',str(p)],text=True);segments=subprocess.check_output(['readelf','-l',str(p)],text=True);assert 'DYN (Position-Independent Executable file)' in header;assert ('INTERP' in segments)==(name=='bald-dynamic');metadata.append(dict(path=str(p),sha256=c.bench_manifest.sha256(p),bytes=p.stat().st_size,pie=True,has_interpreter='INTERP' in segments))
head=subprocess.check_output(['git','rev-parse','HEAD'],cwd='/workspace/bald',text=True).strip();code=subprocess.check_output(['git','diff','--name-only','46880df18',head,'--','crates','Cargo.toml','Cargo.lock','.cargo'],cwd='/workspace/bald',text=True).strip();assert not code
report=dict(status='passed',performance_claim=False,built_from_source_commit='46880df18',current_head=head,production_sources_identical_to_build_start=True,cases=rows,binaries=metadata,experiment_present=False)
(r/'main-refresh-smoke.json').write_text(json.dumps(report,indent=2)+'\n');print('Current main ordinary pair: 28 corpus smoke links passed; primary static PIE, companion dynamic PIE; rejected metadata-reuse experiment absent')
