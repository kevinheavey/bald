"""Check completeness, correctness records, and interference guards before archiving."""
import hashlib,json,subprocess,sys
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
r=Path(__file__).parent;expected={'calibration':8192,'tiny':16384,'artifact-matrix':32000,'corpus':16384,'ripgrep-release-precision':8192,'reference-corpus':28000,'reference-relative':1000};runs=[]
for name,count in expected.items():
 x=json.loads((r/(name+'.json')).read_text());assert x['status']=='completed';assert len(x['samples'])==count;assert all(s['verified'] for s in x['samples']);guards=x.get('epochs',x.get('blocks'));assert guards and all(g['cpu_delta']['nr_throttled']==0 and g['busy_start']<=1 and g['busy_end']<=1 for g in guards)
 runs.append(dict(name=name,links=count,verified=count,guarded_units=len(guards),throttle_delta=0))
receipts=json.loads((r/'receipts.json').read_text())
for x in receipts['binaries']:assert c.bench_manifest.sha256(Path(x['path']))==x['sha256']
assert not json.loads((r/'inputs.json').read_text())['changes_since_original_capture']
helpers={str(p):c.bench_manifest.sha256(p) for p in [Path('/workspace/bench-cloud/run.py'),*[Path('/workspace/bald/scripts')/(m+'.py') for m in ['bench_env','bench_exec','bench_host','bench_manifest','bench_rwargs','bench_stats']]]}
source=subprocess.check_output(['git','rev-parse','HEAD'],cwd='/workspace/bald',text=True).strip();assert source==receipts['source_commit']
report=dict(status='passed',source_commit=source,runs=runs,total_verified_links=sum(x['links'] for x in runs),diagnostic_profile_verified_links=256,calibration_gate_passed=False,calibration_policy='Source-only results remain diagnostics; no isolated source win or parity qualification',helpers=helpers,rustc=subprocess.check_output(['rustc','-Vv'],text=True),versions={arm:subprocess.check_output([x['path'],'--version'],text=True,env=c.bench_env.cold_link_environment()).strip() for arm in ['after1','wild00','mold00'] for x in receipts['binaries'] if x['arm']==arm and Path(x['path']).name!='bald-dynamic'})
(r/'audit.json').write_text(json.dumps(report,indent=2)+'\n');print(report['total_verified_links'],'verified links; all guard checks passed; calibration gate remains failed')
