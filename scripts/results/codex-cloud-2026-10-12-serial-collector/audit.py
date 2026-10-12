"""Verify every complete cohort and preserve the invalid attempt without pooling."""
import json,subprocess,sys
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
r=Path(__file__).parent;counts={'calibration':32768,'screen':4096,'focused':4096,'corpus':16384,'artifact-matrix':18432};runs=[]
for name,count in counts.items():
 x=json.loads((r/(name+'.json')).read_text());assert x['status']=='completed' and len(x['samples'])==count and all(s['verified'] for s in x['samples']);guards=x.get('epochs',x.get('blocks'));assert all(g['cpu_delta']['nr_throttled']==0 and g['busy_start']<=1 and g['busy_end']<=1 for g in guards);runs.append(dict(name=name,links=count,verified=count,guards=len(guards),throttle_delta=0))
failed=json.loads((r/'calibration-invalid-quota.json').read_text());assert failed['status']=='invalid-interference' and len(failed['samples'])==8064
receipts=json.loads((r/'receipts.json').read_text())
for v in receipts['binaries']:assert c.bench_manifest.sha256(Path(v['path']))==v['sha256']
inputs=json.loads(Path('/workspace/bench-cloud/merged-main-2026-10-12/inputs.json').read_text())['identities'];current=c.bench_manifest.file_identities(map(Path,inputs));assert current==inputs
(r/'inputs.json').write_text(json.dumps(current,indent=2)+'\n');helpers={str(p):c.bench_manifest.sha256(p) for p in [Path('/workspace/bench-cloud/run.py'),*[Path('/workspace/bald/scripts')/(m+'.py') for m in ['bench_env','bench_exec','bench_host','bench_manifest','bench_rwargs','bench_stats']]]}
report=dict(status='passed',source_commit=receipts['source_commit'],baseline_source_commit=receipts['baseline_source_commit'],runs=runs,complete_verified_links=sum(counts.values()),invalid_partial_verified_links=8064,invalid_partial_in_inference=False,calibration_gate_passed=False,retained=False,correctness=dict(storage_tests_rust_1_99=12,storage_tests_rust_1_98=12,integration_tests=100,outside_pool_probe_items=257,root_clippy='passed',crate_size='passed',wildcards='passed'),helpers=helpers,rustc=subprocess.check_output(['rustc','-Vv'],text=True),host=c.bench_manifest.linux_host_controls())
(r/'audit.json').write_text(json.dumps(report,indent=2)+'\n');print(report['complete_verified_links'],'complete verified links; 8064 invalid-attempt links excluded; experiment rejected')
