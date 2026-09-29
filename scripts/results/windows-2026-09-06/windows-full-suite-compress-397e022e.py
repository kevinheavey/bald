"""Compress exact historical scored files in place, retaining every byte and path."""
import hashlib,json,shutil,subprocess,sys
from concurrent.futures import ThreadPoolExecutor, as_completed
import importlib.util
from datetime import datetime,timezone
from pathlib import Path
sys.path.insert(0,r'C:\src\bald-perf\scripts')
import windows_app_common as c
root=Path(r'D:\bald-workloads\comparisons\consistency-backoff-7ce642f0')
raw=(root/'comparison.json').read_bytes();report=json.loads(raw)
assert report['complete'] and not report['dirty'] and not report['diagnostic']
assert report['head']=='7ce642f02fd44bd325f26e1afcf79d2ee8e908fe'
out=Path.home()/'full-suite-storage-compression-397.json'
assert not out.exists()
audit=dict(schema='bald.retained-artifact-compression.v1',source_report_sha256=hashlib.sha256(raw).hexdigest(),script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),started_utc=datetime.now(timezone.utc).isoformat(),method='NTFS compact /C /I /Q on explicitly named historical scored files only. SHA-256 and length checked before and after. No directory compression inheritance, no content deletion.',free_before=shutil.disk_usage(root).free,files=[],complete=False)
c.save(out,audit)
plan=[]
for w in report['workloads'].values():
 for s in w['samples']:
  assert s['exit_code']==0 and s['validation']['passed'] and s['validation']['debug']['passed']
  for a in s['artifacts']:
   p=Path(a['path']);assert p.resolve().is_relative_to(root.resolve())
   if p.suffix.lower()=='.pdb':plan.append(a)
assert len({a['path'] for a in plan})==len(plan)
def compress(a):
 p=Path(a['path']);assert c.record(p)==a,p
 r=subprocess.run(['compact','/C','/I','/Q',str(p)],capture_output=True,text=True,check=True)
 assert c.record(p)==a,p
 return dict(**a,compact_output=r.stdout,verified_utc=datetime.now(timezone.utc).isoformat())
spec=importlib.util.spec_from_file_location('chromium',Path(r'C:\src\bald-perf\scripts\bench-chromium-windows.py'))
bench=importlib.util.module_from_spec(spec);spec.loader.exec_module(bench)
with bench.exclusive_build(Path(r'D:\bald-workloads')):
 with ThreadPoolExecutor(max_workers=4) as pool:
  for future in as_completed([pool.submit(compress,a) for a in plan]):
   audit['files'].append(future.result())
   audit['free_after']=shutil.disk_usage(root).free;c.save(out,audit)
   print('COMPRESSED',len(audit['files']),'free',audit['free_after'],flush=True)
assert hashlib.sha256((root/'comparison.json').read_bytes()).hexdigest()==audit['source_report_sha256']
audit.update(complete=True,finished_utc=datetime.now(timezone.utc).isoformat());c.save(out,audit)
print('COMPLETE',audit['free_before'],audit['free_after'],flush=True)
