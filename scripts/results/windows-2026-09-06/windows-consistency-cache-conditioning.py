"""Restore retained-file cache pressure before warmups; audit metadata only."""
import hashlib,json,sys
from datetime import datetime,timezone
from pathlib import Path
sys.path.insert(0,r'C:\src\bald-perf\scripts')
import windows_app_common as c
root=Path(r'D:\bald-workloads\comparisons\consistency-a090674d')
raw=(root/'comparison.json').read_bytes();report=json.loads(raw)
assert report['complete'] and not report['dirty'] and not report['diagnostic']
assert report['head']=='a090674d2cd88fca65a32eec5f6c1899ecda0275'
r=dict(schema='bald.windows-file-cache-conditioning.v1',source_run=root.name,source_head=report['head'],raw_report_sha256=hashlib.sha256(raw).hexdigest(),source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),method='Rehash every retained baseline artifact with ordinary file reads before benchmark warmups. No files are changed or deleted.',started_utc=datetime.now(timezone.utc).isoformat(),files=0,bytes=0,complete=False)
for w in report['workloads'].values():
 for s in w['samples']:
  assert s['exit_code']==0 and s['validation']['passed'] and s['validation']['debug']['passed']
  for a in s['artifacts']:
   assert c.record(Path(a['path']))==a,a['path']
   r['files']+=1;r['bytes']+=a['bytes']
r.update(complete=True,finished_utc=datetime.now(timezone.utc).isoformat())
p=Path.home()/sys.argv[1];assert not p.exists();c.save(p,r)
print('CACHE CONDITIONED',r['files'],r['bytes'],flush=True)
