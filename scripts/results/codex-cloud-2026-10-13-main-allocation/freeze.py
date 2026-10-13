"""Lossless archival; generated executables removed only after independent SHA verification."""
from pathlib import Path
import gzip,hashlib,json,os,sys
root=Path('/workspace/bench-cloud/allocation-main-2026-10-13');arm=sys.argv[1]
source=Path(sys.argv[2]);dest=root/'frozen'/arm;dest.mkdir(parents=True,exist_ok=True);rows=[]
def sha(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  while b:=f.read(1<<20):h.update(b)
 return h.hexdigest()
for name in ['bald','bald-dynamic']:
 p=source/name;target=dest/(name+'.gz');expected=sha(p)
 with p.open('rb') as f,gzip.open(target,'wb',compresslevel=1) as g:
  while b:=f.read(1<<20):g.write(b)
 h=hashlib.sha256()
 with gzip.open(target,'rb') as f:
  while b:=f.read(1<<20):h.update(b)
 assert h.hexdigest()==expected
 rows.append(dict(arm=arm,path=str(target),sha256=expected,compressed_sha256=sha(target),bytes=p.stat().st_size,source=str(p),mode=p.stat().st_mode&0o777))
(dest/'receipts.json').write_text(json.dumps(rows,indent=2)+'\n');print(rows)
