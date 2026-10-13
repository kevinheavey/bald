import json,hashlib,shutil
from pathlib import Path
r=Path('/workspace/bench-cloud/ordinals-inline-2026-10-12');dst=r/'frozen/after1'
rows=[]
for arm,root in [('before',Path('/tmp/bald-name-ordinals-final-20261012/after1')),('after1',dst)]:
 for name in ['bald','bald-dynamic']:
  p=root/name
  if arm=='after1':shutil.copy2(Path('/workspace/bald/target/release')/name,p)
  rows.append(dict(arm=arm,path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest(),size=p.stat().st_size))
(r/'receipts.json').write_text(json.dumps(dict(binaries=rows),indent=2)+'\n')
