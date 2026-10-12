"""Copy every timed executable to one filesystem and verify byte receipts."""
import hashlib,json,shutil,subprocess
from pathlib import Path
r=Path('/workspace/bench-cloud/cpu-startup-2026-10-11')
d=Path('/tmp/bald-cpu-cloud-20261011');assert not d.exists();d.mkdir()
old=Path('/tmp/bald-startup-cloud-20261011')
expected={'bald':'699098d0b6ec2af3c813f3bce36154fb037bee536a3865209b4da51833d2b7a5','bald-dynamic':'32db8e451a72cf6df894c9b7e92f51551390e67c8fb2d110d893520eb3e72210'}
rows=[]
for arm,src,names in [('before',old/'after1',['bald','bald-dynamic']),('after1',Path('/workspace/bald/target/release'),['bald','bald-dynamic']),('wild00',old/'wild00',['wild']),('mold00',old/'mold00',['mold'])]:
 for name in names:
  source=src/name;dest=d/arm/name;dest.parent.mkdir(exist_ok=True)
  h=hashlib.sha256(source.read_bytes()).hexdigest()
  if arm=='before':assert h==expected[name]
  shutil.copy2(source,dest);assert hashlib.sha256(dest.read_bytes()).hexdigest()==h
  rows.append(dict(arm=arm,path=str(dest),source=str(source),sha256=h,bytes=dest.stat().st_size,preparation='ordinary copy into common tmpfs'))
report=dict(source_commit=subprocess.check_output(['git','rev-parse','HEAD'],cwd='/workspace/bald',text=True).strip(),baseline_source_commit='b4d5c46d135f6ebc3dfc426e9e58d8e1729c89d0',binaries=rows)
(r/'receipts.json').write_text(json.dumps(report,indent=2)+'\n')
print('Copied and hash-verified all six executables')
