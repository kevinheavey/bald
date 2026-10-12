"""Freeze the measured merged main and prior measured build on common tmpfs."""
import hashlib,json,os,shutil,subprocess
from pathlib import Path
r=Path(__file__).parent;old=Path('/tmp/bald-cpu-final-20261012');d=Path('/tmp/bald-merged-final-20261012');assert not d.exists();d.mkdir()
previous=json.loads(Path('/workspace/bench-cloud/cpu-cache-2026-10-12/receipts.json').read_text());expected={(x['arm'],Path(x['path']).name):x['sha256'] for x in previous['binaries']};rows=[]
head=subprocess.check_output(['git','rev-parse','HEAD'],cwd='/workspace/bald',text=True).strip();assert head.startswith('b3fc01a23')
for arm,src,names,oldarm in [('before',old/'after1',['bald','bald-dynamic'],'after1'),('after1',Path('/workspace/bald/target/release'),['bald','bald-dynamic'],None),('wild00',old/'wild00',['wild'],'wild00'),('mold00',old/'mold00',['mold'],'mold00')]:
 for name in names:
  source=src/name;dest=d/arm/name;dest.parent.mkdir(exist_ok=True);h=hashlib.sha256(source.read_bytes()).hexdigest()
  if oldarm:assert h==expected[oldarm,name]
  shutil.copy2(source,dest);assert hashlib.sha256(dest.read_bytes()).hexdigest()==h
  rows.append(dict(arm=arm,path=str(dest),source=str(source),sha256=h,bytes=dest.stat().st_size,preparation='ordinary copy into common tmpfs'))
report=dict(source_commit=head,baseline_source_commit=previous['source_commit'],binaries=rows,host=list(os.uname()),reference_revisions={arm:subprocess.check_output(['git','rev-parse','HEAD'],cwd='/workspace/reference/'+arm,text=True).strip() for arm in ['wild','mold']})
(r/'receipts.json').write_text(json.dumps(report,indent=2)+'\n');print('Frozen and hash-verified all six executables',head)
