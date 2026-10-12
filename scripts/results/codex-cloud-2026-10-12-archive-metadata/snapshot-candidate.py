import hashlib,json,shutil,subprocess
from pathlib import Path
r=Path(__file__).parent; d=Path('/tmp/bald-metadata-final-20261012'); x=json.loads((r/'baseline-receipts.json').read_text()); head=subprocess.check_output(['git','rev-parse','HEAD'],cwd='/workspace/bald',text=True).strip(); assert head.startswith('8bad86e7c'); assert not subprocess.check_output(['git','status','--porcelain'],cwd='/workspace/bald',text=True).strip()
for v in x['binaries']:assert hashlib.sha256(Path(v['path']).read_bytes()).hexdigest()==v['sha256']
for arm,names,srcdir in [('after1',['bald','bald-dynamic'],Path('/workspace/bald/target/release')),('wild00',['wild'],Path('/tmp/bald-serial-final-20261012/wild00')),('mold00',['mold'],Path('/tmp/bald-serial-final-20261012/mold00'))]:
 for name in names:
  source=srcdir/name; dest=d/arm/name; dest.parent.mkdir(exist_ok=True); assert not dest.exists(); shutil.copy2(source,dest); h=hashlib.sha256(source.read_bytes()).hexdigest(); assert hashlib.sha256(dest.read_bytes()).hexdigest()==h; x['binaries'].append(dict(arm=arm,path=str(dest),source=str(source),sha256=h,bytes=dest.stat().st_size))
x['source_commit']=head;x['source_diff']=subprocess.check_output(['git','diff','--stat',x['baseline_source_commit'],head],cwd='/workspace/bald',text=True);(r/'receipts.json').write_text(json.dumps(x,indent=2)+'\n'); print('Frozen candidate',head)
