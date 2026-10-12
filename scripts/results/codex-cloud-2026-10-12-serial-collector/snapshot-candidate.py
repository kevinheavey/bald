"""Freeze the committed candidate and verify the matching prior source and binaries."""
import hashlib,json,shutil,subprocess
from pathlib import Path
r=Path(__file__).parent;d=Path('/tmp/bald-serial-final-20261012');x=json.loads((r/'baseline-receipts.json').read_text());head=subprocess.check_output(['git','rev-parse','HEAD'],cwd='/workspace/bald',text=True).strip();assert head.startswith('3e81a73a4');assert not subprocess.check_output(['git','status','--porcelain'],cwd='/workspace/bald',text=True).strip()
for v in x['binaries']:assert hashlib.sha256(Path(v['path']).read_bytes()).hexdigest()==v['sha256']
for name in ['bald','bald-dynamic']:
 source=Path('/workspace/bald/target/release')/name;dest=d/'after1'/name;dest.parent.mkdir(exist_ok=True);assert not dest.exists();h=hashlib.sha256(source.read_bytes()).hexdigest();assert h!=next(v['sha256'] for v in x['binaries'] if v['arm']=='before' and Path(v['path']).name==name);shutil.copy2(source,dest);assert hashlib.sha256(dest.read_bytes()).hexdigest()==h;x['binaries'].append(dict(arm='after1',path=str(dest),source=str(source),sha256=h,bytes=dest.stat().st_size,preparation='ordinary exact-byte copy to common tmpfs'))
x['source_commit']=head;x['source_diff']=subprocess.check_output(['git','diff','--stat',x['baseline_source_commit'],head],cwd='/workspace/bald',text=True);(r/'receipts.json').write_text(json.dumps(x,indent=2)+'\n');print('Frozen candidate',head)
