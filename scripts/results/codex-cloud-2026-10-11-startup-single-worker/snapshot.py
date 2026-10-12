"""Recreate equally copied timed snapshots; use an empty destination and verify receipts."""
import argparse,gzip,shutil,hashlib,json
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--directory',type=Path,required=True);a=p.parse_args();assert not a.directory.exists();a.directory.mkdir(parents=True)
receipts=[]
for name,expected in [('bald','82be6d1c6834ac7358296f4b0492b4bdc852560594f06bc61bea069d775d17eb'),('bald-dynamic','e568f3042e8b8a71144d6ed57a808edcce7c0b5080e857849e0ebeff4a6c8651')]:
 stage=a.directory/(name+'.inflated');archive=Path('/workspace/bench-cloud/args-paths-2026-10-11')/('rejected-first-'+name+'.gz')
 with gzip.open(archive,'rb') as src,stage.open('wb') as dst:shutil.copyfileobj(src,dst)
 assert hashlib.sha256(stage.read_bytes()).hexdigest()==expected
 dest=a.directory/'before'/name;dest.parent.mkdir(exist_ok=True);shutil.copy2(stage,dest);dest.chmod(0o700);stage.unlink();receipts.append(dict(path=str(dest),sha256=expected))
for arm,source,names in [('after1',Path('/workspace/bald/target/release'),['bald','bald-dynamic']),('wild00',Path('/workspace/reference/wild/target/release'),['wild']),('mold00',Path('/workspace/reference/mold/target/release'),['mold'])]:
 for name in names:
  src=source/name;dest=a.directory/arm/name;dest.parent.mkdir(exist_ok=True);shutil.copy2(src,dest);h=hashlib.sha256(dest.read_bytes()).hexdigest();assert h==hashlib.sha256(src.read_bytes()).hexdigest();receipts.append(dict(path=str(dest),sha256=h))
(a.directory/'receipts.json').write_text(json.dumps(receipts,indent=2)+'\n')
