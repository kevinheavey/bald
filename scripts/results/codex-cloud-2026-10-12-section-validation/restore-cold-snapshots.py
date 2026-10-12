import gzip,hashlib,json,os,shutil
from pathlib import Path
manifest=Path('/tmp/bald-frozen-cold-storage-20261012/manifest.json');rows=json.loads(manifest.read_text())
for row in rows:
 source=Path(row['compressed']);dest=Path(row['original']);assert not dest.exists();dest.parent.mkdir(parents=True,exist_ok=True);h=hashlib.sha256()
 with gzip.open(source,'rb') as src,dest.open('xb') as out:
  while chunk:=src.read(1<<20):h.update(chunk);out.write(chunk)
 assert h.hexdigest()==row['sha256'];dest.chmod(row['mode']);os.utime(dest,ns=(row['mtime_ns'],row['mtime_ns']))
 print('Restored exact bytes',dest)
