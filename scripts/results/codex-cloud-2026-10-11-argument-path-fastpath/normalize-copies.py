"""Prepare built executables as ordinary installed copies, without changing bytes.
Run before freezing baselines and before timing every linker arm.
Optional Cargo deps hardlinks are updated so an obsolete inode is not retained.
"""
import argparse,hashlib,json,os,shutil
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('binaries',nargs='+',type=Path);p.add_argument('--receipt',required=True,type=Path);a=p.parse_args()
def sha(path):
 h=hashlib.sha256()
 with path.open('rb') as f:
  while chunk:=f.read(1<<20):h.update(chunk)
 return h.hexdigest()
rows=[]
for path in a.binaries:
 path=path.resolve(strict=True);st=path.stat();digest=sha(path);deps=path.parent/'deps'
 aliases=[q for q in deps.iterdir() if q.is_file() and q.stat().st_dev==st.st_dev and q.stat().st_ino==st.st_ino] if deps.is_dir() else []
 copy=path.with_name(path.name+'.normalized.tmp');assert not copy.exists();shutil.copy2(path,copy);assert sha(copy)==digest;os.replace(copy,path)
 for alias in aliases:
  temporary=alias.with_name(alias.name+'.normalized.tmp');assert not temporary.exists();os.link(path,temporary);os.replace(temporary,alias)
 rows.append(dict(path=str(path),sha256=digest,bytes=st.st_size,old_inode=st.st_ino,new_inode=path.stat().st_ino,cache_aliases=[str(q) for q in aliases],preparation='shutil.copy2; identical bytes and metadata'))
a.receipt.write_text(json.dumps(rows,indent=2)+'\n')
