from pathlib import Path
import hashlib,json,sys
root=Path('/workspace/bench-cloud/allocation-main-2026-10-13');arm=sys.argv[1];rows=json.loads((root/'frozen'/arm/'receipts.json').read_text());deleted=[]
for row in rows:
 source=Path(row['source']);assert source.parent==Path('/workspace/bald/target/release');inode=source.stat().st_ino
 matches=[p for folder in [source.parent,source.parent/'deps'] for p in folder.iterdir() if p.is_file() and not p.is_symlink() and p.stat().st_ino==inode]
 assert len(matches)==source.stat().st_nlink
 for p in matches:
  assert hashlib.sha256(p.read_bytes()).hexdigest()==row['sha256'];deleted.append(dict(path=str(p),sha256=row['sha256'],inode=inode));p.unlink()
(root/(arm+'-reclaimed.json')).write_text(json.dumps(deleted,indent=2)+'\n');print('verified preserved generated files removed',len(deleted))
