"""Recreate independent copies, verifying against the frozen primary receipts."""
import json,shutil,hashlib
from pathlib import Path
r=Path('/workspace/bench-cloud/cpu-startup-2026-10-11');primary=json.loads((r/'receipts.json').read_text());rows=[]
for replica in ['copy00','copy01']:
 d=Path('/tmp/bald-cpu-replicas-20261011')/replica;assert not d.exists();d.mkdir(parents=True)
 for receipt in primary['binaries']:
  source=Path(receipt['path']);dest=d/receipt['arm']/source.name;dest.parent.mkdir(exist_ok=True)
  assert hashlib.sha256(source.read_bytes()).hexdigest()==receipt['sha256']
  shutil.copy2(source,dest);assert hashlib.sha256(dest.read_bytes()).hexdigest()==receipt['sha256']
  rows.append(dict(replica=replica,arm=receipt['arm'],path=str(dest),source=str(source),sha256=receipt['sha256'],bytes=dest.stat().st_size,preparation='independent ordinary copied executable in common tmpfs'))
(r/'replica-receipts.json').write_text(json.dumps(dict(source_commit=primary['source_commit'],baseline_source_commit=primary['baseline_source_commit'],binaries=rows),indent=2)+'\n')
print('12 independent replica executables copied and hash-verified')
