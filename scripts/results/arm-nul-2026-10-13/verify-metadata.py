"""Verify each changed loaded data word is a panic source-line adjustment."""
import json,struct,sys
from pathlib import Path
paths=sys.argv[1:3]; data=[]
for p in paths:
 d=Path(p).read_bytes();off=struct.unpack_from('<Q',d,40)[0];size,count,nidx=struct.unpack_from('<HHH',d,58);hs=[struct.unpack_from('<IIQQQQIIQQ',d,off+i*size) for i in range(count)];h=hs[nidx];names=d[h[4]:h[4]+h[5]];h=next(h for h in hs if names[h[0]:].split(b'\0',1)[0]==b'.data.rel.ro');data.append((d,hs,d[h[4]:h[4]+h[5]]))
a,b=[x[2] for x in data];assert len(a)==len(b);changes=[]
for i in range(0,len(a),4):
 if a[i:i+4]==b[i:i+4]:continue
 ptr,n=struct.unpack_from('<QQ',a,i-16);d,hs,_=data[0];h=next(h for h in hs if h[3]<=ptr<h[3]+h[5]);at=h[4]+ptr-h[3];filename=d[at:at+n].decode();changes.append({'offset':i,'file':filename,'before_line':struct.unpack_from('<I',a,i)[0],'after_line':struct.unpack_from('<I',b,i)[0]})
assert all(c['file']=='crates/bald-input-name/src/lib.rs' and c['after_line']-c['before_line']==5 for c in changes),changes
print(json.dumps({'changes':changes,'conclusion':'Only panic source-line numbers changed in loaded data; all other differences are separately checked by compare-loaded.'},indent=2))
