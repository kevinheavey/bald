"""Compare logical MSF streams on Windows; export hashes/offsets only, never binary data."""
import hashlib,json,mmap,struct,sys
from pathlib import Path
root=Path(r'D:\bald-workloads\perf-validation\icf-pool-screen')
report=json.loads((root/'diagnostic.json').read_text());assert report['complete']
class Pdb:
 def __init__(self,path):
  self.file=Path(path).open('rb');self.data=mmap.mmap(self.file.fileno(),0,access=mmap.ACCESS_READ)
  def u32(at):return struct.unpack_from('<I',self.data,at)[0]
  assert self.data[:32]==b'Microsoft C/C++ MSF 7.00\r\n\x1aDS\0\0\0'
  self.block=u32(32);assert self.block in [512,1024,2048,4096,8192,16384,32768]
  assert u32(40)*self.block==len(self.data)
  size=u32(44);count=(size+self.block-1)//self.block;assert count<=self.block//4
  page_map=u32(52)*self.block
  directory=b''.join(self.data[u32(page_map+4*i)*self.block:(u32(page_map+4*i)+1)*self.block] for i in range(count))[:size]
  n=struct.unpack_from('<I',directory,0)[0];at=4+4*n;self.streams=[]
  for i in range(n):
   size=struct.unpack_from('<I',directory,4+4*i)[0]
   if size==0xffffffff:self.streams.append(None);continue
   count=(size+self.block-1)//self.block;pages=struct.unpack_from('<'+'I'*count,directory,at);at+=count*4
   self.streams.append((size,pages))
  assert at==len(directory)
 def chunks(self,index):
  stream=self.streams[index]
  if stream is None:return
  remaining,pages=stream
  for page in pages:
   length=min(remaining,self.block);start=page*self.block
   yield self.data[start:start+length];remaining-=length
 def digest(self,index):
  if self.streams[index] is None:return None
  h=hashlib.sha256()
  for chunk in self.chunks(index):h.update(chunk)
  return h.hexdigest()
 def close(self):self.data.close();self.file.close()
result=dict(source_report_sha256=hashlib.sha256((root/'diagnostic.json').read_bytes()).hexdigest(),applications={})
for app in ('blender','clang'):
 samples={s['variant']:s for s in report['samples'] if s['application']==app and s['round']==0}
 pdbs={name:Pdb(next(a['path'] for a in sample['artifacts'] if Path(a['path']).suffix=='.pdb')) for name,sample in samples.items()}
 base=pdbs['baseline'];hashes=[base.digest(i) for i in range(len(base.streams))];row={}
 for name in ('pool','icf'):
  other=pdbs[name];differences=[]
  for i in range(max(len(base.streams),len(other.streams))):
   bs=base.streams[i] if i<len(base.streams) else None;os=other.streams[i] if i<len(other.streams) else None
   bh=hashes[i] if i<len(hashes) else None;oh=other.digest(i) if i<len(other.streams) else None
   if bh==oh:continue
   positions=[];different_chunks=0
   if bs is not None and os is not None and base.block==other.block:
    for offset,(a,b) in enumerate(zip(base.chunks(i),other.chunks(i))):
     if a!=b:
      different_chunks+=1
      if len(positions)<8:
       positions.append(offset*base.block+next((j for j,(x,y) in enumerate(zip(a,b)) if x!=y),min(len(a),len(b))))
   differences.append(dict(stream=i,baseline_bytes=bs[0] if bs else None,candidate_bytes=os[0] if os else None,baseline_sha256=bh,candidate_sha256=oh,different_chunks=different_chunks,first_difference_offsets=positions))
  db=b''.join(base.chunks(3));do=b''.join(other.chunks(3))
  map_field=64+struct.unpack_from('<I',db,24)[0]+struct.unpack_from('<I',db,28)[0]+4+20+16
  hb=b''.join(base.chunks(len(base.streams)-1));ho=b''.join(other.chunks(len(other.streams)-1))
  assert hb[40:48].rstrip(b'\0')==ho[40:48].rstrip(b'\0')==b'.rdata'
  bv=struct.unpack_from('<I',hb,48)[0];ov=struct.unpack_from('<I',ho,48)[0]
  assert struct.unpack_from('<I',db,map_field)[0]==bv and struct.unpack_from('<I',do,map_field)[0]==ov
  def clear(data,at):return data[:at]+b'\0'*4+data[at+4:]
  same_other=(clear(db,map_field)==clear(do,map_field) and clear(hb,48)==clear(ho,48)
              and {x['stream'] for x in differences}<={3,len(base.streams)-1})
  bp=next(a['path'] for a in samples['baseline']['artifacts'] if Path(a['path']).suffix=='.pdb')
  op=next(a['path'] for a in samples[name]['artifacts'] if Path(a['path']).suffix=='.pdb')
  size_explanation=dict(baseline_rdata_virtual_size=bv,candidate_rdata_virtual_size=ov,
                       section_size_delta=ov-bv,pdb_path_byte_delta=len(op.encode())-len(bp.encode()),
                       dbi_section_map_size_field=map_field,all_other_logical_stream_bytes_identical=same_other)
  row[name]=dict(size_explanation=size_explanation,baseline_streams=len(base.streams),candidate_streams=len(other.streams),same_page_layout=base.streams==other.streams,differing_streams=differences)
 result['applications'][app]=row
 for p in pdbs.values():p.close()
 print(app,json.dumps(row),flush=True)
out=Path.home()/'icf-pool-pdb-comparison.json';out.write_text(json.dumps(result,indent=2)+'\n')
