#!/usr/bin/env python3
"""Fixed-seed Mach-O mutation safety checks; acceptance is not a semantic oracle."""
import argparse,gzip,hashlib,json,os,random,struct,subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__);p.add_argument('candidate',type=Path);p.add_argument('--work-dir',type=Path,required=True);p.add_argument('--output',type=Path,required=True);p.add_argument('--cases',type=int,default=1024);a=p.parse_args()
w=a.work_dir.resolve();w.mkdir(parents=True,exist_ok=True)
seed=2026101204;rng=random.Random(seed)
src=w/'seed.c';src.write_text('__attribute__((weak)) int f(int x){return x+1;} int g=42; int *p=&g; int (*fp)(int)=f;\n')
seeds={}
for arch in ('arm64','x86_64'):
 obj=w/(arch+'.o');subprocess.run(['clang','-target',arch+'-apple-macos13','-c',str(src),'-o',str(obj)],check=True,capture_output=True);seeds[arch]=obj.read_bytes()
def fields(data):
 rels=[];symbol=None;off=32
 for _ in range(struct.unpack_from('<I',data,16)[0]):
  cmd,size=struct.unpack_from('<II',data,off)
  if cmd==0x19:
   for j in range(struct.unpack_from('<I',data,off+64)[0]):
    sec=off+72+j*80;start,count=struct.unpack_from('<II',data,sec+56);rels.extend(start+i*8 for i in range(count))
  if cmd==2:symbol=struct.unpack_from('<II',data,off+8)
  off+=size
 return rels,symbol
rows=[];env=dict(os.environ);env.update(BALD_CACHE='0',RAYON_NUM_THREADS='1')
for case in range(a.cases):
 arch=('arm64','x86_64')[case%2];raw=bytearray(seeds[arch]);rels,symbol=fields(raw)
 for _ in range(1+rng.randrange(3)):
  choice=rng.randrange(4)
  if choice==0:
   at=rng.choice(rels);struct.pack_into('<i',raw,at,rng.choice([-1,0,1,4,0x7fffffff]))
  elif choice==1:
   at=rng.choice(rels)+4;word=struct.unpack_from('<I',raw,at)[0];bit=rng.choice([24,25,26,27,28,29,30,31]);struct.pack_into('<I',raw,at,word^(1<<bit))
  elif choice==2:
   start,count=symbol;at=start+rng.randrange(count)*16+8;struct.pack_into('<Q',raw,at,rng.choice([0,1,1<<32,1<<63,(1<<64)-1]))
  else:
   at=rng.choice([16,20]);struct.pack_into('<I',raw,at,rng.choice([0,1,32,0xffffffff]))
 inp=w/'mutated.o';inp.write_bytes(raw);digest=hashlib.sha256(raw).hexdigest()
 for binary in ('bald','bald-macho'):
  out=w/'output.dylib';out.write_bytes(b'existing output');out.chmod(0o644)
  argv=[str(a.candidate.resolve()/binary),'--no-fork','--threads=1','-arch',arch,'-dylib','-platform_version','macos','13','13','-o',str(out),str(inp)]
  result=subprocess.run(argv,env=env,capture_output=True,timeout=10)
  assert result.returncode in (0,1),(case,binary,result.returncode,result.stderr)
  assert b'panicked' not in result.stderr,(case,binary,result.stderr)
  if result.returncode:
   if not out.exists() or out.read_bytes()!=b'existing output':
    (w/f'failure-{case}-{binary}.o').write_bytes(raw)
    raise AssertionError((case,binary,result.stderr.decode(errors='replace'),out.exists()))
  else:assert out.read_bytes()[:4]==b'\xcf\xfa\xed\xfe'
  rows.append(dict(case=case,arch=arch,binary=binary,input_sha256=digest,exit_code=result.returncode,stderr=result.stderr.decode(errors='replace')))
report={'seed':seed,'mutations':a.cases,'invocations':len(rows),'accepted':sum(row['exit_code']==0 for row in rows),'rejected':sum(row['exit_code']==1 for row in rows),'crashes_hangs_panics':0,'failed_links_preserve_nonreusable_output':True,'scope':'Safety and rollback checks for a nonreusable 0644 predecessor only; successful mutants are not proved semantically correct.','rows':rows}
a.output.write_bytes(gzip.compress((json.dumps(report,indent=2)+'\n').encode(),mtime=0));print({k:v for k,v in report.items() if k!='rows'})
