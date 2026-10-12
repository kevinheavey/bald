#!/usr/bin/env python3
from pathlib import Path
import json,struct,subprocess,os
P=Path('/tmp/bald-aarch64-relative');W=P/'runtime'
def uleb(value):
 out=bytearray()
 while True:
  byte=value&127;value>>=7;out.append(byte|(128 if value else 0))
  if not value:return out
def sleb(value):
 out=bytearray()
 while True:
  byte=value&127;value>>=7;done=(value==0 and byte&64==0)or(value==-1 and byte&64!=0);out.append(byte|(0 if done else 128))
  if done:return out
rows=[]
for form in ['cond','test']:
 obj=W/('shared-'+form+'.o');b=bytearray(obj.read_bytes());shoff=struct.unpack_from('<Q',b,40)[0];num=struct.unpack_from('<H',b,60)[0]
 for i in range(num):
  h=shoff+i*64
  if struct.unpack_from('<I',b,h+4)[0]!=4:continue
  start,size=struct.unpack_from('<QQ',b,h+24);enc=uleb((size//24)*8+4);prev=(0,0,0,0)
  for pos in range(start,start+size,24):
   offset,info,addend=struct.unpack_from('<QQq',b,pos);sym,kind=info>>32,info&0xffffffff;delta=offset-prev[0];enc.append(((delta&15)<<3)|7|(128 if delta>=16 else 0))
   if delta>=16:enc+=uleb(delta>>4)
   enc+=sleb(sym-prev[1])+sleb(kind-prev[2])+sleb(addend-prev[3]);prev=(offset,sym,kind,addend)
  loc=len(b);b+=enc;struct.pack_into('<I',b,h+4,0x40000014);struct.pack_into('<QQ',b,h+24,loc,len(enc));struct.pack_into('<QQ',b,h+48,1,1)
 compact=W/('shared-'+form+'-crel.o');compact.write_bytes(b);out=W/('crel-'+form+'.so')
 r=subprocess.run([str(P/'cand-13/bald'),'--no-fork','--threads=1','-z','max-page-size=4096','-shared','-soname',out.name,str(compact),'-o',str(out)],capture_output=True,text=True,env={**os.environ,'BALD_CACHE':'0'});assert r.returncode==0,r
 client=W/('crel-'+form+'.elf');subprocess.run(['ld.lld','-m','aarch64linux','--dynamic-linker=/lib/ld-linux-aarch64.so.1','-rpath',str(W),'-e','_start',str(W/'caller-client.o'),str(out),'-o',str(client)],check=True,capture_output=True)
 for preload in [False,True]:
  r=subprocess.run(['qemu-aarch64-static','-L','/usr/aarch64-linux-gnu',*(['-E','LD_PRELOAD='+str(W/'override.so')]if preload else []),str(client)],capture_output=True,text=True,timeout=30)
  expected=99 if preload else 42;assert r.returncode==expected,r
  rows.append(dict(form=form,preload=preload,code=r.returncode,expected=expected))
(P/'crel-runtime.json').write_text(json.dumps(rows,indent=2)+'\n');print('Four CREL conditional-branch runtime checks passed.')
