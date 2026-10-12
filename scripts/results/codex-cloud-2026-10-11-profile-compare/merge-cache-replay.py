"""Replay merge-section-symbol relocation offsets from captured ELF inputs.
Mechanism diagnostic over all archive members, not a model of selected/live sections.
"""
import json,struct,sys,math
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run
mask=(1<<64)-1
variants=[(32,'low'),(64,'low'),(128,'low'),(256,'low'),(32,'xor'),(64,'xor'),(32,'mul')]
stats={f'{n}-{kind}':dict(hits=0,lookups=0,section_switches=0) for n,kind in variants}
objects=0;streams=0

def elf(data):
 global objects,streams
 if data[:6]!=b'\x7fELF\x02\x01':return
 objects+=1
 off=struct.unpack_from('<Q',data,40)[0];entry,count=struct.unpack_from('<HH',data,58)
 if not off or not entry:return
 if not count:count=struct.unpack_from('<Q',data,off+32)[0]
 if off+entry*count>len(data):return
 sections=[struct.unpack_from('<IIQQQQIIQQ',data,off+i*entry) for i in range(count)]
 for rel in sections:
  if rel[1]!=4 or rel[9]!=24 or rel[7]>=count or sections[rel[7]][2]&2:continue
  syms=sections[rel[6]];caches={key:[None]*n for n,kind in variants for key in [f'{n}-{kind}']};last=None;seen=False
  for r in range(rel[4],rel[4]+rel[5],24):
   _,info,addend=struct.unpack_from('<QQq',data,r)
   if info&0xffffffff==0:continue
   si=info>>32
   if (si+1)*24>syms[5]:continue
   pos=syms[4]+si*24;kind=data[pos+4]&15;section=struct.unpack_from('<H',data,pos+6)[0]
   if kind!=3 or not 0<section<count or not sections[section][2]&16:continue
   value=struct.unpack_from('<Q',data,pos+8)[0];offset=(value+addend)&mask;seen=True
   if last!=section:
    for n,k in variants:
     key=f'{n}-{k}';caches[key]=[None]*n;stats[key]['section_switches']+=1
    last=section
   for n,k in variants:
    key=f'{n}-{k}';bits=n.bit_length()-1
    slot=offset&(n-1) if k=='low' else (offset^(offset>>bits))&(n-1) if k=='xor' else ((offset*0x9e3779b97f4a7c15)&mask)>>(64-bits)
    stats[key]['lookups']+=1
    if offset!=mask and caches[key][slot]==offset:stats[key]['hits']+=1
    else:caches[key][slot]=offset
  if seen:streams+=1

def read(path):
 data=Path(path).read_bytes()
 if data[:8]!=b'!<arch>\n':elf(data);return
 pos=8
 while pos+60<=len(data):
  header=data[pos:pos+60];size=int(header[48:58]);payload=data[pos+60:pos+60+size];name=header[:16].strip()
  if name.startswith(b'#1/'):payload=payload[int(name[3:]):]
  if payload[:4]==b'\x7fELF':elf(payload)
  pos=(pos+60+size+1)&~1
case=next(c for c in run.workloads() if c['name']==sys.argv[1])
for arg in case['args']:
 if arg.endswith(('.o','.rlib','.a')):read(arg)
for v in stats.values():v['hit_rate']=v['hits']/max(v['lookups'],1)
print(json.dumps(dict(case=case['name'],scope=__doc__,objects=objects,streams=streams,variants=stats),indent=2))
