#!/usr/bin/env python3
"""Bounded DLL metadata mutations: no crashes/hangs; failure preserves output."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import random
import resource
import struct
import subprocess

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('candidate',type=Path)
p.add_argument('--fixtures',type=Path,required=True)
p.add_argument('--work-dir',type=Path,required=True)
p.add_argument('--output',type=Path,required=True)
p.add_argument('--iterations',type=int,default=1024)
a=p.parse_args()
a.work_dir.mkdir(parents=True,exist_ok=True)
rng=random.Random(2026101203)
templates=[(arch,variant) for arch in ['x64','i386'] for variant in ['short-directory','header-directory','header-name','zero-virtual-size']]
def u32(data,at):return struct.unpack_from('<I',data,at)[0]
def limits():
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    resource.setrlimit(resource.RLIMIT_AS,(2*1024**3,2*1024**3))
    resource.setrlimit(resource.RLIMIT_CPU,(5,5))
report={'seed':2026101203,'iterations':a.iterations,'scope':'Mutations may remain valid. Check process safety and atomic failure, not runtime semantics or universal rejection.','results':[],'accepted':0,'rejected':0}
for i in range(a.iterations):
    arch,variant=templates[i%len(templates)]
    source=a.fixtures/arch/variant/'provider.dll'
    data=bytearray(source.read_bytes())
    pe=u32(data,0x3c);opt=pe+24
    sections=opt+struct.unpack_from('<H',data,pe+20)[0]
    count=struct.unpack_from('<H',data,pe+6)[0]
    directory=opt+(112 if arch=='x64' else 96)
    offsets=[0x3c,pe+8,opt+60,directory,directory+4]+[sections+s*40+f for s in range(count) for f in [8,12,16,20]]
    for _ in range(rng.randint(1,4)):
        if rng.randrange(4)==0:
            offset=rng.randrange(len(data));data[offset]^=rng.randrange(1,256)
        else:
            offset=rng.choice(offsets)
            struct.pack_into('<I',data,offset,rng.choice([0,1,39,40,511,512,513,0x1000,0x7fffffff,0xffffffff,rng.getrandbits(32)]))
    if i%5==0:data=data[:rng.randrange(len(data)+1)]
    dll=a.work_dir/f'case-{i:04d}.dll';dll.write_bytes(data)
    row={'case':i,'arch':arch,'variant':variant,'input_sha256':hashlib.sha256(data).hexdigest(),'runs':[]}
    for binary in ['bald','bald-pe']:
        image=a.work_dir/'output.exe';sentinel=b'previous output remains intact';image.write_bytes(sentinel)
        argv=[str(a.candidate/binary),'--no-fork','--threads=1','-m','i386pep' if arch=='x64' else 'i386pe','-e','entry' if arch=='x64' else '_entry','--subsystem','console','--disable-auto-import',str(a.fixtures/arch/'root.obj'),str(dll),'-o',str(image)]
        r=subprocess.run(argv,capture_output=True,timeout=10,preexec_fn=limits,env=dict(os.environ,BALD_CACHE='0'))
        assert r.returncode>=0 and b'panicked' not in r.stderr,(i,binary,r.returncode,r.stderr)
        if r.returncode:
            assert image.read_bytes()==sentinel,(i,binary,'failed link modified output')
            report['rejected']+=1
        else:report['accepted']+=1
        row['runs'].append({'frontend':binary,'exit':r.returncode,'stderr':r.stderr.decode(errors='replace')})
    report['results'].append(row)
    if (i+1)%128==0:
        print(i+1,'mutation cases checked',flush=True)
        a.output.write_text(json.dumps(report,indent=2)+'\n')
a.output.write_text(json.dumps(report,indent=2)+'\n')
print('complete:',report['accepted'],'accepted and',report['rejected'],'rejected links; no crashes/hangs or output damage',flush=True)
