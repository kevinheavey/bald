#!/usr/bin/env python3
"""Cross-link catch/unwind identities against the original linker and LLVM."""
import argparse, hashlib, json, os, struct, subprocess
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('baseline');p.add_argument('candidate');p.add_argument('--output',type=Path,default=Path('/tmp/bald-macho-icf-eh-validation'))
a=p.parse_args();a.output.mkdir(exist_ok=True)
r={'scope':'arm64 and x86_64 Mach-O cross links; native macOS execution unavailable',
   'build_sha256':{'base':hashlib.sha256(Path(a.baseline).read_bytes()).hexdigest(),
                   'cand':hashlib.sha256(Path(a.candidate).read_bytes()).hexdigest()},'cases':[]}
def run(argv):
 v=subprocess.run(argv,capture_output=True,text=True,env=dict(os.environ,BALD_CACHE='0'))
 assert v.returncode==0,(argv,v.stderr)
 return v.stdout
for arch in ('arm64','x86_64'):
 d=a.output/arch;d.mkdir(exist_ok=True)
 def compile(name,source,flags=()):
  src=d/name;src.write_text(source);obj=src.with_suffix('.o')
  run(['clang++','-target',arch+'-apple-macos11','-O2',*flags,'-c',str(src),'-o',str(obj)])
  return obj
 separate=[]
 for name,tag in [('a','A'),('b','B'),('c','A'),('d','A'),('e','A')]:
  decl=f'struct {tag} {{int value;}};'
  if name in ('d','e'):decl='namespace{'+decl+'}'
  separate.append(compile(name+'.cpp',decl+f'void may_throw(int); __attribute__((visibility("hidden"))) int {name}(int x){{try{{may_throw(x);}}catch(const {tag}&v){{return v.value;}}return 0;}}'))
 for name,first,second in [('fa','A','B'),('fb','B','A'),('fc','A','B')]:
  separate.append(compile(name+'.cpp',f'struct A{{int value;}};struct B{{int value;}};void may_throw(int);__attribute__((visibility("hidden"))) int {name}(int x){{try{{may_throw(x);}}catch(const {first}&v){{return v.value;}}catch(const {second}&v){{return v.value+1;}}return 0;}}'))
 source='struct A{int value;};struct B{int value;};void may_throw(int);\n'
 for name,tag in [('a','A'),('b','B'),('c','A')]:source+=f'__attribute__((visibility("hidden"))) int {name}(int x){{try{{may_throw(x);}}catch(const {tag}&v){{return v.value;}}return 0;}}\n'
 for name in ('a','b','c'):source+=f'__attribute__((visibility("hidden"))) int w{name}(int x){{return {name}(x);}}\n'
 source+='int tail(int x){return x+7;}\n'
 combined=[compile('combined.cpp',source,('-fno-inline',))]
 source='.section __TEXT,__text,regular,pure_instructions\n.subsections_via_symbols\n'
 for name in ('a','b','c','d'):source+=f'.globl _{name}\n.private_extern _{name}\n_{name}:\nret\n'
 source+='.section __LD,__compact_unwind,regular,debug\n.p2align 3\n'
 for name,personality,encoding in [('a','pa',0x02000000),('b','pb',0x02000000),('c','pa',0x02000000),('d','pa',0x04000000 if arch=='arm64' else 0x01000000)]:
  source+=f'.quad _{name}\n.long {4 if arch=="arm64" else 1}\n.long {encoding}\n.quad _{personality}\n.quad 0\n'
 frames=[compile('frames.s',source)]
 for case,inputs in [('separate',separate),('combined',combined),('frames',frames)]:
  for arm,linker,mode in [('baseline',a.baseline,'--icf=all'),('candidate',a.candidate,'--icf=all'),('candidate',a.candidate,'-O1'),('llvm','ld64.lld','--icf=all')]:
   out=d/f'{case}-{arm}-{mode.replace("-","")}.dylib'
   run([linker,*(['--no-fork'] if arm!='llvm' else []),'-dylib','-install_name','/usr/lib/icf-validation.dylib','-arch',arch,'-platform_version','macos','11','11','-undefined','dynamic_lookup',mode,*map(str,inputs),'-o',str(out)])
   syms=run(['llvm-nm','-P','--defined-only',str(out)]);out.with_suffix('.nm').write_text(syms)
   addresses={line.split()[0]:int(line.split()[2],16) for line in syms.splitlines()}
   checks=[]
   def check(x,y,same):checks.append((x,y,same,addresses[x]==addresses[y]))
   if case=='frames':
    check('_a','_c',True);check('_a','_b',False);check('_a','_d',False)
   else:
    check('__Z1ai','__Z1ci',True);check('__Z1ai','__Z1bi',False)
    if case=='separate':
     check('__Z1di','__Z1ei',False);check('__Z1ai','__Z1di',False)
     check('__Z2fai','__Z2fci',True);check('__Z2fai','__Z2fbi',False)
    else:
     check('__Z2wai','__Z2wci',True);check('__Z2wai','__Z2wbi',False)
   # LLVM retains matching handlers from one TU conservatively; require
   # its separation of different identities, while Bald must also fold matches.
   if arm=='llvm' and case=='combined':checks=[row for row in checks if not row[2]]
   ok=all(want==got for _,_,want,got in checks)
   if arm=='baseline':assert not ok,(arch,case,checks)
   else:assert ok,(arch,case,arm,mode,checks)
   signature_slots=None
   if arm=='candidate':
    data=out.read_bytes();at=32;signature=None
    for _ in range(struct.unpack_from('<I',data,16)[0]):
     command,length=struct.unpack_from('<II',data,at)
     if command==0x1d:signature=struct.unpack_from('<I',data,at+8)[0]
     at+=length
    assert signature is not None
    directory=signature+struct.unpack_from('>I',data,signature+16)[0]
    hash_offset=struct.unpack_from('>I',data,directory+16)[0]
    signature_slots=struct.unpack_from('>I',data,directory+28)[0]
    limit=struct.unpack_from('>I',data,directory+32)[0];page=1<<data[directory+39]
    for index in range(signature_slots):
     digest=hashlib.sha256(data[index*page:min((index+1)*page,limit)]).digest()
     stored=directory+hash_offset+index*32
     assert data[stored:stored+32]==digest,(arch,case,mode,'code signature',index)
   r['cases'].append(dict(arch=arch,case=case,arm=arm,mode=mode,correct=ok,checks=checks,signature_slots_verified=signature_slots))
(a.output/'validation.json').write_text(json.dumps(r,indent=2)+'\n')
print('Validated',len(r['cases']),'cross-link cases; original fails, candidate and LLVM pass.')
