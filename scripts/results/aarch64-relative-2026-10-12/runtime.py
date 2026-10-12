#!/usr/bin/env python3
import json, os, resource, subprocess
from pathlib import Path
P=Path('/tmp/bald-aarch64-relative'); W=P/'runtime';W.mkdir(exist_ok=True)
BINS={'base':P/'base-integrated/bald','cand':P/'cand-13/bald'}
rows=[]
def run(cmd,check=True):
 r=subprocess.run(list(map(str,cmd)),capture_output=True,text=True,timeout=30,env={**os.environ,'BALD_CACHE':'0'},preexec_fn=lambda:resource.setrlimit(resource.RLIMIT_CORE,(0,0)))
 if check: assert r.returncode==0,(cmd,r)
 return r
def compile(name,source):
 s=W/(name+'.s');s.write_text(source);o=s.with_suffix('.o');run(['clang','-target','aarch64-linux-gnu','-c',s,'-o',o]);return o
provider=compile('provider','''
.text
.globl func,func_addr,data_addr,read_data
.type func,@function
func: mov w0,42
ret
.type func_addr,@function
func_addr: adrp x0,:got:func
ldr x0,[x0,:got_lo12:func]
ret
.type data_addr,@function
data_addr: adrp x0,:got:data
ldr x0,[x0,:got_lo12:data]
ret
.type read_data,@function
read_data: adrp x0,:got:data
ldr x0,[x0,:got_lo12:data]
ldr w0,[x0]
ret
.data
.globl data
.type data,@object
.size data,4
data: .word 42
''')
lib=W/'libprovider.so';run(['ld.lld','-m','aarch64linux','-shared','-soname',lib.name,provider,'-o',lib])
for bits,field,load in [(16,'.hword 0','ldrsh x20,[x19]'),(32,'.word 0','ldrsw x20,[x19]'),(64,'.xword 0','ldr x20,[x19]')]:
 for symbol in ['func','data']:
  code='blr x20\ncmp w0,42\nb.ne fail\nbl func_addr\ncmp x0,x20\nb.ne fail\n' if symbol=='func' else 'ldr w0,[x20]\ncmp w0,42\nb.ne fail\nbl data_addr\ncmp x0,x20\nb.ne fail\nmov w0,43\nstr w0,[x20]\nbl read_data\ncmp w0,43\nb.ne fail\n'
  obj=compile(f'word{bits}-{symbol}',f'.text\n.globl _start\n_start: adr x19,field\n{load}\nadd x20,x19,x20\n{code}mov w0,42\nb exit\nfail:mov w0,7\nexit:mov x8,93\nsvc 0\n.data\nfield:\n.reloc .,R_AARCH64_PREL{bits},{symbol}\n{field}\n')
  for mode in ['exe','pie']:
   for arm,linker in BINS.items():
    out=W/f'word{bits}-{symbol}-{mode}-{arm}.elf';link=run([linker,'--no-fork','--threads=1','-z','max-page-size=4096',*(['-pie']if mode=='pie'else ['--no-pie']),'--dynamic-linker=/lib/ld-linux-aarch64.so.1','-rpath',W,'-e','_start',obj,lib,'-o',out],False)
    if link.returncode!=0:
     assert arm=='base' and bits==16 and mode=='exe'
     rows.append(dict(case=f'word{bits}-{symbol}-{mode}',arm=arm,expected=42,stage='link',code=link.returncode,stderr=link.stderr))
     continue
    r=run(['qemu-aarch64-static','-L','/usr/aarch64-linux-gnu',out],False)
    rows.append(dict(case=f'word{bits}-{symbol}-{mode}',arm=arm,expected=42,code=r.returncode,stdout=r.stdout,stderr=r.stderr))
    assert (r.returncode==42)==(arm=='cand'),rows[-1]
for form,rtype,inst in [('cond','R_AARCH64_CONDBR19','0x54000000'),('test','R_AARCH64_TSTBR14','0x36000000')]:
 obj=compile('shared-'+form,f'.text\n.globl caller,func\n.type caller,@function\ncaller:cmp w0,w0\n.reloc ., {rtype},func\n.inst {inst}\nmov w0,1\nret\n.type func,@function\nfunc:mov w0,42\nret\n')
 override=compile('override','.text\n.globl func\n.type func,@function\nfunc:mov w0,99\nret\n')
 preload=W/'override.so';run(['ld.lld','-m','aarch64linux','-shared',override,'-o',preload])
 client=compile('caller-client','.text\n.globl _start\n_start:mov w0,0\nbl caller\nmov x8,93\nsvc 0\n')
 for arm,linker in BINS.items():
  shared=W/f'lib-{form}-{arm}.so';run([linker,'--no-fork','--threads=1','-z','max-page-size=4096','-shared','-soname',shared.name,obj,'-o',shared])
  out=W/f'caller-{form}-{arm}.elf';run(['ld.lld','-m','aarch64linux','--dynamic-linker=/lib/ld-linux-aarch64.so.1','-rpath',W,'-e','_start',client,shared,'-o',out])
  for replacement in [False,True]:
   r=run(['qemu-aarch64-static','-L','/usr/aarch64-linux-gnu',*(['-E','LD_PRELOAD='+str(preload)]if replacement else []),out],False)
   expected=99 if replacement else 42
   rows.append(dict(case=form+('-replacement'if replacement else '-local'),arm=arm,expected=expected,code=r.returncode,stdout=r.stdout,stderr=r.stderr))
   assert r.returncode==(99 if arm=='cand'and replacement else 42),rows[-1]
(P/'runtime.json').write_text(json.dumps(rows,indent=2)+'\n')
print('Recorded',len(rows),'checks: twelve baseline address failures/refusals, twelve corrected executions, and eight interposition executions.')
