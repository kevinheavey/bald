from pathlib import Path
import subprocess,json,os,resource
p=Path('/tmp/bald-pcrel-imports/runtime');p.mkdir(exist_ok=True)
def command(argv, expected=0):
 r=subprocess.run(list(map(str,argv)),capture_output=True,text=True,timeout=20)
 assert r.returncode==expected,(argv,r.returncode,r.stderr)
 return r
def no_core(): resource.setrlimit(resource.RLIMIT_CORE,(0,0))
provider='''.text
.option norvc
.option pic
.globl func
.type func,@function
func: li a0,42
ret
.globl func_addr
.type func_addr,@function
func_addr: la a0,func
ret
.globl read_data
.type read_data,@function
read_data: la a0,data
lw a0,0(a0)
ret
.globl data_addr
.type data_addr,@function
data_addr: la a0,data
ret
.data
.globl data
.type data,@object
.size data,4
data: .word 42
'''
(p/'provider.s').write_text(provider)
command(['clang','-target','riscv64-linux-gnu','-c',p/'provider.s','-o',p/'provider.o'])
command(['ld.lld','-m','elf64lriscv','-shared','-soname','libprovider.so',p/'provider.o','-o',p/'libprovider.so'])
forms={
'address':'lla s0,func\njalr ra,s0,0\nli t0,42\nbne a0,t0,bad\ncall func_addr\nbne a0,s0,bad\nli a0,42',
'copy':'lla s0,data\nlw a0,0(s0)\nli t0,42\nbne a0,t0,bad\nli t0,43\nsw t0,0(s0)\ncall read_data\nli t0,43\nbne a0,t0,bad\ncall data_addr\nbne a0,s0,bad\nli a0,42',
'jal':'jal ra,func',
'word-data':'lla t0,field\nlw t1,0(t0)\nadd t0,t0,t1\nlw a0,0(t0)',
'word-function':'lla t0,field\nlw t1,0(t0)\nadd t0,t0,t1\njalr ra,t0,0',
}
rows=[]
for name,body in forms.items():
 source='.text\n.option norvc\n.globl _start\n_start:\n'+body+'\nli a7,93\necall\nbad: li a0,1\nli a7,93\necall\n'
 if name.startswith('word'):
  source+='\n.data\nfield:\n.reloc .,R_RISCV_32_PCREL,'+('func' if name.endswith('function') else 'data')+'\n.word 0\n'
 src=p/(name+'.s');src.write_text(source)
 obj=src.with_suffix('.o');command(['clang','-target','riscv64-linux-gnu','-c',src,'-o',obj])
 for mode in ['exe','pie']:
  for arm in ['base','cand']:
   output=p/(name+'-'+mode+'-'+arm+'.elf')
   linker=Path('/tmp/bald-pcrel-imports')/('cand-3' if arm=='cand' else arm)/'bald'
   flags=['--dynamic-linker=/lib/ld-linux-riscv64-lp64d.so.1','-rpath',str(p),'-e','_start']
   if mode=='pie':flags+=['-pie']
   command([linker,*flags,obj,p/'libprovider.so','-o',output])
   r=subprocess.run(['qemu-riscv64-static','-L','/usr/riscv64-linux-gnu',str(output)],capture_output=True,text=True,timeout=20,preexec_fn=no_core)
   assert (r.returncode==42)==(arm=='cand'),(name,mode,arm,r.returncode,r.stderr)
   rows.append({'case':name,'mode':mode,'arm':arm,'exit_code':r.returncode})
Path('/tmp/bald-pcrel-imports/runtime.json').write_text(json.dumps(rows,indent=2)+'\n')
print('20 QEMU checks passed: all 10 candidate executables return 42; the 10 baseline executables fail. Copies and canonical function pointers agree with the provider.')
