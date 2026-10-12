#!/usr/bin/env python3
"""Release branch-binding matrix and actual glibc-loader interposition checks."""
import argparse, hashlib, json, resource, subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('baseline',type=Path);p.add_argument('candidate',type=Path)
p.add_argument('--work-dir',type=Path,required=True);p.add_argument('--sysroot',type=Path,required=True)
a=p.parse_args();a.work_dir.mkdir(parents=True,exist_ok=True)
bins={'base':str(a.baseline.resolve()),'cand':str(a.candidate.resolve()),'lld':'ld.lld-18'}
short=[('R_LARCH_B16','beq $zero,$zero,func\n'),('R_LARCH_B21','beqz $zero,func\n')]
long=[('R_LARCH_B26','b func\n'),('R_LARCH_CALL36','.reloc .,R_LARCH_CALL36,func\npcaddu18i $t0,0\njirl $zero,$t0,0\n')]
report={'bindings':[],'alignment':[],'runtime':[]}
def run(argv,**kwargs):
 return subprocess.run(list(map(str,argv)),capture_output=True,text=True,timeout=20,**kwargs)
def compile(name,source,bits=64):
 src=a.work_dir/(name+'.s');src.write_text(source);obj=src.with_suffix('.o')
 out=run(['clang',f'--target=loongarch{bits}-linux-gnu','-c',src,'-o',obj]);assert out.returncode==0,out.stderr
 return obj
def link(arm,name,objects,flags):
 image=a.work_dir/name
 image.parent.mkdir(parents=True,exist_ok=True)
 result=run([bins[arm],*(['--no-fork','--threads=1']if arm!='lld'else []),*flags,*objects,'-o',image])
 return image,result
def sym(image,name):
 text=run(['llvm-readelf-18','-sW',image]).stdout
 return int(next(line.split()[1] for line in text.splitlines() if len(line.split())>=8 and line.split()[-1]==name),16)
def section(image,name):
 for line in run(['llvm-readelf-18','-SW',image]).stdout.splitlines():
  fields=line.split()
  if name in fields:return int(fields[fields.index(name)+2],16)
 return None
def read(image,address,length):
 for line in run(['llvm-readelf-18','-lW',image]).stdout.splitlines():
  if line.strip().startswith('LOAD'):
   fields=line.split();off,va,size=[int(fields[i],16) for i in [1,2,4]]
   if va<=address and address+length<=va+size:
    return image.read_bytes()[off+address-va:off+address-va+length]
 raise AssertionError((image,address,length))
def target(image,label,rtype):
 place=sym(image,label);data=read(image,place,8 if rtype=='R_LARCH_CALL36'else 4);word=int.from_bytes(data[:4],'little')
 def signed(v,bits):return v-(1<<bits) if v&(1<<(bits-1))else v
 if rtype=='R_LARCH_B16':d=signed(word>>10&65535,16)*4
 elif rtype=='R_LARCH_B21':d=signed((word&31)<<16|(word>>10&65535),21)*4
 elif rtype=='R_LARCH_B26':d=signed((word&1023)<<16|(word>>10&65535),26)*4
 else:d=signed(word>>5&1048575,20)*(1<<18)+signed(int.from_bytes(data[4:],'little')>>10&65535,16)*4
 return place+d
def record(kind,name,bits,rtype,body,objects,flags,expected_plt):
 for arm in bins:
  image,out=link(arm,name+'-'+arm+'.elf',objects,flags)
  row=dict(kind=kind,name=name,bits=bits,rtype=rtype,arm=arm,status=out.returncode,stderr=out.stderr)
  if out.returncode==0:
   row['target']=target(image,'caller',rtype);plt=section(image,'.plt')
   row['plt_entry']=plt+32 if plt is not None else None
   row['expected']=row['plt_entry'] if expected_plt else sym(image,'func')
   row['has_jump_slot']='R_LARCH_JUMP_SLOT' in run(['llvm-readelf-18','-rW',image]).stdout
  if arm!='base':
   assert out.returncode==0,row
   assert row['target']==row['expected'] and row['has_jump_slot']==expected_plt,row
  report['bindings'].append(row)
for bits in [32,64]:
 for rtype,body in short:
  for binding,visibility,flags,plt in [('default','',['-shared'],True),('symbolic','',['-shared','-Bsymbolic'],False),('protected','.protected func\n',['-shared'],False),('hidden','.hidden func\n',['-shared'],False)]:
   name=f'la{bits}-{rtype}-{binding}'
   obj=compile(name,f'.text\n.globl func\n.type func,@function\n{visibility}func:jr $ra\n.globl caller\n.type caller,@function\ncaller:{body}',bits)
   record('export',name,bits,rtype,body,[obj],flags,plt)
  for protected in [False,True]:
   provider=compile(f'provider{bits}',f'.text\n.globl func\n.type func,@function\n'+('.protected func\n'if protected else '')+'func:jr $ra\n',bits)
   library,out=link('lld',f'libprovider{bits}.so',[provider],['-shared']);assert out.returncode==0,out.stderr
   for mode in ['--no-pie','-pie']:
    name=f'la{bits}-{rtype}-import-{protected}-{mode}'
    obj=compile(name,f'.text\n.globl caller\ncaller:{body}',bits)
    record('import',name,bits,rtype,body,[obj,library],[mode,'-e','caller'],True)
 anchor=compile(f'anchor{bits}', '.text\n.globl anchor\nanchor:jr $ra\n',bits)
 library,out=link('lld',f'libanchor{bits}.so',[anchor],['-shared']);assert out.returncode==0,out.stderr
 for rtype,body in short+long[:2 if bits==64 else 1]:
  for mode in ['--no-pie','-pie']:
   name=f'la{bits}-{rtype}-weak-{mode}'
   obj=compile(name,f'.text\n.weak func\n.globl caller\ncaller:{body}',bits)
   record('weak',name,bits,rtype,body,[obj,library],[mode,'-e','caller'],True)
for addend in [0,1,2,3,4]:
 obj=compile('align'+str(addend),f'.text\n.globl _start\n_start:\n.reloc .,R_LARCH_CALL36,.+{addend}\npcaddu18i $t0,0\njirl $ra,$t0,0\n')
 for arm in bins:
  image,out=link(arm,'align'+str(addend)+'-'+arm+'.elf',[obj],[])
  row=dict(arm=arm,addend=addend,status=out.returncode,stderr=out.stderr)
  if arm!='base':assert (out.returncode==0)==(addend%4==0),row
  report['alignment'].append(row)
replacement=compile('replacement','.text\n.globl func\n.type func,@function\nfunc:ori $a0,$zero,99\njr $ra\n')
override,out=link('lld','libreplacement.so',[replacement],['-shared','-soname','libreplacement.so']);assert out.returncode==0,out.stderr
client=compile('client','.text\n.globl _start\n_start:bl caller\nori $a7,$zero,93\nsyscall 0\n')
flags=['--dynamic-linker=/lib64/ld-linux-loongarch-lp64d.so.1','-rpath',str(a.work_dir)]
def no_core():resource.setrlimit(resource.RLIMIT_CORE,(0,0))
def execute(name,arm,image,preload,expected):
 command=['qemu-loongarch64-static','-L',a.sysroot]
 if preload:command+=['-E','LD_PRELOAD='+str(override)]
 out=run([*command,image],preexec_fn=no_core)
 row=dict(name=name,arm=arm,preload=preload,status=out.returncode,stderr=out.stderr,expected=expected)
 if arm!='base':assert out.returncode==expected,row
 report['runtime'].append(row)
for rtype,body in short:
 shared=compile('runtime-'+rtype,f'.text\n.globl func\n.type func,@function\nfunc:ori $a0,$zero,42\njr $ra\n.globl caller\n.type caller,@function\ncaller:{body}')
 for arm in bins:
  library,out=link(arm,rtype+'-'+arm+'/libbranch.so',[shared],['-shared','-soname','libbranch.so']);assert out.returncode==0,out.stderr
  image,out=link('lld',f'{rtype}-{arm}-client.elf',[client,library],[*flags,'-rpath',str(library.parent)]);assert out.returncode==0,out.stderr
  execute(rtype,arm,image,False,42);execute(rtype,arm,image,True,99)
for rtype,body in short+long:
 obj=compile('runtime-weak-'+rtype,f'.text\n.weak func\n.globl caller\ncaller:{body}')
 for mode in ['--no-pie','-pie']:
  for arm in bins:
   image,out=link(arm,f'weak-{rtype}-{mode}-{arm}.elf',[client,obj,a.work_dir/'libanchor64.so'],[mode,*flags])
   assert out.returncode==0,out.stderr
   execute(f'weak-{rtype}-{mode}',arm,image,True,99)
addresses=compile('addresses', '.text\n.globl _start\n_start:\nla.pcrel $a0,data\nla.got $a1,data\nla.abs $a2,data\nbne $a0,$a1,fail\nbne $a0,$a2,fail\nld.w $a0,$a0,0\nori $a7,$zero,93\nsyscall 0\nfail:ori $a0,$zero,1\nori $a7,$zero,93\nsyscall 0\n.data\n.globl data\ndata:.word 42\n')
for arm in bins:
 image,out=link(arm,'addresses-'+arm+'.elf',[addresses],[])
 assert out.returncode==0,out.stderr
 execute('addresses',arm,image,False,42)
report['sysroot_sha256']={str(f.relative_to(a.sysroot)):hashlib.sha256(f.read_bytes()).hexdigest() for f in a.sysroot.rglob('*') if f.is_file()}
(a.work_dir/'regressions.json').write_text(json.dumps(report,indent=2)+'\n')
print(f"{len(report['bindings'])} binding links, {len(report['alignment'])} alignment links, {len(report['runtime'])} QEMU executions")
