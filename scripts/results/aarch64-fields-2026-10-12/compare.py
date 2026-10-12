"""Compare AArch64 checked fields with GNU/LLD and reproduce old misaddressing."""
import argparse,hashlib,json,os,subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__);p.add_argument('baseline',type=Path);p.add_argument('candidate',type=Path);p.add_argument('--work-dir',type=Path,required=True);p.add_argument('--output',type=Path,required=True);a=p.parse_args();a.work_dir.mkdir(parents=True,exist_ok=True)
env=dict(os.environ,BALD_CACHE='0');rows=[];runtime=[]
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def run(argv):return subprocess.run(list(map(str,argv)),env=env,capture_output=True,text=True,timeout=10)
def compile(target,name,source):
 f=a.work_dir/(name+'.s');f.write_text(source);o=f.with_suffix('.o');r=run(['clang',f'--target={target}-linux-gnu','-c',f,'-o',o]);assert r.returncode==0,r.stderr;return o
forms=[]
for part in range(3):
 limit=1<<(16*(part+1));forms.append((f'R_AARCH64_MOVW_UABS_G{part}',f'movz x17,0,lsl {16*part}',[(0,0),(limit-1,0),(limit,-1),(limit-1,1),(limit,0),(0,-1)],lambda v,limit=limit:0<=v<limit))
for bits,scale,insn in [(16,2,'ldrh w17,[x3]'),(32,4,'ldr w17,[x3]'),(64,8,'ldr x17,[x3]'),(128,16,'ldr q17,[x3]')]:
 forms.append((f'R_AARCH64_LDST{bits}_ABS_LO12_NC',insn,[(0,0),(4096-scale,0),(1<<40,scale),(-scale,0),(scale-1,1),(0,scale//2),(scale,-1),(-scale,1)],lambda v,scale=scale:v%scale==0))
for part,suffix in [(0,'_NC'),(1,'_NC'),(2,'_NC'),(3,'')]:forms.append((f'R_AARCH64_MOVW_UABS_G{part}{suffix}',f'movk x17,0,lsl {16*part}',[(-1,0),(0x123456789abcdef0,0)],lambda v:True))
linkers={'base':a.baseline,'cand':a.candidate,'lld':Path('ld.lld'),'gnu':Path('aarch64-linux-gnu-ld')}
def link(arm,target,inputs,out):return run([linkers[arm],*(['--no-fork','--threads=1']if arm in ['base','cand']else ['-EB']if target=='aarch64_be'and arm=='gnu'else []),*inputs,'-o',out])
for target in ['aarch64','aarch64_be']:
 for reloc,insn,values,valid in forms:
  for number,(value,addend)in enumerate(values):
   name=f'{target}-{reloc}-{number}';obj=compile(target,name,f'.text\n.globl _start\n_start:\n.reloc .,{reloc},value+({addend})\n{insn}\n');definition=compile(target,name+'-def',f'.globl value\n.set value,{value}\n')
   for arm in linkers:
    out=a.work_dir/(name+'-'+arm+'.elf');r=link(arm,target,[obj,definition],out);expected=valid(value+addend)
    assert (r.returncode==0)==(True if arm=='base'else expected),(name,arm,r.stderr)
    rows.append({'target':target,'relocation':reloc,'symbol':value,'addend':addend,'arm':arm,'expected_valid':expected,'status':r.returncode,'stderr':r.stderr,'output_sha256':sha(out)if r.returncode==0 else None})
 for kind in ['misaligned','aligned','mov-overflow','mov-full']:
  if kind.startswith('mov'):
   body='movz x0,0\n'if kind=='mov-overflow'else'movz x0,0\n.reloc .,R_AARCH64_MOVW_UABS_G1,value\nmovk x0,0,lsl 16\n'
   reloc='R_AARCH64_MOVW_UABS_G0'if kind=='mov-overflow'else'R_AARCH64_MOVW_UABS_G0_NC'
   src=f'.text\n.globl _start\n_start:\n.reloc .,{reloc},value\n{body}lsr x0,x0,16\nmov x8,93\nsvc 0\n.globl value\n.set value,65578\n';expected=1
  else:
   src='.text\n.globl _start\n_start:adrp x1,value\nldr w0,[x1,:lo12:value]\nmov x8,93\nsvc 0\n.data\n.balign 4\n.byte 1\n'+('.balign 4\n'if kind=='aligned'else'')+'.globl value\nvalue:.word 42\n';expected=42
  obj=compile(target,target+'-runtime-'+kind,src)
  for arm in linkers:
   out=a.work_dir/f'{target}-runtime-{kind}-{arm}.elf';r=link(arm,target,[obj],out);invalid=kind in ['misaligned','mov-overflow']
   assert (r.returncode==0)==(arm=='base'or not invalid),(target,kind,arm,r.stderr)
   code=None
   if r.returncode==0:
    qemu='qemu-aarch64_be-static'if target=='aarch64_be'else'qemu-aarch64-static';execution=run([qemu,out]);code=execution.returncode
    assert (code!=expected if invalid else code==expected),(target,kind,arm,code)
   runtime.append({'target':target,'case':kind,'arm':arm,'link_status':r.returncode,'execution_status':code,'expected':expected})
report={'binary_sha256':{arm:sha(binary)for arm,binary in [('base',a.baseline),('cand',a.candidate)]},'rows':rows,'runtime':runtime,'input_sha256':{f.name:sha(f)for f in a.work_dir.iterdir()if f.suffix in ['.s','.o']},'scope':'Both byte orders; late-bound absolute symbols plus addends; GNU and LLD controls; two wrong-result reproductions and valid runtime controls.'}
a.output.write_text(json.dumps(report,indent=2)+'\n');print(len(rows),'link comparisons and',len(runtime),'runtime/link outcomes passed.')
