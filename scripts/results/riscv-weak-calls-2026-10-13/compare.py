"""Check resolved zero calls against GNU/LLD and execute weak-call controls."""
import argparse,hashlib,json,os,subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__);p.add_argument('baseline',type=Path);p.add_argument('candidate',type=Path);p.add_argument('--work-dir',type=Path,required=True);p.add_argument('--output',type=Path,required=True);a=p.parse_args();a.work_dir.mkdir(parents=True,exist_ok=True)
env=dict(os.environ,BALD_CACHE='0');env.pop('LD_LIBRARY_PATH',None);env.pop('LD_PRELOAD',None);linkers={'base':a.baseline,'cand':a.candidate,'gnu':Path('riscv64-linux-gnu-ld'),'lld':Path('ld.lld')};report={'rows':[],'runtime':[],'binary_sha256':{arm:hashlib.sha256(f.read_bytes()).hexdigest()for arm,f in [('base',a.baseline),('cand',a.candidate)]}}
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def run(argv):return subprocess.run(list(map(str,argv)),env=env,capture_output=True,text=True,timeout=10)
def compile(bits,name,source):
 f=a.work_dir/(name+'.s');f.write_text(source);obj=f.with_suffix('.o');r=run(['clang',f'--target=riscv{bits}-linux-gnu','-c',f,'-o',obj]);assert r.returncode==0,r.stderr;return obj
def link(arm,bits,inputs,out,start,relax):return run([linkers[arm],*(['--no-fork','--threads=1']if arm in ['base','cand']else ['-m','elf32lriscv']if arm=='gnu'and bits==32 else []),'-static',f'-Ttext={start}',relax,*inputs,'-o',out])
for bits in [32,64]:
 for reloc in ['R_RISCV_CALL','R_RISCV_CALL_PLT']:
  for start in ['0x10000','0x90000000']:
   for weak in [False,True]:
    for kind in ['missing','strong-zero','weak-zero','strong-cancel','weak-cancel']:
     value=65536 if kind.endswith('cancel')else 0;name=f'{bits}-{reloc}-{start}-{weak}-{kind}'
     obj=compile(bits,name,f'.text\n.option norvc\n.globl _start\n'+('.weak'if weak else'.globl')+f' func\n_start:\n.reloc .,{reloc},func-{value}\n.word 0x00000297\n.word 0x000280e7\n')
     inputs=[obj]
     if kind!='missing':inputs.append(compile(bits,name+'-def',('.weak'if kind.startswith('weak-')else'.globl')+f' func\n.type func,@function\n.set func,{value}\n'))
     expected=weak if kind=='missing'else bits==32 or start=='0x10000'
     for relax in ['--relax','--no-relax']:
      for arm in linkers:
       out=a.work_dir/f'{name}-{relax}-{arm}.elf';r=link(arm,bits,inputs,out,start,relax)
       old_accepts=arm=='base'and weak and kind!='missing'and not expected
       assert (r.returncode==0)==(expected or old_accepts),(name,relax,arm,r.stderr)
       report['rows'].append({'bits':bits,'relocation':reloc,'start':start,'weak_reference':weak,'definition':kind,'relaxation':relax,'arm':arm,'expected_valid':expected,'status':r.returncode,'stderr':r.stderr,'output_sha256':sha(out)if r.returncode==0 else None})
  for absent in [False,True]:
   # Absolute %hi/%lo materializes the weak pointer without a far PC-relative access.
   source=f'.text\n.option norvc\n.globl _start\n.weak func\n_start:lui a0,%hi(func)\naddi a0,a0,%lo(func)\nbeqz a0,skip\n.reloc .,{reloc},func\n.word 0x00000297\n.word 0x000280e7\nli a7,93\necall\nskip:li a0,42\nli a7,93\necall\n'
   name=f'{bits}-{reloc}-runtime-{absent}';obj=compile(bits,name,source);inputs=[obj]
   if not absent:inputs.append(compile(bits,name+'-def','.text\n.weak func\n.type func,@function\nfunc:li a0,42\nret\n'))
   start='0x90000000'if absent else'0x10000'
   for relax in ['--relax','--no-relax']:
    for arm in linkers:
     out=a.work_dir/f'{name}-{relax}-{arm}.elf';r=link(arm,bits,inputs,out,start,relax);assert r.returncode==0,(out,r.stderr)
     execution=run([f'qemu-riscv{bits}-static',out]);assert execution.returncode==42,(out,execution.returncode,execution.stderr)
     report['runtime'].append({'bits':bits,'relocation':reloc,'missing':absent,'relaxation':relax,'arm':arm,'result':execution.returncode,'output_sha256':sha(out)})
report['input_sha256']={f.name:sha(f)for f in a.work_dir.iterdir()if f.suffix in ['.s','.o']};a.output.write_text(json.dumps(report,indent=2)+'\n');print(len(report['rows']),'link comparisons and',len(report['runtime']),'runtime executions passed.')
