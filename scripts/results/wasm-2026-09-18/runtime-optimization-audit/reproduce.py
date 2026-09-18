#!/usr/bin/env python3
"""Emit small native/Wasm binaries showing the optimization audit findings."""
from pathlib import Path
import argparse
import subprocess
import os
import shutil
parser = argparse.ArgumentParser(description=__doc__)
for name in ['bald', 'wasm', 'helper', 'llvm-bin', 'wasm-dis', 'output']:
    parser.add_argument('--' + name, required=True, type=Path)
a = parser.parse_args()

root=a.output.resolve(); root.mkdir(parents=True, exist_ok=True)
bald=a.bald.resolve(); helper=a.helper.resolve()
lib=(a.llvm_bin/'../lib/libLTO.so').resolve()
env=os.environ.copy(); env.pop('BALD_LTO_WORKER', None)
def run(*args):
 p=subprocess.run(list(map(str,args)),capture_output=True,text=True,env=env)
 if p.returncode: raise RuntimeError(f'{args}: {p.stderr}')
 return p.stdout
for mode in ['full','thin']:
 for kind in ['any','largest']:
  objects=[]
  for i in range(3):
   ir='target triple = "x86_64-pc-windows-msvc"\n'
   if i<2: ir+=f'$group = comdat {kind}\ndefine weak_odr i32 @group() comdat {{ ret i32 41 }}\n'
   else: ir+='declare i32 @group()\ndefine i32 @answer() { %a=call i32 @group()\n%b=add i32 %a, 1\nret i32 %b }\n'
   source=root/f'{mode}-{kind}-{i}.ll';source.write_text(ir); obj=source.with_suffix('.bc');objects.append(obj)
   run(a.llvm_bin/'clang','--target=x86_64-pc-windows-msvc','-c','-O2',f'-flto={mode}',source,'-o',obj)
  out=root/f'{mode}-{kind}.dll'
  run(bald,'--no-fork','-shared','-o',out,'/nodefaultlib','/export:answer',f'--lto-worker={helper}',f'--lto-library={lib}',*objects)
  (out.with_suffix('.asm')).write_text(run(a.llvm_bin/'llvm-objdump','-d',out))
source=root/'internalize.c';source.write_text('__attribute__((noinline)) int secret(int x){return x*x;} int answer(void){return secret(7);}\n')
obj=source.with_suffix('.bc');run(a.llvm_bin/'clang','--target=x86_64-pc-windows-msvc','-c','-O2','-flto=full',source,'-o',obj)
for linker in ['bald','lld']:
 out=root/f'internalize-{linker}.dll'
 if linker=='bald': run(bald,'--no-fork','-shared','-o',out,'/nodefaultlib','/export:answer',f'--lto-worker={helper}',f'--lto-library={lib}',obj)
 else:run(a.llvm_bin/'lld-link','/dll','/noentry','/nodefaultlib','/export:answer',f'/out:{out}',obj)
 out.with_suffix('.asm').write_text(run(a.llvm_bin/'llvm-objdump','-d',out))
for p in root.glob('*.asm'): print(p.name+'\n'+p.read_text())

legacy=root/'legacy';legacy.mkdir(exist_ok=True)
shutil.copy2(a.wasm.resolve(),legacy/'bald-wasm')
objects=[]
for i,ir in enumerate(['define i32 @calc() { ret i32 42 }\ndefine i32 @target() { ret i32 1 }', 'declare i32 @calc()\ndefine i32 @answer() { %a = call i32 @calc()\nret i32 %a }', 'define i32 @__wrap_target() { ret i32 99 }']):
 source=root/f'wasm-{i}.ll';source.write_text('target triple = "wasm32-unknown-unknown"\n'+ir+'\n');obj=source.with_suffix('.bc');objects.append(obj)
 run(a.llvm_bin/'clang','--target=wasm32','-c','-O2','-flto=full',source,'-o',obj)
for helper_enabled in [False,True]:
 out=root/f'wrap-{helper_enabled}.wasm'
 args=[legacy/'bald-wasm','--no-entry','--export=answer','--wrap=target',f'--lto-library={lib}',*objects,'-o',out]
 if helper_enabled:args.append(f'--lto-worker={helper}')
 run(*args)
 wat=run(a.wasm_dis,out)
 out.with_suffix('.wat').write_text(wat)
 print(out.name+'\n'+wat)
