import subprocess, pathlib, json, os
ROOT=pathlib.Path('/tmp/bald-resume-pcrel')
forms={'jal':('R_RISCV_JAL','.4byte 0x000000ef'),'branch':('R_RISCV_BRANCH','.4byte 0x00000063'),'cb':('R_RISCV_RVC_BRANCH','.2byte 0xc101'),'cj':('R_RISCV_RVC_JUMP','.2byte 0xa001'),'word':('R_RISCV_32_PCREL','.4byte 0')}
rows=[]
for arch in ['riscv32','riscv64']:
 for form,(rtype,insn) in forms.items():
  for vis in ['default','weak','hidden','protected','absolute','debug']:
   name=f'{arch}-{form}-{vis}'
   body=f'.text\n.option norvc\n.globl caller\n.type caller,@function\ncaller:\n.reloc ., {rtype}, callee\n{insn}\nret\n'
   if vis=='debug': body=f'.text\n.globl caller\ncaller: ret\n.section .debug_info,"",@progbits\n.reloc ., {rtype}, callee\n{insn}\n'
   if vis=='absolute':
    body+='.globl callee\ncallee=0x1010\n'
   else:
    body+='\n.text\n.globl callee\n.type callee,@function\n'
    if vis in ['weak','hidden','protected']: body+=f'.{vis} callee\n'
    body+='callee: li a0,42\nret\n'
   src=ROOT/(name+'.s');src.write_text(body)
   obj=src.with_suffix('.o')
   subprocess.run(['clang','-target',arch+'-linux-gnu','-c',str(src),'-o',str(obj)],check=True,capture_output=True)
   modes=[['-shared'],['-pie']] if vis=='absolute' else [['-shared']]
   for mode in modes:
    result={}
    for label,exe in [('base',ROOT/'base/bald'),('gnu','riscv64-linux-gnu-ld'),('lld','ld.lld')]:
     out=ROOT/(name+'-'+label+mode[0]+'.elf')
     cmd=[str(exe),'-m','elf'+arch[5:]+'lriscv',*mode,'-e','caller','-o',str(out),str(obj)]
     p=subprocess.run(cmd,capture_output=True,env={**os.environ,'BALD_CACHE':'0'},timeout=10)
     result[label]={'code':p.returncode,'stderr':p.stderr.decode()}
    rows.append({'case':name,'mode':mode,'result':result})
    print(name,mode[0],{k:v['code'] for k,v in result.items()},flush=True)
(ROOT/'before.json').write_text(json.dumps(rows,indent=2)+'\n')
