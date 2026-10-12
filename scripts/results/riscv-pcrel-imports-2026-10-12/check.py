from pathlib import Path
import subprocess,json,os
p=Path('/tmp/bald-pcrel-imports');rows=[]
def compile(arch,name,body):
 s=p/(arch+'-'+name+'.s');s.write_text(body);o=s.with_suffix('.o')
 subprocess.run(['clang','-target',arch+'-linux-gnu','-c',s,'-o',o],check=True,capture_output=True)
 return o
for arch in ['riscv32','riscv64']:
 emu='elf'+arch[5:]+'lriscv'
 provider=compile(arch,'provider','.text\n.globl func\n.type func,@function\nfunc: li a0,42\nret\n.data\n.globl data\n.type data,@object\n.size data,4\ndata: .word 42\n')
 library=p/(arch+'-provider.so')
 subprocess.run(['ld.lld','-m',emu,'-shared','-soname',library.name,provider,'-o',library],check=True,capture_output=True)
 for name,body in [('data','lla a0,data\nlw a0,0(a0)'),('function-address','lla a0,func\njalr a0'),('jal','jal ra,func'),('word','ret\n.data\n.reloc .,R_RISCV_32_PCREL,data\n.word 0')]:
  obj=compile(arch,name,'.text\n.option norvc\n.globl _start\n_start:\n'+body+'\nret\n')
  for mode in ['exe','pie']:
   results={}
   for label,exe in [('base',p/'base/bald'),('cand',p/'cand-3/bald'),('gnu','riscv64-linux-gnu-ld'),('lld','ld.lld')]:
    out=p/(arch+'-'+name+'-'+mode+'-'+label+'.elf')
    cmd=[str(exe),'-m',emu,*(['-pie'] if mode=='pie' else []),'-e','_start',str(obj),str(library),'-o',str(out)]
    r=subprocess.run(cmd,capture_output=True,text=True,env={**os.environ,'BALD_CACHE':'0'})
    results[label]={'code':r.returncode,'stderr':r.stderr}
    if r.returncode==0:results[label]['relocations']=subprocess.check_output(['llvm-readelf','-r',out],text=True)
   rows.append({'arch':arch,'form':name,'mode':mode,'results':results})
   print(arch,name,mode,{k:v['code'] for k,v in results.items()},results['base']['stderr'].strip())
(p/'regressions.json').write_text(json.dumps(rows,indent=2)+'\n')

for row in rows:
 candidate=row['results']['cand']
 assert candidate['code']==0,row
 relocation='R_RISCV_COPY' if row['form'] in ['data','word'] else 'R_RISCV_JUMP_SLOT'
 assert relocation in candidate['relocations'],row
 assert 'no relocations' in row['results']['base']['relocations'],row
print('16 release regressions verified: missing import fixups now present in RV32/RV64 executables and PIEs.')
