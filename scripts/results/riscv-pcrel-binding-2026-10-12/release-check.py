import subprocess,json,pathlib,os
p=pathlib.Path('/tmp/bald-resume-pcrel')
env={**os.environ,'BALD_CACHE':'0'}
rows=[]
for row in json.loads((p/'before.json').read_text()):
 name=row['case'];arch=name.split('-')[0];mode=row['mode'];obj=p/(name+'.o')
 output=p/(name+'-cand'+mode[0]+'.elf')
 command=[str(p/'cand/bald'),'-m','elf'+arch[5:]+'lriscv',*mode,'-e','caller','-o',str(output),str(obj)]
 r=subprocess.run(command,capture_output=True,env=env,timeout=10)
 expected=1 if name.endswith(('-default','-weak')) else row['result']['base']['code']
 assert r.returncode==expected,(name,r.returncode,r.stderr)
 if name.endswith(('-default','-weak')): assert b'preemptible symbol' in r.stderr
 identical=None
 if expected==0:
  old=p/(name+'-base'+mode[0]+'.elf')
  identical=old.read_bytes()==output.read_bytes()
  assert identical,name
 rows.append({'case':name,'mode':mode,'candidate_code':r.returncode,'stderr':r.stderr.decode(),'valid_output_identical':identical})
forms={'jal':('R_RISCV_JAL','.4byte 0x000000ef'),'branch':('R_RISCV_BRANCH','.4byte 0x00000063'),'cb':('R_RISCV_RVC_BRANCH','.2byte 0xc101'),'cj':('R_RISCV_RVC_JUMP','.2byte 0xa001'),'word':('R_RISCV_32_PCREL','.4byte 0')}
for arch in ['riscv32','riscv64']:
 source=p/(arch+'-abs-def.s');source.write_text('.globl callee\n.hidden callee\ncallee=0x1010\n')
 definition=source.with_suffix('.o')
 subprocess.run(['clang','-target',arch+'-linux-gnu','-c',str(source),'-o',str(definition)],check=True,capture_output=True)
 for form,(rtype,insn) in forms.items():
  name=f'{arch}-{form}-external-absolute'
  src=p/(name+'.s');src.write_text(f'.text\n.option norvc\n.globl caller\ncaller:\n.reloc ., {rtype}, callee\n{insn}\nret\n')
  obj=src.with_suffix('.o')
  subprocess.run(['clang','-target',arch+'-linux-gnu','-c',str(src),'-o',str(obj)],check=True,capture_output=True)
  for mode in ['-shared','-pie']:
   results={}
   for arm,expected in [('base',0),('cand',1)]:
    output=p/(name+'-'+arm+mode+'.elf')
    command=[str(p/arm/'bald'),'-m','elf'+arch[5:]+'lriscv',mode,'-e','caller','-o',str(output),str(obj),str(definition)]
    r=subprocess.run(command,capture_output=True,env=env,timeout=10)
    assert r.returncode==expected,(name,arm,mode,r.stderr)
    if arm=='cand': assert b'absolute symbol `callee`' in r.stderr
    results[arm]={'code':r.returncode,'stderr':r.stderr.decode()}
   rows.append({'case':name,'mode':mode,'results':results})
(p/'release-checks.json').write_text(json.dumps(rows,indent=2)+'\n')
print('Passed',len(rows),'release checks;',sum(r.get('valid_output_identical') is True for r in rows),'unchanged valid outputs; 40 invalid PIC bindings now rejected.')
