from pathlib import Path
import subprocess,json,os
p=Path('/tmp/bald-resume-pcrel/runtime');p.mkdir(exist_ok=True)
def run(argv,expected=0):
 r=subprocess.run(list(map(str,argv)),capture_output=True,text=True,timeout=30)
 assert r.returncode==expected,(argv,r.returncode,r.stderr)
 return r
(p/'direct.s').write_text('.text\n.option norvc\n.globl caller\n.type caller,@function\ncaller: jal zero,callee\n.globl callee\n.type callee,@function\ncallee: li a0,42\nret\n')
(p/'pic.s').write_text('.text\n.option norvc\n.globl caller\n.type caller,@function\ncaller: tail callee\n.globl callee\n.type callee,@function\ncallee: li a0,42\nret\n')
(p/'override.c').write_text('int callee(void) { return 99; }\n')
(p/'main.c').write_text('extern int caller(void); int main(void) { return caller(); }\n')
for name in ['direct','pic']:
 run(['riscv64-linux-gnu-gcc','-c','-fPIC',p/(name+'.s'),'-o',p/(name+'.o')])
run(['/tmp/bald-resume-pcrel/base/bald','-shared','-soname','libdirect.so',p/'direct.o','-o',p/'libdirect.so'])
run(['/tmp/bald-resume-pcrel/cand/bald','-shared','-soname','libpic.so',p/'pic.o','-o',p/'libpic.so'])
run(['riscv64-linux-gnu-gcc','-shared','-fPIC',p/'override.c','-o',p/'override.so'])
rows=[]
for label,expected in [('direct',42),('pic',99)]:
 exe=p/label
 run(['riscv64-linux-gnu-gcc',p/'main.c','-L'+str(p),'-l'+label,'-Wl,-rpath,'+str(p),'-o',exe])
 for preload,code in [(False,42),(True,expected)]:
  command=['qemu-riscv64-static','-L','/usr/riscv64-linux-gnu']
  if preload: command+=['-E','LD_PRELOAD='+str(p/'override.so')]
  r=run([*command,exe],code)
  rows.append({'image':label,'preload':preload,'exit_code':r.returncode})
r=run(['/tmp/bald-resume-pcrel/cand/bald','-shared',p/'direct.o','-o',p/'rejected.so'],1)
assert 'preemptible symbol' in r.stderr
rows.append({'image':'candidate-direct','exit_code':r.returncode,'stderr':r.stderr})
Path('/tmp/bald-resume-pcrel/runtime.json').write_text(json.dumps(rows,indent=2)+'\n')
print('QEMU verified: baseline direct jump ignores replacement (42); proper PLT call honors it (99); candidate rejects the invalid jump.')
