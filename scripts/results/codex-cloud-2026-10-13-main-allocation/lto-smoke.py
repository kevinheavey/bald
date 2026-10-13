import json,os,subprocess
from pathlib import Path
r=Path(__file__).parent; d=Path('/tmp/bald-main-allocation-lto-20261013'); d.mkdir(exist_ok=True)
def run(args):
 p=subprocess.run(list(map(str,args)),capture_output=True,text=True); return dict(args=list(map(str,args)),returncode=p.returncode,stdout=p.stdout,stderr=p.stderr)
def checked(args):
 x=run(args);assert x['returncode']==0,x;return x
(d/'answer.c').write_text('int answer(void) { return 42; }\n')
(d/'start.s').write_text('.globl _start\n_start:\n call answer\n mov %eax,%edi\n mov $60,%eax\n syscall\n')
(d/'minimal.s').write_text('.globl _start\n_start:\n xor %edi,%edi\n mov $60,%eax\n syscall\n')
(d/'padding.s').write_text('.section .padding,""\n.space 9000000\n')
(d/'decline.c').write_text('struct tv { int tag; union { int value; void *ptr; } u; }; int claim(const void *file, int *claimed) { (void)file; *claimed = 0; return 0; } int onload(struct tv *v) { for (; v->tag; ++v) if (v->tag == 5) return ((int (*)(int (*)(const void *, int *)))v->u.ptr)(claim); return 1; }\n')
checked(['gcc','-shared','-fPIC',d/'decline.c','-o',d/'decline.so'])
for mode,flags in [('fat',['-ffat-lto-objects']),('slim',[])]:
 checked(['gcc','-O2','-flto',*flags,'-c',d/'answer.c','-o',d/(mode+'.o')])
for name in ['start','minimal','padding']:checked(['gcc','-c',d/(name+'.s'),'-o',d/(name+'.o')])
checked(['ar','rcs',d/'fat.a',d/'fat.o']);checked(['ar','rcs',d/'slim.a',d/'slim.o',d/'padding.o'])
rows=[]
for arm in ['section-validation']:
 bald=Path('/workspace/bald/target/release/bald')
 fat=checked([bald,'-plugin',d/'decline.so','-static','-e','_start',d/'start.o',d/'fat.a','-o',d/(arm+'-fat')]);execution=run([d/(arm+'-fat')]);assert execution['returncode']==42,execution
 slim=run([bald,'-plugin',d/'decline.so','-static','-e','_start','-u','answer','-u','__gnu_lto_slim',d/'minimal.o',d/'slim.a','-o',d/(arm+'-slim')])
 if arm=='section-validation':assert slim['returncode']!=0 and 'slim LTO' in slim['stderr'],slim
 rows.append(dict(arm=arm,fat=fat,execution=execution,slim=slim))
(r/'main-lto-smoke.json').write_text(json.dumps(dict(status='passed',rows=rows,summary='Declined fat LTO links and runs; selected slim LTO rejected with parse pipeline enabled'),indent=2)+'\n');print('LTO smoke passed:',[(x['arm'],x['slim']['returncode']) for x in rows])
