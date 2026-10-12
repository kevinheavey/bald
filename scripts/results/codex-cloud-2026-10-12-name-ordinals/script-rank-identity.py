from pathlib import Path
import hashlib,json,os,subprocess,sys
sys.path.insert(0,'/workspace/bench-cloud');import run as c
r=Path(__file__).parent;d=Path('/tmp/bald-name-ordinal-script-fixture-20261012');d.mkdir(exist_ok=True);env=c.bench_env.cold_link_environment();os.sched_setaffinity(0,sorted(os.sched_getaffinity(0))[:2])
s=['.text','.globl _start','_start: movzbl datum299(%rip),%edi','mov $60,%eax','syscall']
for i in range(8192):s.extend([f'.section .padding.{i},"a",@progbits','.byte 0'])
for i in range(300):s.extend([f'.section .named.{i},"a",@progbits',f'.globl datum{i}',f'datum{i}: .byte {42 if i==299 else i%251}'])
(d/'input.s').write_text('\n'.join(s)+'\n');p=subprocess.run(['gcc','-c',str(d/'input.s'),'-o',str(d/'input.o')],capture_output=True);assert p.returncode==0,p.stderr
script=['ENTRY(_start)','SECTIONS { . = 0x400000; .text : { *(.text) } .padding : { *(.padding.*) }']
for i in range(300):script.append(f'.host : {{ *(.named.{i}) }}')
script.append('}');(d/'script.ld').write_text('\n'.join(script)+'\n');rows=[]
for gc in [False,True]:
 for threads in [1,4]:
  hashes=[]
  for arm in ['before','after1']:
   out=d/'out';cmd=[f'/tmp/bald-name-ordinals-final-20261012/{arm}/bald','-static',f'--threads={threads}','-T',str(d/'script.ld'),str(d/'input.o'),'-o',str(out)]
   if gc:cmd.append('--gc-sections')
   p=subprocess.run(cmd,env=env,capture_output=True,timeout=120);assert p.returncode==0,(cmd,p.stderr);p=subprocess.run([str(out)],capture_output=True,timeout=20);assert p.returncode==42,(cmd,p.returncode,p.stderr);hashes.append(hashlib.sha256(out.read_bytes()).hexdigest());c.bench_exec.remove_output(str(out))
  assert hashes[0]==hashes[1],(gc,threads,hashes);rows.append(dict(gc=gc,threads=threads,identical=True,executed_exit=42,sha256=hashes[0]))
(r/'script-rank-identity.json').write_text(json.dumps(dict(status='passed',verified_links=8,rows=rows,scope='300 repeated output descriptions with distinct contribution ranks, plus 8192 filler sections; both frozen releases'),indent=2)+'\n');print('8 script rank links verified and byte identical')
