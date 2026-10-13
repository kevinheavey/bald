"""End-to-end ordinary hashed lookup, repeated contributors and mixed NOBITS."""
from pathlib import Path
import os,sys,subprocess,hashlib,json
sys.path.insert(0,'/workspace/bench-cloud');import run as c
r=Path(__file__).parent;work=r/'common-hash';work.mkdir(exist_ok=True)
env=c.bench_env.cold_link_environment();receipts=json.loads((r/'receipts.json').read_text());bins={z['arm']:z['path']for z in receipts['binaries']if Path(z['path']).name=='bald'};rows=[]
script='SECTIONS { . = 0x200000; .text : { *(.text*) }\n'+''.join(f'.bucket.{i} : {{ KEEP(*(.in.{i}.*)) }}\n'for i in range(120))+'}\n';(work/'layout.ld').write_text(script)
for large in [False,True]:
 source='.text\n.globl _start\n_start: mov $17,%edi; mov $60,%eax; syscall\n'
 for i in range(120):
  source+=f'.section .in.{i}.a,"aw",@nobits\n.balign 16\n.space 9\n.section .in.{i}.b,"aw",@progbits\n.balign 8\n.byte {i}\n'
 if large:
  for i in range(8200):source+=f'.section .text.pad.{i},"ax",@progbits\n.byte 0x90\n'
 source+='.section .note.GNU-stack,"",@progbits\n';src=work/f'{large}.s';obj=src.with_suffix('.o');src.write_text(source)
 subprocess.run(['cc','-c',str(src),'-o',str(obj)],env=env,check=True,capture_output=True)
 for gc in [False,True]:
  for threads in [1,4]:
   digests=[]
   for arm,image in bins.items():
    out=work/f'{large}-{gc}-{threads}-{arm}';argv=[image,'--no-fork',f'--threads={threads}','-static','-e','_start','-T',str(work/'layout.ld'),str(obj),'-o',str(out)]+(['--gc-sections']if gc else [])
    subprocess.run(argv,env=env,check=True,capture_output=True);assert subprocess.run([str(out)],env=env).returncode==17
    h=hashlib.sha256(out.read_bytes()).hexdigest();digests.append(h);rows.append(dict(large=large,gc=gc,threads=threads,arm=arm,sha256=h,verified=True));out.unlink()
   assert len(set(digests))==1,(large,gc,threads,digests)
(r/'common-hash-results.json').write_text(json.dumps(rows,indent=2)+'\n');print(len(rows),'verified matching outputs')
