"""Repeated regular/thin archives: cyclic extraction and whole-archive errors."""
import json,subprocess,tempfile,sys,hashlib
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from bench_env import controlled_environment
out=Path(__file__).resolve().parent
env=controlled_environment();env['BALD_CACHE']='off'
bins=json.loads((out/'binaries.json').read_text()); report=[]
with tempfile.TemporaryDirectory(prefix='bald-archive-combinations-') as tmp:
 root=Path(tmp)
 sources={'main':'.text\n.globl _start\n_start: call foo\n mov %eax,%edi\n mov $60,%eax\n syscall\n','foo':'.text\n.globl foo\nfoo: call bar\n ret\n.section .debug_padding\n.zero 131072\n','bar':'.text\n.globl bar\nbar: jmp baz\n','baz':'.text\n.globl baz\nbaz: mov $42,%eax\n ret\n'}
 for name,text in sources.items():
  (root/(name+'.s')).write_text(text)
  subprocess.run(['as',str(root/(name+'.s')),'-o',str(root/(name+'.o'))],check=True)
 for thin in [False,True]:
  a=root/('thin-a.a' if thin else 'regular-a.a');b=root/('thin-b.a' if thin else 'regular-b.a')
  subprocess.run(['ar','crsT' if thin else 'crs',str(a),str(root/'foo.o'),str(root/'baz.o')],check=True)
  subprocess.run(['ar','crsT' if thin else 'crs',str(b),str(root/'bar.o')],check=True)
  for workers in [1,8,48]:
   hashes=[]
   for arm in ['base','awp']:
    exe=root/'out';binary=bins[arm]['path']
    args=[binary,'--no-fork',f'--threads={workers}','-o',str(exe),str(root/'main.o')]
    subprocess.run(args+[str(a),str(b)]+[str(a)]*8,env=env,check=True,capture_output=True,timeout=30)
    assert subprocess.run([str(exe)]).returncode==42
    digest=hashlib.sha256(exe.read_bytes()).hexdigest();hashes.append(digest)
    failure=subprocess.run(args+['--whole-archive',str(a),str(a),'--no-whole-archive',str(b)],env=env,capture_output=True,timeout=30)
    assert failure.returncode!=0 and b'duplicate symbol:' in failure.stderr
    report.append({'thin':thin,'workers':workers,'arm':arm,'sha256':digest,'runtime_exit':42,'duplicate_diagnostic':True})
   assert len(set(hashes))==1
(out/'archive-check.json').write_text(json.dumps(report,indent=2)+'\n')
print('12 links byte-identical to baseline; 12 duplicate diagnostics passed')
