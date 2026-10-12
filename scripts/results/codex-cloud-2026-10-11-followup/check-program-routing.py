"""Exercise argv[0] routing with response files and explicit WebAssembly selection."""
import os,subprocess,tempfile
from pathlib import Path
binary=Path('/workspace/bald/target/release/bald');env=dict(os.environ,BALD_CACHE='0')
with tempfile.TemporaryDirectory(prefix='bald-program-routing-') as d:
 root=Path(d);source=root/'answer.c';source.write_text('int answer(void) { return 42; }\n')
 obj=root/'answer.o';subprocess.run(['clang','--target=wasm32','-O2','-c',str(source),'-o',str(obj)],check=True,env=env)
 out=root/'answer.wasm';rsp=root/'link.rsp';rsp.write_text(f'--no-entry --export=answer "{obj}" -o "{out}"\n')
 def run(program,args):
  r=subprocess.run([program,*args],executable=str(binary),env=env,capture_output=True,text=True)
  assert r.returncode==0,(program,r.stderr)
  data=out.read_bytes();assert data.startswith(b'\0asm\x01\0\0\0') and b'\x41\x2a\x0b' in data
  out.unlink();return data
 expected=run('bald',['--wasm','@'+str(rsp)])
 for program in ['wasm-ld','/fake/bin/bald-wasm']:
  assert run(program,['@'+str(rsp)])==expected
 print('Explicit --wasm and both argv[0] aliases produce identical valid WebAssembly, through response files')
