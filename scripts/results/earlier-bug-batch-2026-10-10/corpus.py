from pathlib import Path
import json, struct, subprocess, shlex
root=Path('/root/projects/bald');base=root/'target/earlier-bug-perf';base.mkdir(exist_ok=True)
m=json.loads((root/'target/bug-batch-2x/manifest.json').read_text());cases=[]
for c in m['cases']:
 if c['format'] not in ('elf32','be64','elf-dso','elf-class-patterns'):
  c=dict(c);out=base/(c['format']+'.out');cmd=list(c['command'])
  if c['format']=='pe':cmd=[('/out:'+str(out)) if a.startswith('/out:') else a for a in cmd]
  else:cmd[cmd.index('-o')+1]=str(out)
  c.update(output=str(out),command=cmd);cases.append(c)
def add(name,fmt,args):
 out=base/(name+'.out');cmd=list(args)
 if fmt=='pe' and args[0].startswith('/'):cmd.append('/out:'+str(out))
 else:cmd+=['-o',str(out)]
 cases.append(dict(format=name,backend=fmt,command=cmd,output=str(out)))
elf=cases[0];add('elf-metadata','elf',[a for a in elf['command'] if a not in ('-o',elf['output'])]+['--package-metadata={"name":"perf","version":"1.2","features":["a","b"],"meta":{"enabled":true,"id":42}}'])
rsp=base/'objects.rsp';rsp.write_text('\n'.join(shlex.quote(a) for a in elf['command'][-500:])+'\n');add('elf-response','elf',['-shared','-soname','libbatch.so','@'+str(rsp)])
script=base/'include.ld';script.write_text('/* ordinary include */\nEXTERN(step0)\n');outer=base/'outer.ld';outer.write_text('INCLUDE '+str(script)+'\n');add('elf-include','elf',['-shared',*elf['command'][-500:],'-T',str(outer)])
# Link against a permanent binary dylib and a text stub with the same exports.
lib=base/'libbatch.dylib';mach=next(c for c in cases if c['format']=='macho');cmd=mach['command'].copy();cmd[cmd.index('-o')+1]=str(lib);subprocess.run(['/tmp/bald-earlier-before',*cmd],check=True)
src=base/'consumer.c';src.write_text('extern int step0(int); int consumer(int x) { return step0(x); }\n');obj=base/'consumer-macho.o';subprocess.run(['clang','-target','x86_64-apple-macos11','-O1','-fPIC','-c',str(src),'-o',str(obj)],check=True)
flags=['-dylib','-arch','x86_64','-platform_version','macos','11.0','11.0']
add('macho-dylib','macho',flags+[str(obj),str(lib)])
names=[f'_step{i}' for i in range(500)]+[f'_extra{i}_{j}' for i in range(500) for j in range(8)]
tbd=base/'libbatch.tbd';tbd.write_text('--- !tapi-tbd-v3\narchs: [ x86_64 ]\nplatform: macosx\ninstall-name: '+str(lib)+'\ncurrent-version: 1.0.0\ncompatibility-version: 1.0.0\nexports:\n  - archs: [ x86_64 ]\n    symbols: [ '+', '.join(names)+' ]\n...\n');add('macho-tbd','macho',flags+[str(obj),str(tbd)])
# Wrap every existing object in a valid one-slice universal container.
fat=base/'fat';fat.mkdir(exist_ok=True);objs=[]
for p in map(Path,mach['command'][-500:]):
 data=p.read_bytes();dest=fat/p.name;dest.write_bytes(struct.pack('>7I',0xcafebabe,1,0x01000007,3,4096,len(data),12)+bytes(4096-28)+data);objs.append(str(dest))
add('macho-universal','macho',flags+objs)
ar=base/'macho.a';subprocess.run(['llvm-ar','rcs',str(ar),*mach['command'][-500:]],check=True);add('macho-archive','macho',flags+['-u','_step0',str(ar)])
pe=next(c for c in cases if c['format']=='pe');pflags=['/dll','/noentry','/nodefaultlib','/machine:x64'];definition=base/'exports.def';definition.write_text('LIBRARY batch.dll\nEXPORTS\n'+''.join(f' step{i}\n' for i in range(500)))
add('pe-definition','pe',pflags+pe['command'][-500:]+['/def:'+str(definition)])
archive=base/'objects.lib';subprocess.run(['llvm-ar','rcs',str(archive),*pe['command'][-500:]],check=True);add('pe-archive','pe',pflags+['/include:step0',str(archive)])
implib=base/'batch.lib';subprocess.run(['llvm-dlltool','-m','i386:x86-64','-d',str(definition),'-l',str(implib)],check=True)
psrc=base/'pe-consumer.c';psrc.write_text('__declspec(dllimport) int step0(int); __declspec(dllexport) int consumer(int x) { return step0(x); }\n');pobj=base/'pe-consumer.obj';subprocess.run(['clang','-target','x86_64-pc-windows-msvc','-O1','-c',str(psrc),'-o',str(pobj)],check=True)
add('pe-import-archive','pe',pflags+[str(pobj),str(implib)])
# The valid DLL-reader path uses the same definitions without short-import objects.
dll=base/'batch.dll';subprocess.run(['/tmp/bald-earlier-before',*pflags,*pe['command'][-500:],'/out:'+str(dll)],check=True)
add('pe-dll','pe',['--dll','-e','0',str(pobj),str(dll)])
for c in cases:
 c.setdefault('backend',c['format'].split('-')[0]);c['verification']='native call step0(7)==507' if c['backend']=='elf' else 'wasmparser' if c['backend']=='wasm' else 'LLVM structure/exports/imports; cross-target not executed'
 r=subprocess.run(['/tmp/bald-earlier-before',*c['command']],capture_output=True,text=True)
 if r.returncode:raise RuntimeError((c['format'],r.stderr))
 print('ready',c['format'],flush=True)
(base/'manifest.json').write_text(json.dumps(dict(objects=500,extra_functions=8,cases=cases),indent=2)+'\n')
