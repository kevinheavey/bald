"""Compare clean/stale SPARC RELA fields against GNU and available LLD forms."""
import argparse,hashlib,json,os,resource,subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__);p.add_argument('baseline',type=Path);p.add_argument('candidate',type=Path);p.add_argument('--tools',type=Path,required=True);p.add_argument('--sysroot',type=Path,required=True);p.add_argument('--work-dir',type=Path,required=True);p.add_argument('--output',type=Path,required=True);a=p.parse_args();a.work_dir.mkdir(parents=True,exist_ok=True)
env=dict(os.environ,BALD_CACHE='0');env.pop('LD_BIND_NOW',None);env.pop('LD_LIBRARY_PATH',None);toolenv=dict(env,LD_LIBRARY_PATH=str(a.tools/'usr/lib/x86_64-linux-gnu'))
gnu=a.tools/'usr/bin/sparc64-linux-gnu-ld';linkers={'base':a.baseline,'cand':a.candidate,'gnu':gnu,'lld':Path('ld.lld')};report={'rows':[],'runtime':[],'skips':[],'binaries':{arm:hashlib.sha256(path.read_bytes()).hexdigest()for arm,path in [('base',a.baseline),('cand',a.candidate)]}}
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def run(argv,environment=env,timeout=10):return subprocess.run(list(map(str,argv)),env=environment,capture_output=True,text=True,timeout=timeout,preexec_fn=lambda:resource.setrlimit(resource.RLIMIT_CORE,(0,0)))
def checked(argv,environment=env):
 r=run(argv,environment);assert r.returncode==0,(argv,r.stderr)
def compile(name,source,flags=[]):
 f=a.work_dir/(name+('.c'if flags else'.s'));f.write_text(source);obj=f.with_suffix('.o');checked(['clang','--target=sparc64-linux-gnu','-c',*flags,f,'-o',obj]);return obj
MASKS={5:255,10:0x3fffff,11:0x1fff,9:0x3fffff,12:1023,13:1023,14:8191,15:0x3fffff,16:1023,17:0x3fffff,18:0x3fffffff,25:0x3fffff,26:1023,28:0x3fffff,29:1023,30:1023,31:2047,33:8191,34:0x3fffff,35:1023,36:0x3fffff,37:0x3fffff,38:1023,39:0x3fffff,40:0x303fff,41:0x7ffff,43:127,44:31,45:63,7:0x3fffffff,8:0x3fffff,48:0x3fffff,49:8191,50:0x3fffff,51:1023,52:4095,56:0x3fffff,57:1023,59:0x3fffffff,60:0x3fffff,61:1023,63:0x3fffffff,64:0x3fffff,65:8191,67:0x3fffff,68:1023,72:0x3fffff,73:8191,80:0x3fffff,81:8191,82:0x3fffff,83:8191}
def dirty(clean,name):
 b=bytearray(clean.read_bytes());u32=lambda o:int.from_bytes(b[o:o+4],'big');u64=lambda o:int.from_bytes(b[o:o+8],'big');heads=u64(40);fields=[]
 for i in range(int.from_bytes(b[60:62],'big')):
  h=heads+64*i
  if u32(h+4)!=4:continue
  start=u64(heads+64*u32(h+44)+24)
  for r in range(u64(h+24),u64(h+24)+u64(h+32),24):
   mask=MASKS.get(u32(r+12)&255)
   if mask is not None:fields.append((start+u64(r),mask))
 for off,mask in fields:b[off:off+4]=(int.from_bytes(b[off:off+4],'big')|mask).to_bytes(4,'big')
 out=a.work_dir/(name+'.o');out.write_bytes(b);assert fields,name;return out
# Relocated words occur first in the .text section, so compare complete .text images per linker.
def text(image):
 b=image.read_bytes();u32=lambda o:int.from_bytes(b[o:o+4],'big');u64=lambda o:int.from_bytes(b[o:o+8],'big');h=u64(40);strings=h+64*int.from_bytes(b[62:64],'big');names=b[u64(strings+24):u64(strings+24)+u64(strings+32)]
 for i in range(int.from_bytes(b[60:62],'big')):
  at=h+64*i;name=names[u32(at):].split(b'\0',1)[0]
  if name==b'.text':return b[u64(at+24):u64(at+24)+u64(at+32)]
 raise AssertionError(image)
def link(arm,inputs,out,flags=[]):return run([linkers[arm],*(['--no-fork','--threads=1']if arm in ['base','cand']else []),*flags,*inputs,'-o',out],toolenv if arm=='gnu'else env)
def compare(name,clean,definition,flags=[]):
 changed=dirty(clean,name+'-dirty')
 for arm in linkers:
  outputs=[]
  for kind,obj in [('clean',clean),('dirty',changed)]:
   out=a.work_dir/(name+'-'+arm+'-'+kind+'.elf');r=link(arm,[obj,definition],out,flags)
   if r.returncode!=0 and arm=='lld'and ('unknown relocation'in r.stderr or 'unrecognized reloc'in r.stderr):report['skips'].append({'case':name,'arm':arm,'kind':kind,'stderr':r.stderr});break
   assert r.returncode==0,(name,arm,r.stderr);outputs.append(sha(out));report['rows'].append({'case':name,'arm':arm,'kind':kind,'output_sha256':sha(out),'text_sha256':hashlib.sha256(text(out)).hexdigest()})
  if len(outputs)==2 and arm!='base':
   left=text(a.work_dir/(name+'-'+arm+'-clean.elf'));right=text(a.work_dir/(name+'-'+arm+'-dirty.elf'))
   if arm=='gnu'and left!=right:report['skips'].append({'case':name,'arm':arm,'reason':'GNU accepted but did not apply this legacy relocation.'if left==text(clean)and right==text(changed)else'GNU retains old field bits in this special relocation.'})
   else:assert left==right,(name,arm)
absolute=[('5',2),('6',2),('7',2),('10',2),('11',2),('13',2),('22',2),('HI22',0x12345678),('LM22',0x123456789abcdef0),('LO10',42),('HIPLT22',0x12345678),('LOPLT10',42),('OLO10',42),('HH22',0x123456789abcdef0),('HM10',0x123456789abcdef0),('HIX22',-8),('LOX10',-8),('H44',0xa123456789a),('M44',0xa123456789a),('L44',0xa123456789a)]
for kind,value in absolute:
 opcode=0x03000000 if kind in ['22','HI22','LM22','HIPLT22','HH22','HIX22','H44']else 0x90002000
 name='absolute-'+kind;obj=compile(name,f'.text\n.globl _start\n_start:\n.reloc .,R_SPARC_{kind},value+5\n.word {opcode}\n');definition=compile(name+'-def',f'.globl value\n.set value,{value-5}\n');compare(name,obj,definition)
for kind in ['PC10','PC22','PC_LM22','PC_HH22','PC_HM10','PCPLT10','PCPLT22','WDISP16','WDISP19','WDISP22','WDISP30','WPLT30']:
 opcode=0x02c84000 if kind=='WDISP16'else 0x02400000 if kind=='WDISP19'else 0x02800000 if kind=='WDISP22'else 0x40000000 if kind in ['WDISP30','WPLT30']else 0x03000000 if kind in ['PC22','PC_LM22','PC_HH22','PCPLT22']else 0x90002000
 name='relative-'+kind;obj=compile(name,f'.text\n.globl _start\n_start:\n.reloc .,R_SPARC_{kind},value\n.word {opcode}\n.globl value\n.type value,@function\nvalue:nop\n');definition=compile(name+'-def','.data\n');compare(name,obj,definition)
for kind in ['GOT10','GOT13','GOT22','GOTDATA_HIX22','GOTDATA_LOX10','GOTDATA_OP_HIX22','GOTDATA_OP_LOX10']:
 opcode=0x03000000 if kind in ['GOT22','GOTDATA_HIX22','GOTDATA_OP_HIX22']else 0x90002000
 name='got-'+kind;obj=compile(name,f'.text\n.globl _start\n_start:\n.reloc .,R_SPARC_{kind},value\n.word {opcode}\n');definition=compile(name+'-def','.data\n.globl value\nvalue:.word 42\n');compare(name,obj,definition)
# Real TLS images use GNU's named %g7 register symbol and the extracted glibc loader.
start=a.work_dir/'start.s';start.write_text('.register %g7,__thread_self\n.text\n.globl _start\n_start:call get\nnop\nmov 1,%g1\nta 0x6d\n');caller=start.with_suffix('.o');checked([a.tools/'usr/bin/sparc64-linux-gnu-as','-64',start,'-o',caller],toolenv)
provider=compile('tls-def','.section .tdata,"awT",@progbits\n.p2align 3\n.space 64\n.globl value\n.type value,@tls_object\n.size value,4\nvalue:.word 42\n');tlslib=a.work_dir/'libtls.so';checked([gnu,'-shared','-soname',tlslib.name,provider,'-o',tlslib],toolenv)
dummy=compile('dummy','.data\n.globl dummy\ndummy:.word 0\n');dummylib=a.work_dir/'libdummy.so';checked([gnu,'-shared','-soname',dummylib.name,dummy,'-o',dummylib],toolenv)
loader=a.sysroot/'lib64/ld-linux.so.2';libc=a.sysroot/'lib/libc.so.6';report['loader_sha256']=sha(loader);report['libc_sha256']=sha(libc)
for dso in [False,True]:
 for model in ['local-exec','initial-exec','local-dynamic','global-dynamic']:
  if dso and model in ['local-exec','local-dynamic']:continue
  clean=compile('tls-'+model,'extern __thread int value;\nint get(void) { return value; }\n',['-O1','-fPIC',f'-ftls-model={model}']);changed=dirty(clean,'tls-'+model+'-dirty')
  for mode in ['--no-pie','-pie']:
   for arm,kind,obj in [('base','clean',clean),('base','dirty',changed),('cand','dirty',changed),('gnu','clean',clean),('gnu','dirty',changed)]:
    out=a.work_dir/f'tls-{model}-{dso}-{mode}-{arm}-{kind}.elf';inputs=[caller,obj,*([tlslib]if dso else[provider,dummylib])]
    if model.endswith('dynamic'):inputs.extend([libc,loader])
    r=link(arm,inputs,out,[mode,'--dynamic-linker=/lib64/ld-linux.so.2','-rpath',str(a.work_dir)]);assert r.returncode==0,(out,r.stderr)
    for eager in [False,True]:
     try:execution=run(['qemu-sparc64-static',*(['-E','LD_BIND_NOW=1']if eager else []),'-L',a.sysroot,out],timeout=2);code=execution.returncode
     except subprocess.TimeoutExpired:code='timeout'
     if not (arm=='gnu'and kind=='dirty'):assert (code!=42 if arm=='base'and kind=='dirty'else code==42),(out,code)
     report['runtime'].append({'case':model,'provider':'dso'if dso else'local','mode':mode,'arm':arm,'kind':kind,'eager':eager,'result':code,'output_sha256':sha(out)})
for kind in ['clean','dirty']:
 src='.text\n.globl _start\n_start:\n.reloc .,R_SPARC_LO10,value\n.word '+('0x90102001'if kind=='dirty'else'0x90102000')+'\nmov 1,%g1\nta 0x6d\n.globl value\n.set value,42\n';obj=compile('runtime-'+kind,src)
 for arm in linkers:
  out=a.work_dir/f'runtime-{kind}-{arm}.elf';r=link(arm,[obj],out);assert r.returncode==0,r.stderr;execution=run(['qemu-sparc64-static',out]);assert execution.returncode==(43 if kind=='dirty'and arm=='base'else 42)
  report['runtime'].append({'case':'immediate','arm':arm,'kind':kind,'result':execution.returncode,'output_sha256':sha(out)})
report['inputs']={f.name:sha(f)for f in a.work_dir.iterdir()if f.suffix in ['.s','.c','.o','.so']};a.output.write_text(json.dumps(report,indent=2)+'\n');print(len(report['rows']),'successful links,',len(report['runtime']),'runtime comparisons,',len(report['skips']),'reference limits/splits.')
