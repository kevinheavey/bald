"""Compare resolved weak TLS reads under real loaders and all four compiler TLS models."""
import argparse,hashlib,json,os,resource,subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('baseline',type=Path);p.add_argument('candidate',type=Path)
p.add_argument('--tools',type=Path,required=True);p.add_argument('--work-dir',type=Path,required=True);p.add_argument('--output',type=Path,required=True)
p.add_argument('--ppc-sysroot',type=Path,required=True);p.add_argument('--sparc-sysroot',type=Path,required=True);p.add_argument('--loongarch-sysroot',type=Path,required=True)
a=p.parse_args();a.work_dir.mkdir(parents=True,exist_ok=True)
env=os.environ.copy()
for key in ['LD_LIBRARY_PATH','LD_PRELOAD','LD_BIND_NOW','BALD_CACHE','RAYON_NUM_THREADS']:env.pop(key,None)
env['BALD_CACHE']='0';tool_env=dict(env,LD_LIBRARY_PATH=str(a.tools/'usr/lib/x86_64-linux-gnu'))
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def run(argv,environment=env,timeout=10):
 return subprocess.run(list(map(str,argv)),env=environment,capture_output=True,text=True,timeout=timeout,preexec_fn=lambda:resource.setrlimit(resource.RLIMIT_CORE,(0,0)))
def checked(argv,environment=env):
 r=run(argv,environment);assert r.returncode==0,(argv,r.stderr)
report={'binary_sha256':{'base':sha(a.baseline),'cand':sha(a.candidate)},'inputs':{},'rows':[],'scope':'Three actual glibc loaders; local and DSO definitions; four TLS models locally and GD/IE against a DSO; PIE/fixed and eager/lazy.'}
getter=a.work_dir/'get.c';getter.write_text('extern __thread int val __attribute__((weak));\nextern void keep(void);\nint get(void) { keep(); return val; }\n')
targets=[('ppc32','powerpc','ppc','/lib/ld.so.1',a.ppc_sysroot,'bl get\nli 0,1\nsc\n','blr\n'),('sparc64','sparc64','sparc64','/lib64/ld-linux.so.2',a.sparc_sysroot,'call get\nnop\nmov 1,%g1\nta 0x6d\n','retl\nnop\n'),('la64','loongarch64','loongarch64','/lib64/ld-linux-loongarch-lp64d.so.1',a.loongarch_sysroot,'bl get\nori $a7,$zero,93\nsyscall 0\n','jr $ra\n')]
for tag,target,qemu,loader,root,start,ret in targets:
 reference=a.tools/f'usr/bin/{target}-linux-gnu-ld'if tag!='la64'else Path('ld.lld')
 reference_env=tool_env if tag!='la64'else env
 src=a.work_dir/(tag+'-start.s');src.write_text(('.register %g7,__thread_self\n'if tag=='sparc64'else '')+'.text\n.globl _start\n_start:\n'+start+'.globl keep\n.type keep,@function\nkeep:'+ret)
 caller=src.with_suffix('.o')
 if tag=='sparc64':checked([a.tools/'usr/bin/sparc64-linux-gnu-as','-64',src,'-o',caller],tool_env)
 else:checked(['clang',f'--target={target}-linux-gnu','-c',src,'-o',caller])
 tls=a.work_dir/(tag+'-tls.s');tls.write_text('.section .tdata,"awT",@progbits\n.p2align 3\n.space 64\n.globl val\n.type val,@tls_object\n.size val,4\nval:.long 42\n')
 provider=tls.with_suffix('.o');checked(['clang',f'--target={target}-linux-gnu','-c',tls,'-o',provider])
 tls_library=a.work_dir/f'lib{tag}tls.so';checked([reference,'-shared','-soname',tls_library.name,provider,'-o',tls_library],reference_env)
 dummy=a.work_dir/(tag+'-dummy.s');dummy.write_text('.data\n.globl dummy\ndummy:.long 0\n');dummy_obj=dummy.with_suffix('.o');checked(['clang',f'--target={target}-linux-gnu','-c',dummy,'-o',dummy_obj])
 dummy_library=a.work_dir/f'lib{tag}dummy.so';checked([reference,'-shared','-soname',dummy_library.name,dummy_obj,'-o',dummy_library],reference_env)
 report['inputs'][tag+'-loader']=sha(root/loader.lstrip('/'));report['inputs'][tag+'-libc']=sha(root/'lib/libc.so.6')
 for shared_provider in [False,True]:
  for model in ['local-exec','initial-exec','local-dynamic','global-dynamic']:
   if shared_provider and model in ['local-exec','local-dynamic']:continue
   obj=a.work_dir/f'{tag}-{model}.o';checked(['clang',f'--target={target}-linux-gnu','-fPIC','-O1',f'-ftls-model={model}','-c',getter,'-o',obj])
   for mode in ['--no-pie','-pie']:
    for arm,linker in [('base',a.baseline),('cand',a.candidate),('reference',reference)]:
     output=a.work_dir/f'{tag}-{model}-{"dso"if shared_provider else"local"}-{mode}-{arm}.elf'
     inputs=[caller,obj,*([tls_library]if shared_provider else[provider,dummy_library])]
     if model.endswith('dynamic'):inputs.extend([root/'lib/libc.so.6',root/loader.lstrip('/')])
     argv=[linker,*(['--no-fork','--threads=1']if arm!='reference'else []),mode,f'--dynamic-linker={loader}','-rpath',a.work_dir,*inputs,'-o',output]
     checked(argv,reference_env if arm=='reference'else env)
     for eager in [False,True]:
      command=[f'qemu-{qemu}-static',*(['-E','LD_BIND_NOW=1']if eager else []),'-L',root,output]
      try:r=run(command,timeout=2);code=r.returncode;stderr=r.stderr
      except subprocess.TimeoutExpired:code='timeout';stderr=''
      row={'target':tag,'model':model,'provider':'dso'if shared_provider else'local','mode':mode,'arm':arm,'eager':eager,'result':code,'output_sha256':sha(output),'stderr':stderr}
      report['rows'].append(row)
      assert (code!=42 if arm=='base'else code==42),row
   print(tag,model,'dso'if shared_provider else'local','passed',flush=True)
 for f in a.work_dir.iterdir():
  if f.is_file()and f.suffix in ['.c','.s','.o','.so']:report['inputs'][f.name]=sha(f)
 a.output.write_text(json.dumps(report,indent=2)+'\n')
assert len(report['rows'])==216
print('216 process comparisons passed.',flush=True)
