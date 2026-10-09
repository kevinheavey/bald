"""Small native screen of isolated candidates; no competitive performance claim."""
import hashlib,importlib.util,json,os,shutil,struct,subprocess,sys
from contextlib import ExitStack
from datetime import datetime,timezone
from pathlib import Path
repo=Path(r'C:\src\bald-perf');sys.path.insert(0,str(repo/'scripts'))
import windows_app_common as c

def module(name,file):
 s=importlib.util.spec_from_file_location(name,repo/'scripts'/file);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
def text_sha(path):
 with Path(path).open('rb') as image:
  header=image.read(64);offset=struct.unpack_from('<I',header,60)[0]
  image.seek(offset);assert image.read(4)==b'PE\0\0'
  coff=image.read(20);count=struct.unpack_from('<H',coff,2)[0];optional=struct.unpack_from('<H',coff,16)[0]
  image.seek(offset+24+optional)
  sections=[image.read(40) for _ in range(count)]
  section=next(x for x in sections if x[:8].rstrip(b'\0')==b'.text')
  size,start=struct.unpack_from('<II',section,16);image.seek(start);digest=hashlib.sha256()
  while size:
   data=image.read(min(size,4*1024**2));assert data;digest.update(data);size-=len(data)
  return digest.hexdigest()
b=module('bench','bench-windows-apps.py');p=module('probe','probe-windows-app.py');ch=module('chromium','bench-chromium-windows.py')
root=Path(r'D:\bald-workloads\perf-validation\icf-pool-screen');root.mkdir(parents=True,exist_ok=False)
bins={'baseline':Path(r'D:\bald-workloads\comparisons\full-suite-a03f2fa4\candidate-build\release\bald.exe'),'pool':Path(r'C:\Users\Administrator\bald-results\buffer-pool-build\release\bald.exe'),'icf':Path(r'C:\Users\Administrator\bald-results\icf-pruned-build\release\bald.exe')}
python_home=Path(subprocess.check_output(['uv','python','find','3.11'],text=True).strip()).parent
report=dict(schema='bald.native-candidate-screen.v1',eligible_for_scored_comparison=False,started_utc=datetime.now(timezone.utc).isoformat(),complete=False,samples=[],tools={k:c.record(v) for k,v in bins.items()},baseline_head=subprocess.check_output(['git','rev-parse','HEAD'],cwd=repo,text=True).strip(),icf_head=subprocess.check_output(['git','rev-parse','HEAD'],cwd=r'C:\src\bald-perf-icf',text=True).strip(),pool_source=c.record(Path(r'C:\src\bald-perf-pool\crates\bald-bumpalloc\src\lib.rs')),script=c.record(Path(__file__)),environment={k:os.environ.get(k) for k in ('BALD_LARGE_PAGES','RAYON_NUM_THREADS')},method='One warmup per isolated candidate, then one reverse-order sample each, with phase timings and native execution/debug checks. Diagnostic screening only; all outputs retained through the complete screen.')
path=root/'diagnostic.json';c.save(path,report)
assert shutil.disk_usage(root).free>40*1024**3
with ExitStack() as locks:
 locks.enter_context(ch.exclusive_build(Path(r'D:\bald-workloads')))
 locks.enter_context(ch.exclusive_build(Path(r'D:\chromium\src\out\BaldPerf')))
 for app in ('blender','clang'):
  manifest=json.loads(Path(r'D:\bald-workloads').joinpath(app+'-capture','capture.json').read_text());c.verify_inputs(manifest)
  m=dict(manifest);m['arguments']=manifest['arguments']+['--stats']
  for r,order in [(-1,('baseline','pool','icf')),(0,('icf','pool','baseline'))]:
   for variant in order:
    idle=ch.quiet_cpu();assert c.record(bins[variant])==report['tools'][variant]
    sample=b.run_sample(m,'bald',bins[variant],root/app/f'{r+1:02}-{variant}',r,p,Path(r'C:\bald-tools\llvm-22.1.8\bin\lldb.exe'),python_home)
    sample.update(variant=variant,application=app,pre_sample_cpu_percent=idle);report['samples'].append(sample);c.save(path,report)
    assert not sample.get('failure'),sample
    sample['text_sha256']=text_sha(Path(sample['directory'])/'app.exe');c.save(path,report)
    assert sample['artifacts']==sample['validation']['artifacts']
    print(app,r,variant,sample['seconds'],'VALIDATED',flush=True)
    print(Path(sample['directory']).joinpath('link.log').read_text(),flush=True)
  c.verify_inputs(manifest)
 files=total=0
 for s in report['samples']:
  for a in s['artifacts']:
   assert c.record(Path(a['path']))==a;files+=1;total+=a['bytes']
 report['summary']={}
 for app in ('blender','clang'):
  rows=[s for s in report['samples'] if s['application']==app]
  reference=next(a['sha256'] for s in rows if s['variant']=='baseline' for a in s['artifacts'] if Path(a['path']).suffix=='.pdb')
  text_reference=next(s['text_sha256'] for s in rows if s['variant']=='baseline')
  report['summary'][app]={variant:{'text_matches_baseline':all(s['text_sha256']==text_reference for s in rows if s['variant']==variant),'seconds':next(s['seconds'] for s in rows if s['variant']==variant and s['round']==0),'pdb_matches_baseline':all(a['sha256']==reference for s in rows if s['variant']==variant for a in s['artifacts'] if Path(a['path']).suffix=='.pdb')} for variant in bins}
 report.update(complete=True,finished_utc=datetime.now(timezone.utc).isoformat(),retention=dict(rehashed_after_comparison=True,files=files,bytes=total));c.save(path,report)
 print('COMPLETE',json.dumps(report['summary']),flush=True)
