"""Paired, retained, natively validated diagnostics with both ordinary-linker and large-page predecessors."""
import hashlib,importlib.util,json,os,shutil,statistics,subprocess,sys
from contextlib import ExitStack
from datetime import datetime,timezone
from pathlib import Path
repo=Path(r'C:\src\bald-perf');sys.path.insert(0,str(repo/'scripts'))
import windows_app_common as c

def module(name,file):
 s=importlib.util.spec_from_file_location(name,repo/'scripts'/file);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
b=module('bench','bench-windows-apps.py');p=module('probe','probe-windows-app.py');ch=module('chromium','bench-chromium-windows.py')
app=sys.argv[1];assert app in {'blender','clang'}
variant_name=sys.argv[2];assert variant_name in {'pool','icf'}
root=Path(r'D:\bald-workloads\perf-validation')/('windows-optim-paired-'+app+'-'+variant_name);root.mkdir(parents=True,exist_ok=False)
prototype_repo=Path(r'C:\src')/('bald-perf-'+variant_name)
dirty_names=subprocess.check_output(['git','diff','--name-only'],cwd=prototype_repo,text=True).splitlines()
source_names=['crates/bald-bumpalloc/src/lib.rs'] if variant_name=='pool' else ['crates/bald-pe-write-sections/src/icf.rs','crates/bald/tests/pe/icf.rs']
assert set(dirty_names)==(set(source_names) if variant_name=='pool' else set())
manifest=json.loads(Path(r'D:\bald-workloads').joinpath(app+'-capture','capture.json').read_text())
bins={'baseline':Path(r'D:\bald-workloads\comparisons\full-suite-a03f2fa4\candidate-build\release\bald.exe'),'candidate':Path(r'C:\Users\Administrator\bald-results')/('buffer-pool-build' if variant_name=='pool' else 'icf-pruned-build')/'release'/'bald.exe','rad-large-pages':Path(r'C:\bald-tools\radlink-0.9.28-alpha\radlink.exe')}
bins['rad']=bins['rad-large-pages'];bins['lld']=Path(r'C:\bald-tools\llvm-22.1.8\bin\lld-link.exe')
python_home=Path(subprocess.check_output(['uv','python','find','3.11'],text=True).strip()).parent
report=dict(schema='bald.windows-optimization-diagnostic.v1',eligible_for_scored_comparison=False,application=app,started_utc=datetime.now(timezone.utc).isoformat(),complete=False,samples=[],tools={k:c.record(v) for k,v in bins.items()},baseline_head=subprocess.check_output(['git','rev-parse','HEAD'],cwd=repo,text=True).strip(),prototype_base=subprocess.check_output(['git','rev-parse','HEAD'],cwd=prototype_repo,text=True).strip(),prototype_name=variant_name,prototype_sources=[c.record(prototype_repo/name) for name in source_names],script=c.record(Path(__file__)),environment={k:os.environ.get(k) for k in ('BALD_LARGE_PAGES','RAYON_NUM_THREADS')},input_content_sha256=manifest['input_content_sha256'],method='One warmup pair then four AB/BA pairs. Warmup and two measured pairs follow RAD large pages; two measured pairs follow RAD then LLD, including the predecessor observed before earlier stalls. All artifacts retained throughout. Source, tool hashes and all timings retained; diagnostic only.')
path=root/'diagnostic.json';c.save(path,report)
with ExitStack() as locks:
 locks.enter_context(ch.exclusive_build(Path(r'D:\bald-workloads')))
 locks.enter_context(ch.exclusive_build(Path(r'D:\chromium\src\out\BaldPerf')))
 c.verify_inputs(manifest)
 for r,order in enumerate([('baseline','candidate'),('baseline','candidate'),('candidate','baseline'),('candidate','baseline'),('baseline','candidate')],start=-1):
  for variant in order:
   prefix=('rad','lld') if r in (0,2) else ('rad-large-pages',)
   for selected in (*prefix,variant):
    idle=ch.quiet_cpu();assert c.record(bins[selected])==report['tools'][selected]
    m=dict(manifest)
    if selected in ('baseline','candidate'):m['arguments']=manifest['arguments']+['--stats']
    sample=b.run_sample(m,'bald' if selected in ('baseline','candidate') else selected,bins[selected],root/f"{r+1:02}-{variant.ljust(9,'_')}-{selected.ljust(15,'_')}",r,p,Path(r'C:\bald-tools\llvm-22.1.8\bin\lldb.exe'),python_home)
    sample.update(variant=selected,pair_variant=variant,pre_sample_cpu_percent=idle)
    report['samples'].append(sample);c.save(path,report)
    assert not sample.get('failure'),sample
    assert sample['artifacts']==sample['validation']['artifacts']
    print(app,r,selected,sample['seconds'],'VALIDATED',flush=True)
    if selected in ('baseline','candidate'):print(Path(sample['directory']).joinpath('link.log').read_text(),flush=True)
  if r==-1:
   per_sample=max(sum(a['bytes'] for a in s['artifacts']) for s in report['samples'])
   assert shutil.disk_usage(root).free>=20*per_sample+20*1024**3,'Insufficient space to retain every diagnostic output'
 c.verify_inputs(manifest)
 files=total=0
 for s in report['samples']:
  for a in s['artifacts']:
   assert c.record(Path(a['path']))==a
   files+=1;total+=a['bytes']
 report.update(complete=True,finished_utc=datetime.now(timezone.utc).isoformat(),retention=dict(rehashed_after_comparison=True,files=files,bytes=total))
 report['summary']={}
 for variant in ('baseline','candidate'):
  v=[s['seconds'] for s in report['samples'] if s['variant']==variant and s['round']>=0]
  report['summary'][variant]=dict(median=statistics.median(v),mean=statistics.mean(v),min=min(v),max=max(v),samples=v)
 c.save(path,report)
 print('COMPLETE',json.dumps(report['summary']),flush=True)
