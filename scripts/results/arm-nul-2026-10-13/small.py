"""Fixed current-control/candidate/Mold scorecard; execute every native fixture."""
import importlib.util,sys,json,hashlib,dataclasses
from pathlib import Path
source=Path('/home/user/bald-arm-20261013');r=Path('/home/user/bald-arm-20261013-evidence')
sys.path.insert(0,str(source/'scripts'))
spec=importlib.util.spec_from_file_location('fixed_scorecard',source/'scripts/bench-scorecard.py')
s=importlib.util.module_from_spec(spec);sys.modules[spec.name]=s;spec.loader.exec_module(s)
s.BALD=r/'bald-nul';s.OUTD=r/'nul-small-out';s.LINKERS=('bald','control','mold');s.COMPETITORS=('control','mold');s.INTERIM_ALPHA={};s.FINAL_ALPHA=.05
command=s.command
def current_command(linker,wl,out,threads):
 argv=command('bald' if linker=='control' else linker,wl,out,threads)
 if linker=='control':argv[0]=str(r/'bald-control')
 return argv
s.command=current_command
original_speedup=s.paired_speedup
def confirmation_speedup(a,b,level=.95):
 return original_speedup(a,b,level)
s.paired_speedup=confirmation_speedup
report={'complete':False,'rounds':24,'threads':4,'interim_alpha':{},'binaries':{a:hashlib.file_digest(Path(p).open('rb'),'sha256').hexdigest() for a,p in [('bald',s.BALD),('control',r/'bald-control'),('mold',s.MOLD)]},'cells':[],'input_manifests':{}}
runner=s.Runner()
for wl in s.workload_matrix():
 s.bench_host.assert_no_compilers()
 report['input_manifests'][wl.name]=s.resolved_input_manifest(wl)
 c=s.benchmark_cell(runner,wl,24,4,'confirmation')
 report['cells'].append(c)
 (r/'nul-small.json').write_text(json.dumps(report,indent=2)+'\n')
 print(wl.name,c['comparisons'],flush=True)
report['complete']=True
(r/'nul-small.json').write_text(json.dumps(report,indent=2)+'\n')
