import hashlib,json,os,sys
from pathlib import Path
sys.path.insert(0,'scripts')
from wasm_measure import measure
import subprocess
manifest=json.loads(Path('/tmp/bald-backlog-corpus/manifest.json').read_text())
tool=str(Path('target/release/bald-wasm').resolve());out=Path('/tmp/bald-parallel.wasm')
report={'binary_sha256':hashlib.sha256(Path(tool).read_bytes()).hexdigest(),'cpu_affinity':sorted(os.sched_getaffinity(0)),'cases':[]}
for case in manifest:
 if case['case'] not in ('dense','many-small','debug','rust'):continue
 for threads in (1,2,4,8):
  env={**os.environ,'RAYON_NUM_THREADS':str(threads),'LC_ALL':'C'}
  cmd=[tool,*case['arguments'],'--threads='+str(threads),'-o',str(out)]
  commands={'serial':cmd,'patch':['env','BALD_WASM_EXPERIMENT_PATCH=1',*cmd]}
  if case['case']!='rust':commands['parse']=['env','BALD_WASM_EXPERIMENT_PARSE=1',*cmd]
  hashes=[]
  for command in commands.values():
   subprocess.run(command,check=True,env=env);hashes.append(hashlib.sha256(out.read_bytes()).hexdigest())
  assert len(set(hashes))==1
  result=measure(commands,out,7,env,rss_samples=7)
  report['cases'].append({'case':case['case'],'threads':threads,'results':result})
  Path('scripts/results/wasm-2026-09-11/backlog-parallel.json').write_text(json.dumps(report,indent=2)+'\n')
  print(case['case'],threads,{k:round(v['median_elapsed_seconds']*1000,2) for k,v in result.items()},flush=True)
