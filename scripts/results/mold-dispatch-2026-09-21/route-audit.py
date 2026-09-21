"""Untimed dispatch audit: outputs must match the selected frozen strategy."""
import hashlib,json,subprocess,sys,tempfile
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from bench_env import controlled_environment
root=Path(__file__).resolve().parent
bins={'base':'/tmp/bald-cpp-candidates/followup-base-plain','bundle':'/tmp/bald-cpp-candidates/followup-bundle-plain','dispatch':'/tmp/bald-cpp-candidates/dispatch-plain'}
def digest(p):
 with Path(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
env=controlled_environment();env['BALD_CACHE']='off'
report={'diagnostic_only':True,'binaries':{k:{'path':v,'sha256':digest(v)} for k,v in bins.items()},'cases':[]}
cases=[(w,[], 'bundle' if w=='godot-debug' else 'base') for w in ['clang-release','blender-release','godot-debug','blender-debug']]
cases += [('godot-debug',['--gc-sections'],'base'),('godot-debug',['--threads=4'],'bundle')]
with tempfile.TemporaryDirectory(prefix='bald-dispatch-routes-',dir='/tmp') as tmp:
 for work,flags,selected in cases:
  hashes={};commands={}
  for arm in ['dispatch',selected]:
   out=Path(tmp)/'out';cmd=[bins[arm],'@rsp','--no-fork',*flags,'-o',str(out)];commands[arm]=cmd
   subprocess.run(cmd,cwd='/dev/shm/bald-article-inputs/bench/'+work,env=env,capture_output=True,check=True)
   hashes[arm]=digest(out);out.unlink()
  assert hashes['dispatch']==hashes[selected],(work,flags,hashes)
  report['cases'].append({'workload':work,'flags':flags,'selected':selected,'commands':commands,'hashes':hashes});print(work,flags,selected,'PASS',flush=True)
(root/'routes.json').write_text(json.dumps(report,indent=2)+'\n')
