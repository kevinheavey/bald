"""Build every factorial arm sequentially, without PGO or benchmark overlap."""
from pathlib import Path
import subprocess,os,json,hashlib,sys
out=Path(__file__).resolve().parent
root=out.parents[2]
os.chdir(root)
env=os.environ.copy(); env['CARGO_TARGET_DIR']='/dev/shm/bald-large-cpp-target'; env['DEBUGINFOD_URLS']=''
for k in ['RUSTFLAGS','CARGO_ENCODED_RUSTFLAGS']: env.pop(k,None)
binaries=Path('/tmp/bald-cpp-candidates'); report=json.loads((out/'binaries.json').read_text()) if (out/'binaries.json').exists() else {}
for name in (sys.argv[1:] or ['base','a','w','p','aw','ap','wp','awp']):
 print('Building',name,flush=True)
 subprocess.run(['python3','-I',str(out/'apply.py'),'' if name=='base' else name],check=True)
 subprocess.run(['cargo','fmt','--all'],check=True,env=env)
 with (out/(name+'-build.log')).open('w') as log:
  subprocess.run(['cargo','build','--release','-p','bald'],check=True,env=env,stdout=log,stderr=subprocess.STDOUT)
 binary=binaries/('combinations-'+name+'-plain')
 subprocess.run(['cp',env['CARGO_TARGET_DIR']+'/release/bald',str(binary)],check=True)
 report[name]={'path':str(binary),'sha256':hashlib.sha256(binary.read_bytes()).hexdigest()}
 patch=subprocess.check_output(['git','diff','--','Cargo.lock','crates'])
 for p in ['crates/bald-input-dedup/src/archive.rs','crates/bald-input-dedup/src/archive_scans.rs']:
  if Path(p).exists():
   r=subprocess.run(['git','diff','--no-index','--','/dev/null',p],capture_output=True)
   assert r.returncode==1
   patch+=r.stdout
 (out/(name+'.patch')).write_bytes(patch)
 (out/'binaries.json').write_text(json.dumps(report,indent=2)+'\n')
subprocess.run(['python3','-I',str(out/'apply.py'),'awp'],check=True)
subprocess.run(['cargo','fmt','--all'],check=True,env=env)
print('All eight builds complete',flush=True)
