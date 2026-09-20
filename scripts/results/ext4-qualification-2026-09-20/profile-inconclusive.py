import importlib.util,json,gzip,sys,re,hashlib,statistics
from pathlib import Path
root=Path(__file__).resolve().parent;repo=root.parents[2]
sys.path.insert(0,str(repo/'scripts'))
spec=importlib.util.spec_from_file_location('captured',repo/'scripts/bench-captured-apps.py');m=importlib.util.module_from_spec(spec);sys.modules['captured']=m;spec.loader.exec_module(m)
manifest=json.loads((root/'manifest.json').read_text());binary=Path(manifest['binaries']['bald']['path'])
assert hashlib.sha256(binary.read_bytes()).hexdigest()==manifest['binaries']['bald']['sha256']
with gzip.open(root/'mold-primary.json.gz','rt') as f:rows=json.load(f)['results']
output=Path('/tmp/bald-ext4-qualification/lto-profile.out');results=[]
for project in ('iotop','redis'):
 row=next(r for r in rows if r['project_id']==project and r['lto_stratum']=='full-lto')
 for trial in range(3):
  m.clean_output(output)
  inv=m.cached_invocation(row['a_invocation'],driver=binary.parent,output=output);inv['command'].append('--stats')
  elapsed,rc,drained,diagnostic=m.bench_exec.run(inv['command'],cwd=inv['cwd'],environment=inv['environment'],timeout=300)
  assert rc==0 and drained,diagnostic
  phases={name:float(ms) for name,ms in re.findall(r'bald:\s+([\w-]+):\s+([\d.]+) ms',diagnostic)}
  lto=phases['lto'];result=dict(project=project,trial=trial,wall_ms=elapsed,lto_ms=lto,outside_lto_ms=elapsed-lto,lto_percent=100*lto/elapsed,diagnostic=diagnostic)
  results.append(result);m.clean_output(output)
  print({k:v for k,v in result.items() if k!='diagnostic'},flush=True)
(root/'final-lto-profiles.json').write_text(json.dumps({'binary_sha256':manifest['binaries']['bald']['sha256'],'note':'Three diagnostic runs per remaining full-LTO case; --stats adds overhead. Outside-LTO time includes process and instrumentation overhead, not just native linker work.','results':results},indent=2)+'\n')
