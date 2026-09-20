"""Compare filesystem sensitivity using unchanged historical and pre-fix binaries."""
import gzip,hashlib,importlib.util,json,random,statistics,sys,subprocess
from pathlib import Path
root=Path(__file__).resolve().parent;repo=root.parents[2];sys.path.insert(0,str(repo/'scripts'))
spec=importlib.util.spec_from_file_location('captured',repo/'scripts/bench-captured-apps.py');b=importlib.util.module_from_spec(spec);sys.modules['captured']=b;spec.loader.exec_module(b)
arms=json.loads((root/'replay.json').read_text())['arms']; names=['bald-aug25','bald-before-fixes','wild-aug12','wild-now']
locations={'disk':Path('/tmp/bald-loss-attribution-disk'),'tmpfs':Path('/dev/shm/bald-loss-attribution-fs')}
for path in locations.values():path.mkdir(exist_ok=True)
with gzip.open(root.parent/'captured-optimization-2026-09-19/mold.json.gz','rt') as f:rows=json.load(f)['results']
report={'runs':3,'filesystems':{k:subprocess.check_output(['findmnt','-n','-o','FSTYPE','-T',str(p)],text=True).strip() for k,p in locations.items()},'arms':{n:arms[n] for n in names},'results':[]}
for project in ['mise','rainfrog']:
 row=next(r for r in rows if r['project_id']==project and r['lto_stratum']=='non-lto');samples={fs+':'+n:[] for fs in locations for n in names}
 for trial in range(-1,3):
  order=list(samples);random.Random(9171+trial).shuffle(order)
  for key in order:
   fs,name=key.split(':');output=locations[fs]/'output';b.clean_output(output)
   driver=Path('/dev/shm/bald-loss-attribution')/name
   assert hashlib.sha256((driver/'ld').read_bytes()).hexdigest()==arms[name]['sha256']
   inv=b.cached_invocation(row['a_invocation'],driver=driver,output=output)
   elapsed,rc,drained,diag=b.bench_exec.run(inv['command'],cwd=inv['cwd'],environment=inv['environment'],timeout=300)
   assert rc==0 and drained and b.validate_elf(output,rc)[0],diag
   if trial>=0:samples[key].append(elapsed)
   b.clean_output(output)
 r={'project':project,'samples_ms':samples,'median_ms':{k:statistics.median(v) for k,v in samples.items()}}
 report['results'].append(r);(root/'filesystems.json').write_text(json.dumps(report,indent=2)+'\n');print(r['project'],r['median_ms'],flush=True)
