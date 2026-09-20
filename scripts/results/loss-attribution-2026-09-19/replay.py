"""Short same-host historical-binary replay of the eight most recent losses."""
import argparse,gzip,hashlib,importlib.util,json,random,statistics,sys
from pathlib import Path
root=Path(__file__).resolve().parent;repo=root.parents[2];sys.path.insert(0,str(repo/'scripts'))
spec=importlib.util.spec_from_file_location('captured',repo/'scripts/bench-captured-apps.py');bench=importlib.util.module_from_spec(spec);sys.modules['captured']=bench;spec.loader.exec_module(bench)
linkers=Path('/home/user/reference/bald-captured-apps/linkers')
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--remaining-mold',action='store_true')
args=parser.parse_args()
arms={
 'bald-aug25':linkers/'r372/ld',
 'bald-before-fixes':linkers/'latest-20260919-captured/bald/ld',
 'bald-before-no-branch':linkers/'latest-20260919-captured/bald/ld',
 'bald-now':linkers/'optimization-20260919-v2/bald/ld',
 'wild-aug12':Path('/tmp/wild-pgo-driver-20260812/ld'),
 'wild-sep16':Path('/tmp/bald-many-core-2026-09-16/wild-pgo/use/release/wild'),
 'wild-now':linkers/'latest-20260919-captured/wild/ld',
 'mold-old-cpp':Path('/home/user/reference/mold/build/mold'),
 'mold-now':linkers/'latest-20260919-captured/mold/ld'}
if args.remaining_mold:
 arms={'bald-correctness-fixed':linkers/'fixes-20260919/bald/ld',
       'mold-old-cpp':arms['mold-old-cpp'],'mold-now':arms['mold-now']}
work=Path('/dev/shm/bald-loss-attribution');work.mkdir(exist_ok=True)
identities={}
for name,path in arms.items():
 identities[name]={'source':str(path),'sha256':hashlib.sha256(path.read_bytes()).hexdigest()}
 if (root/'binaries.json').exists():
  expected=json.loads((root/'binaries.json').read_text()).get(name)
  if expected:assert identities[name]['sha256']==expected['sha256'],name
 driver=work/name;driver.mkdir(exist_ok=True)
 if not (driver/'ld').exists():(driver/'ld').symlink_to(path)
with gzip.open(root.parent/'captured-optimization-2026-09-19/mold.json.gz','rt') as source:rows=json.load(source)['results']
projects=['cargo-udeps','mise','onefetch','rainfrog','gitoxide','cargo-msrv','cargo-audit','ruff']
if args.remaining_mold:projects=projects[2:]
report_path=root/('remaining-mold.json' if args.remaining_mold else 'replay.json')
report={'runs':5,'seed':38194,'arms':identities,'notes':'Diagnostic replay, same cached invocation and warm inputs, fresh tmpfs outputs, cache off, native thread defaults. Different historical builds/PGO are not source-only bisections. No-branch arm disables a semantic optimization only to measure its cost.','results':[]}
for project in projects:
 row=next(r for r in rows if r['project_id']==project and r['lto_stratum']=='non-lto')
 samples={name:[] for name in arms}
 for trial in range(-1,5):
  order=list(arms);random.Random(38194+trial).shuffle(order)
  for name in order:
   output=work/'out';bench.clean_output(output)
   inv=bench.cached_invocation(row['a_invocation'],driver=work/name,output=output)
   if name=='bald-before-no-branch':inv['command'].append('--no-branch-to-branch')
   elapsed,rc,drained,diagnostic=bench.bench_exec.run(inv['command'],cwd=inv['cwd'],environment=inv['environment'],timeout=300)
   valid,size=bench.validate_elf(output,rc)
   if not valid or not drained:raise RuntimeError((project,name,diagnostic))
   if trial>=0:samples[name].append(elapsed)
   bench.clean_output(output)
 record={'project':project,'samples_ms':samples,'median_ms':{n:statistics.median(s) for n,s in samples.items()}}
 report['results'].append(record);report_path.write_text(json.dumps(report,indent=2)+'\n');print(project,record['median_ms'],flush=True)
