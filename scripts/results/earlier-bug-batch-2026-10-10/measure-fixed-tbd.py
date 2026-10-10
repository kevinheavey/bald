from pathlib import Path
import argparse, ctypes, hashlib, json, math, os, platform, re, statistics, subprocess, sys
ROOT=Path('/root/projects/bald');sys.path.insert(0,str(ROOT/'scripts'))
import bench_env, bench_exec, bench_manifest, bench_stats
BASE=ROOT/'target/earlier-bug-perf';record=ROOT/'scripts/results/earlier-bug-batch-2026-10-10';record.mkdir(parents=True,exist_ok=True)
manifest=json.loads((BASE/'manifest.json').read_text());c=next(c for c in manifest['cases'] if c['format']=='macho-tbd');manifest['cases']=[c,{**c,'format':'macho-tbd-no-fork','command':c['command']+['--no-fork','--threads=1']}];env=bench_env.cold_link_environment()
builds={'before':Path('/tmp/bald-earlier-before'),'after':Path('/tmp/bald-earlier-tbd-fixed')}
def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def assert_idle():
 commands=subprocess.check_output(['ps','-eo','comm='],text=True).splitlines()
 bad=[c.strip() for c in commands if c.strip() in {'rustc','clang','clang++','cc1','cc1plus','gcc','g++','ld.lld','lld-link','valgrind','callgrind-amd64-'}]
 if bad:raise RuntimeError(f'Compiler/instrumentation interference: {bad}')
def verify(c):
 out=c['output'];fmt=c['backend'];name=c['format']
 if fmt=='elf':
  code='import ctypes,sys; l=ctypes.CDLL(sys.argv[1]); f=l.step0; f.argtypes=[ctypes.c_int]; f.restype=ctypes.c_int; assert f(7)==507'
  subprocess.run([sys.executable,'-I','-c',code,out],check=True,env=env)
 elif fmt=='wasm':subprocess.run(['/tmp/bald-wasm-validate',out],check=True)
 else:
  subprocess.run(['llvm-readobj','--file-headers','--sections',out],check=True,stdout=subprocess.DEVNULL,stderr=subprocess.PIPE)
  expected={f'step{i}' for i in range(manifest['objects'])}|{f'extra{i}_{j}' for i in range(manifest['objects']) for j in range(manifest['extra_functions'])}
  if fmt=='pe':
   text=subprocess.check_output(['llvm-readobj','--coff-exports','--coff-imports',out],text=True)
   found=set(re.findall(r'Name: ((?:step\d+|extra\d+_\d+|consumer))\b',text))
   if name in ('pe-import-archive','pe-dll'):
    assert 'consumer' in found and re.search(r'Symbol: step0\b',text)
   else:assert found==expected,(name,len(found))
  else:
   text=subprocess.check_output(['llvm-nm','--extern-only','--defined-only',out],text=True)
   found=set(re.findall(r'\b_((?:step\d+|extra\d+_\d+|consumer))\b',text))
   if name in ('macho-dylib','macho-tbd','macho-tbd-no-fork'):assert found=={'consumer'}
   else:assert found==expected,(name,len(found))
report={'scope':'post-fix text-stub comparison against the pre-17-commit baseline; candidate also includes the later batch; not canonical scorecard','baseline_commit':subprocess.check_output(['git','rev-parse','c866c6c7'],cwd=ROOT,text=True).strip(),'after_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),'build_command':'scripts/build-release.sh -p bald','builds':{k:{'path':str(v),'sha256':sha(v)} for k,v in builds.items()},'host':platform.platform(),'host_controls':bench_manifest.linux_host_controls(),'load_start':os.getloadavg(),'filesystem':subprocess.check_output(['findmnt','-T',str(BASE),'-no','FSTYPE'],text=True).strip(),'environment':{k:env[k] for k in ('BALD_CACHE','LANG','LC_ALL','TZ')},'fork':'matched per cell: default or --no-fork --threads=1','regime':'warm inputs; fresh disk-backed outputs; four warmup pairs; 240 balanced rounds, each AB then BA; identical preparation before every arm','estimand':'before/after geometric mean, Student-t interval of balanced log ratios; 1% practical margin','cases':[]}
identities={}
previous=record/'fixed-tbd-timings.json'
if previous.exists():
 old=json.loads(previous.read_text());assert old['builds']==report['builds']
 report=old
 paths={Path(path) for item in old['cases'] for path in item['input_paths']}
 prior=json.loads((record/'fixed-tbd-inputs.json').read_text())
 used={str(path):prior[str(path)] for path in paths}
 assert not bench_manifest.changed_file_identities(used), 'Previously measured inputs changed'
 identities.update(used)
 report.setdefault('resumed_after_fixture_correction','An include-only benchmark fixture accidentally replaced the default section layout and failed its runtime preflight. It was changed to an EXTERN directive before being measured. Earlier samples retained: every earlier input ctime predates the first run, with identical binary identities.')
 report['pe_archive_fixture_correction']='The synthetic archive initially collided with the import-library sidecar of another benchmark. It was renamed and regenerated before timing, after the export preflight caught the collision.'
for c in manifest['cases']:
 if any(item['format']==c['format'] for item in report['cases']):continue
 assert_idle();out=Path(c['output']);inputs=set()
 for arm,binary in builds.items():
  code,diagnostic,opened=bench_manifest.trace_command_inputs([str(binary),*c['command']],cwd=ROOT,environment=env,trace=BASE/f"{c['format']}-{arm}.strace",excluded=[out,out.with_suffix('.lib')])
  if code:raise RuntimeError(diagnostic)
  inputs.update(opened);verify(c)
 identities.update(bench_manifest.file_identities(inputs))
 (record/'fixed-tbd-inputs.json').write_text(json.dumps(identities,indent=2)+'\n')
 sample={'before':[],'after':[]};balanced={'before':[],'after':[]};digest=None
 for pair in range(484):
  hashes={}
  for arm in (['before','after'] if pair%2==0 else ['after','before']):
   assert_idle();bench_exec.remove_output(out)
   ms,code,drained,diagnostic=bench_exec.run([str(builds[arm]),*c['command']],cwd=ROOT,environment=env)
   if code or not drained:raise RuntimeError(diagnostic)
   hashes[arm]=sha(out)
   if pair>=4:sample[arm].append(ms)
  if hashes['before']!=hashes['after']:raise RuntimeError(f"Output differs for {c['format']}")
  digest=hashes['after']
  if pair>=4 and pair%2==1:
   for arm in builds:balanced[arm].append(math.sqrt(sample[arm][-2]*sample[arm][-1]))
 verify(c);assert_idle();ratio=bench_stats.paired_ratio(balanced['after'],balanced['before'])
 item={**c,'samples_ms':sample,'balanced_rounds_ms':balanced,'median_ms':{k:statistics.median(v) for k,v in sample.items()},'before_over_after':ratio,'verdict':bench_stats.verdict(ratio),'identical_output':True,'output_sha256':digest,'input_paths':sorted(str(p) for p in inputs)}
 report['cases'].append(item);(record/'fixed-tbd-timings.json').write_text(json.dumps(report,indent=2)+'\n')
 print(c['format'],ratio,item['verdict'],flush=True)
assert not bench_manifest.changed_file_identities(identities)
report['load_end']=os.getloadavg();report['unchanged_input_manifest']=True
(record/'fixed-tbd-timings.json').write_text(json.dumps(report,indent=2)+'\n');(record/'fixed-tbd-inputs.json').write_text(json.dumps(identities,indent=2)+'\n')
