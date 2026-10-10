from pathlib import Path
import json,subprocess,sys,re
root=Path('/root/projects/bald');sys.path.insert(0,str(root/'scripts'));import bench_env
record=root/'scripts/results/earlier-bug-batch-2026-10-10';base=root/'target/earlier-bug-perf';m=json.loads((base/'manifest.json').read_text());env=bench_env.cold_link_environment();env['RAYON_NUM_THREADS']='1';report=[]
for c in m['cases']:
 if c['format'] in ('elf-response','macho-tbd'):continue
 counts={}
 flags=[] if c['backend']=='wasm' else ['--no-fork','--threads=1']
 for arm in ('before','after'):
  call=base/(c['format']+'-'+arm+'.callgrind');binary='/tmp/bald-earlier-'+arm
  Path(c['output']).unlink(missing_ok=True)
  command=['valgrind','--tool=callgrind','--callgrind-out-file='+str(call),binary,*c['command'],*flags]
  r=subprocess.run(command,cwd=root,env=env,stdout=subprocess.DEVNULL,stderr=subprocess.PIPE,text=True)
  if r.returncode:raise RuntimeError(r.stderr)
  counts[arm]=int(re.search(r'^summary: (\d+)',call.read_text(),re.M).group(1))
  annotation=subprocess.check_output(['callgrind_annotate','--auto=no','--inclusive=no','--threshold=99',str(call)],text=True,stderr=subprocess.DEVNULL)
  (record/(c['format']+'-'+arm+'-instructions.txt')).write_text('\n'.join(line.rstrip() for line in annotation.splitlines()).rstrip()+'\n')
 item={'workload':c['format'],'instructions':counts,'delta_percent':100*(counts['after']/counts['before']-1),'command_flags':flags,'environment':{'BALD_CACHE':env['BALD_CACHE'],'RAYON_NUM_THREADS':'1'}};item.update(baseline_commit='c866c6c7',after_commit='f9ff5433');report.append(item);print(item,flush=True)
(record/'additional-instructions.json').write_text(json.dumps(report,indent=2)+'\n')
