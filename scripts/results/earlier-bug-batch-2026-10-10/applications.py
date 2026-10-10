from pathlib import Path
import json, os, subprocess, sys
root=Path('/root/projects/bald');sys.path.insert(0,str(root/'scripts'))
import bench_env,bench_manifest,bench_stats
record=root/'scripts/results/earlier-bug-batch-2026-10-10';base=root/'target/earlier-bug-perf';corpus=Path('/home/user/reference/mold-readme/bench')
workloads=['clang-release','blender-release','godot-debug','blender-debug'];builds={'before':Path('/tmp/bald-earlier-before'),'after':Path('/tmp/bald-earlier-after')};env=bench_env.controlled_environment();env['BALD_CACHE']='off';identities={};traces=[]
for workload in workloads:
 cwd=corpus/workload;out=base/(workload+'.out');inputs=set()
 for arm,binary in builds.items():
  command=[str(binary),'@rsp','-o',str(out),'--threads=4']
  code,diagnostic,opened=bench_manifest.trace_command_inputs(command,cwd=cwd,environment=env,trace=base/(workload+'-'+arm+'.strace'),excluded=[out])
  if code:raise RuntimeError(diagnostic)
  inputs.update(opened)
 identities.update(bench_manifest.file_identities(inputs));out.unlink(missing_ok=True);traces.append({'workload':workload,'inputs':sorted(map(str,inputs))})
command=[sys.executable,'-I',str(root/'scripts/bench-article.py'),'--candidate',str(builds['after']),'--control',str(builds['before']),'--name','application-timings','--rounds','64','--workloads',','.join(workloads),'--modes','fresh,reuse','--filesystems','ext4','--threads','4','--fork','--input-root',str(corpus),'--output-dir',str(record)]
subprocess.run(command,check=True,cwd=root,env=env)
assert not bench_manifest.changed_file_identities(identities)
(record/'application-inputs.json').write_text(json.dumps(identities,indent=2)+'\n')
p=record/'application-timings.json';r=json.loads(p.read_text());r.update(baseline_commit=subprocess.check_output(['git','rev-parse','c866c6c7'],cwd=root,text=True).strip(),after_commit=subprocess.check_output(['git','rev-parse','f9ff5433'],cwd=root,text=True).strip(),unchanged_input_manifest=True,host_controls=bench_manifest.linux_host_controls(),resolved_workloads=traces,scope='four native applications, fresh/reused outputs, ext4, four threads, fork; not canonical scorecard')
for c in r['cells']:c['verdict']=bench_stats.verdict(c['base_over_candidate'])
p.write_text(json.dumps(r,indent=2)+'\n')
print('Application input identities unchanged',flush=True)
