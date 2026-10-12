"""Functional debugger check only; preserve ASLR; count general detector entries."""
import json,os,subprocess,sys
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
r=Path('/workspace/bench-cloud/cpu-startup-2026-10-11');env=c.bench_env.cold_link_environment()
env['LD_LIBRARY_PATH']='/workspace/tooling/debugger/usr/lib/x86_64-linux-gnu:/workspace/tooling/llvm/usr/lib/x86_64-linux-gnu:/workspace/tooling/llvm/usr/lib/llvm-22/lib:'+env.get('LD_LIBRARY_PATH','')
case=c.workloads()[0];out=c.OUT/'detector-functional';rows=[]
script=r/'detector.gdb'
script.write_text('set pagination off\nset disable-randomization off\nset $detector_hits = 0\nbreak _RNvNtNtCs2isY2vBRLTu_10std_detect6detect5cache21detect_and_initialize\ncommands\n silent\n set $detector_hits = $detector_hits + 1\n continue\nend\nrun\nprintf "DETECTOR_HITS=%d\\n", $detector_hits\n')
for arm in ['before','after1']:
 cmd=c.command(case,'bald',1,out);cmd[0]=f'/tmp/bald-cpu-cloud-20261011/{arm}/bald'
 p=subprocess.run(['/workspace/tooling/debugger/usr/bin/gdb','--batch','-x',str(script),'--args',*cmd],cwd=case['cwd'],env=env,capture_output=True,text=True,timeout=120)
 (r/f'detector-{arm}.log').write_text(p.stdout+p.stderr)
 assert p.returncode==0 and 'exited normally' in p.stdout and c.verify(case,out,env),(arm,p.returncode,p.stdout[-600:],p.stderr[-600:])
 matches=[l for l in p.stdout.splitlines() if l.startswith('DETECTOR_HITS=')];assert len(matches)==1
 hits=int(matches[0].split('=')[1]);rows.append(dict(arm=arm,detector_entries=hits,verified=True));c.bench_exec.remove_output(str(out));print(arm,hits,flush=True)
assert [x['detector_entries'] for x in rows]==[1,0],rows
(r/'detector-check.json').write_text(json.dumps({'status':'passed','scope':'Debugger diagnostic, not timed benchmarking; ASLR retained','rows':rows},indent=2)+'\n')
