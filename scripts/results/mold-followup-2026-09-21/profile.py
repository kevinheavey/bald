"""Same-mode, separate diagnostic cycle profiles; never competitive timings."""
import hashlib, json, subprocess, sys, tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from bench_env import controlled_environment
root = Path(__file__).resolve().parent
env = controlled_environment(); env['BALD_CACHE'] = 'off'; env['DEBUGINFOD_URLS'] = ''
bins = {'bald': '/tmp/bald-cpp-candidates/merge-selective-pgo', 'mold': '/home/user/reference/bald-captured-apps/linkers/latest-20260919-captured/mold/ld'}
report = {'diagnostic_only': True, 'mode': 'reused ext4 output, no-fork; four full links per profile', 'binaries': {k: {'path': v, 'sha256': hashlib.sha256(Path(v).read_bytes()).hexdigest()} for k,v in bins.items()}, 'profiles': []}
with tempfile.TemporaryDirectory(prefix='bald-mold-followup-', dir='/tmp') as tmp:
 for work in ['clang-release', 'blender-release', 'godot-debug', 'blender-debug']:
  for arm, binary in bins.items():
   cwd = '/dev/shm/bald-article-inputs/bench/'+work
   out = Path(tmp)/'out'; data = Path(tmp)/'perf.data'
   cmd = [binary, '@rsp', '--no-fork', '-o', str(out)]
   subprocess.run(cmd,cwd=cwd,env=env,check=True,capture_output=True)
   command = ['perf','record','-q','-e','cycles','-F','499','--call-graph','dwarf,8192','-o',str(data),'--','bash','-c','for i in 1 2 3 4; do "$@" || exit; done','bald-perf',*cmd]
   proc = subprocess.run(command,cwd=cwd,env=env,capture_output=True,text=True);proc.check_returncode()
   for mode, extra in [('self',['--no-children']),('inclusive',['--children'])]:
    result = subprocess.run(['perf','report','--stdio','--no-inline','--call-graph','none','--percent-limit','0.5','-i',str(data),*extra],env=env,capture_output=True,text=True,check=True)
    (root/f'{work}.{arm}.{mode}.txt').write_text('\n'.join(line.rstrip() for line in (result.stdout+result.stderr).splitlines())+'\n')
   report['profiles'].append({'workload':work,'arm':arm,'command':command,'stderr':proc.stderr})
   (root/'profiles.json').write_text(json.dumps(report,indent=2)+'\n')
   print(work,arm,'complete',flush=True)
   out.unlink(); data.unlink()
