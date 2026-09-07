"""Rehash completed temporary diagnostic outputs before reclaiming explicit files.
Never accepts a scored comparison directory. Keeps the original report, logs,
responses, runtime support, source/tool binaries and every measured timing.
"""
import hashlib,importlib.util,json,shutil,sys
from contextlib import ExitStack
from datetime import datetime,timezone
from pathlib import Path
repo=Path(r'C:\src\bald-perf');sys.path.insert(0,str(repo/'scripts'))
import windows_app_common as c
spec=importlib.util.spec_from_file_location('ch',repo/'scripts/bench-chromium-windows.py');ch=importlib.util.module_from_spec(spec);spec.loader.exec_module(ch)
name=sys.argv[1]
assert name in {'icf-pool-screen','windows-optim-paired-blender-icf','windows-optim-paired-clang-icf','windows-optim-paired-blender-pool','windows-optim-paired-clang-pool'}
root=Path(r'D:\bald-workloads\perf-validation')/name
report_path=root/'diagnostic.json';original=c.record(report_path);report=json.loads(report_path.read_text())
assert report['complete'] and report['eligible_for_scored_comparison'] is False
assert report['retention']['rehashed_after_comparison']
audit_path=root/'diagnostic-reclamation.json';assert not audit_path.exists()
audit=dict(schema='bald.temporary-diagnostic-reclamation.v1',started_utc=datetime.now(timezone.utc).isoformat(),complete=False,report=original,script=c.record(Path(__file__)),verified=[],removed=[],free_before=shutil.disk_usage(root).free)
with ExitStack() as locks:
 locks.enter_context(ch.exclusive_build(Path(r'D:\bald-workloads')))
 locks.enter_context(ch.exclusive_build(Path(r'D:\chromium\src\out\BaldPerf')))
 for s in report['samples']:
  assert s['exit_code']==0 and not s.get('failure') and s['validation']['passed']
  assert s['artifacts']==s['validation']['artifacts']
  for a in s['artifacts']:
   path=Path(a['path']);assert path.is_relative_to(root) and path.name in {'app.exe','app.exe.pdb','app.exe.lib','app.exe.manifest'}
   assert not path.is_symlink() and c.record(path)==a
   audit['verified'].append(a)
 assert len(audit['verified'])==report['retention']['files']
 assert len({a['path'] for a in audit['verified']})==len(audit['verified'])
 c.save(audit_path,audit)
 for a in audit['verified']:
  Path(a['path']).unlink();audit['removed'].append(a['path']);c.save(audit_path,audit)
 assert c.record(report_path)==original
 audit.update(complete=True,finished_utc=datetime.now(timezone.utc).isoformat(),free_after=shutil.disk_usage(root).free)
 c.save(audit_path,audit)
 print('COMPLETE',len(audit['removed']),audit['free_before'],audit['free_after'],flush=True)
