import subprocess,os,gzip,json
from pathlib import Path
root=Path('/workspace/bench-cloud/profile-2026-10-11');perf='/workspace/tooling/llvm/usr/bin/perf'
for case in ['ripgrep-debug','chain-2000','ripgrep-release']:
 for threads in [1,4]:
  for arm in ['bald','wild']:
   label=f'{arm}-{case}-t{threads}';data=root/(label+'.data');log=root/(label+'.log');report=root/(label+'.txt')
   if not report.exists() or not report.stat().st_size:
    with log.open('w') as f:subprocess.run([perf,'record','-q','-e','cpu-clock:u','-F','997','--call-graph','dwarf,4096','-o',str(data),'--','python',str(root/'link-loop.py'),arm,case,str(threads),'24'],stdout=f,stderr=f,check=True)
    with report.open('w') as f:subprocess.run([perf,'report','--stdio','--no-inline','--percentage','relative','--show-nr-samples','--percent-limit','0.8','-i',str(data),'--comms',arm,'--no-children','--sort','symbol','-g','none'],stdout=f,check=True)
   with (root/(label+'-comms.txt')).open('w') as f:subprocess.run([perf,'report','--stdio','--no-inline','--show-nr-samples','--percent-limit','0.1','-i',str(data),'--no-children','--sort','comm','-g','none'],stdout=f,check=True)
   archive=data.with_suffix('.data.gz')
   with data.open('rb') as inp,gzip.open(archive,'wb',compresslevel=1) as out:
    import shutil;shutil.copyfileobj(inp,out)
   data.unlink()
   print(label,flush=True)
