"""Select minimum Wild/Bald point ratio for diagnosis; selection does not qualify a lead."""
import gzip,json,shutil,subprocess
from pathlib import Path
r=Path(__file__).parent;data=json.loads((r/'reference-corpus-inference.json').read_text());target=min((x for x in data['rows'] if x['numerator']=='wild'),key=lambda x:x['ratio'][0]);(r/'profile-selection.json').write_text(json.dumps(dict(selection='Smallest Wild/Bald point ratio among 28 original corpus/thread cells; exploratory ranking only',target=target,repeats_per_arm=128,event='cpu-clock:u',frequency=997,callgraph='dwarf,4096',limits='Sampled user-CPU shares, not wall-time savings; two-CPU affinity like reference comparison'),indent=2)+'\n')
perf='/workspace/tooling/llvm/usr/bin/perf'
for arm in ['bald','wild']:
 label=f'profile-{arm}';p=r/(label+'.data')
 with (r/(label+'.log')).open('w') as f:subprocess.run([perf,'record','-q','-e','cpu-clock:u','-F','997','--call-graph','dwarf,4096','-o',str(p),'--','python3',str(r/'profile-loop.py'),arm,target['case'],str(target['threads']),'128'],stdout=f,stderr=f,check=True)
 with (r/(label+'.txt')).open('w') as f:subprocess.run([perf,'report','--stdio','--no-inline','--percentage','relative','--show-nr-samples','--percent-limit','0.5','-i',str(p),'--comms',arm,'--no-children','--sort','symbol','-g','none'],stdout=f,check=True)
 with (r/(label+'-callers.txt')).open('w') as f:subprocess.run([perf,'report','--stdio','--no-inline','--percentage','relative','--percent-limit','2','-i',str(p),'--comms',arm,'--no-children','--sort','symbol','-g','graph,1,caller'],stdout=f,check=True)
 with p.open('rb') as inp,gzip.open(str(p)+'.gz','wb',compresslevel=1) as out:shutil.copyfileobj(inp,out)
 p.unlink();print(label,target['case'],target['threads'],flush=True)
