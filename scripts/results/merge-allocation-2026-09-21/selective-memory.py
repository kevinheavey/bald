"""Separate peak-RSS diagnostic; not a competitive wall-time experiment."""
import hashlib, json, statistics, subprocess, sys, tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from bench_env import controlled_environment
from bench_stats import balanced_pair_orders
bins={'base':'/tmp/bald-cpp-candidates/godot-direct-pgo','candidate':'/tmp/bald-cpp-candidates/merge-selective-pgo'}
env=controlled_environment();env['BALD_CACHE']='off'
report={'diagnostic_only':True,'mode':'reused output, no-fork for full process accounting','binaries':{k:{'path':v,'sha256':hashlib.sha256(Path(v).read_bytes()).hexdigest()} for k,v in bins.items()},'workloads':[]}
with tempfile.TemporaryDirectory(prefix='bald-godot-memory-',dir='/tmp') as tmp:
    for work in ['godot-debug','blender-debug']:
        cwd=Path('/dev/shm/bald-article-inputs/bench')/work
        commands={k:[v,'@rsp','--no-fork','-o',str(Path(tmp)/(k+'.out'))] for k,v in bins.items()}
        for k,cmd in commands.items():
            subprocess.run(cmd,cwd=cwd,env=env,check=True,capture_output=True)
        samples=[]
        for index,order in enumerate(balanced_pair_orders(4,'memory-'+work)):
            for ch in order:
                arm='base' if ch=='A' else 'candidate';stats=Path(tmp)/'time.txt'
                subprocess.run(['/usr/bin/time','-f','%M %U %S %e','-o',str(stats),*commands[arm]],cwd=cwd,env=env,check=True,capture_output=True)
                rss,user,system,wall=map(float,stats.read_text().split())
                samples.append({'round':index,'arm':arm,'peak_rss_kib':rss,'user_s':user,'system_s':system,'wall_s_diagnostic_only':wall})
        row={'workload':work,'commands':commands,'samples':samples,'median_peak_rss_kib':{arm:statistics.median(s['peak_rss_kib'] for s in samples if s['arm']==arm) for arm in bins}}
        report['workloads'].append(row);print(work,row['median_peak_rss_kib'],flush=True)
        for arm in bins: (Path(tmp)/(arm+'.out')).unlink()
Path(__file__).with_suffix('.json').write_text(json.dumps(report,indent=2)+'\n')
