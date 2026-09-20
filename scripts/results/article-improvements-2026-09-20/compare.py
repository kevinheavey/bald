"""Balanced full-link candidate comparison on article inputs, with byte validation."""
import argparse
import hashlib
import json
from pathlib import Path
import statistics
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from bench_env import controlled_environment
from bench_exec import run
from bench_stats import balanced_pair_orders, paired_ratio

HERE = Path(__file__).resolve().parent

def digest(path):
    return hashlib.file_digest(path.open('rb'), 'sha256').hexdigest()

def main():
    p=argparse.ArgumentParser();p.add_argument('--candidate',required=True);p.add_argument('--control',default='/home/user/reference/bald-captured-apps/linkers/article-20260920/bald');p.add_argument('--name',required=True);p.add_argument('--rounds',type=int,default=8);p.add_argument('--workloads',default='clang-release,blender-release,godot-debug,blender-debug');p.add_argument('--modes',default='fresh,reuse');p.add_argument('--filesystems',default='ext4,tmpfs');p.add_argument('--threads',type=int,default=0);a=p.parse_args()
    env=controlled_environment();env['BALD_CACHE']='off'
    bins={'base':a.control,'candidate':a.candidate}
    report={'binaries':{k:{'path':v,'sha256':digest(Path(v))} for k,v in bins.items()},'cells':[]}
    for workload in a.workloads.split(','):
      cwd=Path('/dev/shm/bald-article-inputs/bench')/workload
      for fs in a.filesystems.split(','):
       for mode in a.modes.split(','):
        root=Path('/tmp' if fs=='ext4' else '/dev/shm')/'bald-article-improve';root.mkdir(exist_ok=True)
        key=f'{workload}.{fs}.{mode}.t{a.threads or "auto"}';samples=[];hashes={}
        commands={k:[v,'@rsp','--no-fork','-o',str(root/(k+'.out'))]+([f'--threads={a.threads}'] if a.threads else []) for k,v in bins.items()}
        for k in bins:(root/(k+'.out')).unlink(missing_ok=True)
        orders=['AB']+balanced_pair_orders(a.rounds,key)
        for idx,order in enumerate(orders):
         for ch in order:
          arm='base' if ch=='A' else 'candidate';out=root/(arm+'.out')
          if mode=='fresh':out.unlink(missing_ok=True)
          ms,code,drained,err=run(commands[arm],cwd=cwd,environment=env,timeout=300)
          assert code==0 and drained,(key,arm,err)
          if idx==0:hashes[arm]=digest(out)
          samples.append({'arm':arm,'round':idx-1,'ms':ms})
          if mode=='fresh':out.unlink()
        assert hashes['base']==hashes['candidate'],(key,hashes)
        for k in bins:
         out=root/(k+'.out')
         if out.exists():assert digest(out)==hashes[k];out.unlink()
        values={k:[s['ms'] for s in samples if s['arm']==k and s['round']>=0] for k in bins}
        cell={'key':key,'commands':commands,'samples':samples,'orders':orders,'hashes':hashes,'medians_ms':{k:statistics.median(v) for k,v in values.items()},'base_over_candidate':paired_ratio(values['candidate'],values['base'],key)}
        report['cells'].append(cell);(HERE/(a.name+'.json')).write_text(json.dumps(report,indent=2)+'\n');print(key,cell['medians_ms'],cell['base_over_candidate'],flush=True)

if __name__=='__main__':main()
