import hashlib,json,subprocess,sys,tempfile
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from bench_env import controlled_environment
bins={'base':'/tmp/bald-cpp-candidates/godot-direct-pgo','candidate':'/tmp/bald-cpp-candidates/merge-selective-pgo'}
env=controlled_environment();env['BALD_CACHE']='off'
report={'binaries':{k:{'path':v,'sha256':hashlib.sha256(Path(v).read_bytes()).hexdigest()} for k,v in bins.items()},'workloads':[]}
with tempfile.TemporaryDirectory(prefix='bald-direct-byte-audit-',dir='/tmp') as tmp:
    for work in ['clang-release','blender-release','godot-debug','blender-debug']:
        hashes={}
        for arm,binary in bins.items():
            out=Path(tmp)/'out'
            subprocess.run([binary,'@rsp','--no-fork','-o',str(out)],cwd='/dev/shm/bald-article-inputs/bench/'+work,env=env,check=True,capture_output=True)
            with out.open('rb') as f: hashes[arm]=hashlib.file_digest(f,'sha256').hexdigest()
            out.unlink()
        row={'workload':work,'hashes':hashes,'identical':hashes['base']==hashes['candidate']};report['workloads'].append(row);print(work,row['identical'],flush=True)
Path(__file__).with_suffix('.json').write_text(json.dumps(report,indent=2)+'\n')
assert all(row['identical'] for row in report['workloads'])
