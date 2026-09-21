"""Run an untimed instrumented table census; apply census.patch first."""
import argparse, hashlib, json, subprocess, sys, tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from bench_env import controlled_environment
p = argparse.ArgumentParser()
p.add_argument('--binary', required=True)
p.add_argument('--json', required=True, type=Path)
a = p.parse_args()
binary = str(Path(a.binary).resolve())
env = controlled_environment(); env['BALD_CACHE'] = 'off'
rows = []
with tempfile.TemporaryDirectory(prefix='bald-table-census-') as tmp:
    for work in ['clang-release', 'blender-release', 'godot-debug', 'blender-debug']:
        proc = subprocess.run([binary, '@rsp', '--no-fork', '-o', tmp+'/out'],
            cwd='/dev/shm/bald-article-inputs/bench/'+work, env=env,
            capture_output=True, text=True, check=True)
        tables = [list(map(int, line.split()[1:])) for line in proc.stderr.splitlines()
                  if line.startswith('MERGE_TABLE ')]
        row = {'workload': work, 'tables_used_buckets': tables,
               'used': sum(t[0] for t in tables), 'buckets': sum(t[1] for t in tables)}
        rows.append(row)
        print(work, row['used'], row['buckets'], flush=True)
        Path(tmp+'/out').unlink()
a.json.write_text(json.dumps({'diagnostic_only': True,
    'binary_sha256': hashlib.sha256(Path(binary).read_bytes()).hexdigest(),
    'workloads': rows}, indent=2)+'\n')
