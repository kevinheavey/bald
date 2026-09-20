"""Untimed routing/phase observations; never mix these samples into timings."""
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "scripts"))
from bench_env import controlled_environment

root = Path('/tmp/bald-article-improve/route-observations')
root.mkdir(exist_ok=True)
for workload in ['clang-release', 'godot-debug']:
    for arm, binary in [('base', '/home/user/reference/bald-captured-apps/linkers/article-20260920/bald'),
                        ('workers', '/tmp/bald-article-improve/bald-workers-final')]:
        env = controlled_environment()
        env.update(BALD_CACHE='off', BALD_ROUTE_DIR=str(root), BALD_ROUTE_WORKLOAD_ID=workload+'-'+arm)
        out = root/'output'
        out.unlink(missing_ok=True)
        result = subprocess.run([binary, '@rsp', '--no-fork', '--stats', '-o', str(out)],
            cwd=Path('/dev/shm/bald-article-inputs/bench')/workload, env=env, capture_output=True, text=True, check=True)
        (HERE/(workload+'-'+arm+'-phases.txt')).write_text(result.stdout+result.stderr)
        out.unlink()
records = [json.loads(p.read_text()) for p in root.glob('*.json')]
(HERE/'route-observations.json').write_text(json.dumps(records, indent=2)+'\n')
