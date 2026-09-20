"""Isolate dynsym construction with instrumented serial/parallel development builds."""
import json
import re
import statistics
import sys
from pathlib import Path

root = Path(__file__).resolve().parent
sys.path.insert(0, str(root.parents[2] / 'scripts'))
import bench_env
import bench_exec
import bench_stats

rows = json.loads((root / 'v1.json').read_text())['results']
env = bench_env.controlled_environment()
env['BALD_CACHE'] = '0'
results = []
for name in ('scale-4096-auto', 'scale-16384-auto', 'scale-262144-auto', 'shared-registry-auto', 'generated-api-server-auto', 'xplr'):
    row = next(row for row in rows if row['name'] == name)
    samples = {'serial': [], 'parallel': []}
    orders = bench_stats.balanced_arm_orders(list(samples), 12, name)
    for order in [['serial', 'parallel']] + orders:
        for arm in order:
            output = Path('/tmp/bald-symbol-ideas/diagnostic.out')
            output.unlink(missing_ok=True)
            command = [f'/tmp/bald-symbol-ideas/diag-{arm}', *row['argv'], '-o', str(output)]
            elapsed, rc, drained, diagnostic = bench_exec.run(command, cwd=row['cwd'], environment=env)
            assert rc == 0 and drained, diagnostic
            match = re.search(r'symbol-diagnostic: ([\d.]+) ([\d.]+)', diagnostic)
            assert match, diagnostic
            samples[arm].append(dict(emit_ms=float(match[1]), total_ms=float(match[2]), wall_ms=elapsed))
            output.unlink()
    samples = {k: v[1:] for k, v in samples.items()}
    medians = {k: {field: statistics.median(s[field] for s in v) for field in v[0]} for k, v in samples.items()}
    results.append(dict(name=name, samples=samples, medians=medians, orders=orders))
    print(name, medians, flush=True)
    (root / 'emission-diagnostic.json').write_text(json.dumps(results, indent=2) + '\n')
