"""Paired parser diagnostics; each observation starts a fresh process."""
import hashlib
import json
import math
import os
from pathlib import Path
import statistics
import subprocess
import sys
sys.path.insert(0, '/workspace/bench-cloud')
import run as c

root = Path('/workspace/bench-cloud/args-paths-2026-10-11')
os.sched_setaffinity(0, sorted(os.sched_getaffinity(0))[:2])
env = c.bench_env.cold_link_environment()
binaries = {arm: root/(arm+'-probe') for arm in ['before', 'after']}
report = dict(method='paired fresh-process phase diagnostic; log ratios clustered by 16 independent blocks of 16 pairs per case; not full linker speedup',
              affinity=sorted(os.sched_getaffinity(0)), samples=[], blocks=[], rows=[],
              binaries={arm: dict(path=str(p), sha256=hashlib.sha256(p.read_bytes()).hexdigest()) for arm, p in binaries.items()})

def save():
    (root/'normalized-phases.json').write_text(json.dumps(report, indent=2)+'\n')

def cpu():
    return dict((k, int(v)) for k, v in (line.split() for line in Path('/sys/fs/cgroup/cpu.stat').read_text().splitlines()))

for case in c.workloads():
    if case['name'] not in ['chain-9', 'chain-2000', 'ripgrep-debug', 'ripgrep-release']:
        continue
    args = c.command(case, 'bald', 1, root/'unused-output')[1:]
    cold_logs, warm_logs = [], []
    for block in range(16):
        c.bench_host.assert_no_compilers()
        busy_start = c.bench_host.wait_for_quiet_host(timeout=10)
        assert busy_start <= 1
        start = cpu()
        values = {arm: [] for arm in binaries}
        for round_, order in enumerate(c.bench_stats.balanced_arm_orders(list(binaries), 16, f'args-paths:{case["name"]}:{block}')):
            for arm in order:
                p = subprocess.run([str(binaries[arm]), *args], cwd=case['cwd'], env=env,
                                   capture_output=True, text=True, check=True)
                value = json.loads(p.stdout)
                assert value['expanded_argc'] == len(args)
                values[arm].append(value)
                report['samples'].append(dict(case=case['name'], block=block, round=round_, arm=arm, **value))
        end = cpu()
        busy_end = c.bench_host.wait_for_quiet_host(timeout=10)
        valid = end['nr_throttled'] == start['nr_throttled'] and busy_end <= 1
        report['blocks'].append(dict(case=case['name'], block=block, start=start, end=end, busy_start=busy_start, busy_end=busy_end, valid=valid))
        if not valid:
            report['status'] = 'invalid-interference'
            save()
            raise RuntimeError('Interference detected; no discarded observations or retry')
        for key, logs in [('cold_parse_ns', cold_logs), ('warm_parse_ns', warm_logs)]:
            logs.append(statistics.mean(math.log(b[key]/a[key]) for b, a in zip(values['before'], values['after'])))
        if (block+1) % 8 == 0:
            print(case['name'], 'blocks', block+1, flush=True)
            save()
    samples = [x for x in report['samples'] if x['case'] == case['name']]
    row = dict(case=case['name'], cold_ratio=c.bench_stats.paired_ratio([1.0]*len(cold_logs), [math.exp(x) for x in cold_logs]),
               warm_ratio=c.bench_stats.paired_ratio([1.0]*len(warm_logs), [math.exp(x) for x in warm_logs]),
               medians_us={arm: {key: statistics.median(x[key] for x in samples if x['arm'] == arm)/1000
                                 for key in ['cold_parse_ns', 'warm_parse_ns']} for arm in binaries})
    report['rows'].append(row)
    print(json.dumps(row), flush=True)
    save()
report['status'] = 'completed'
save()
