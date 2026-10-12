#!/usr/bin/env python3
"""Separate fresh-process phase measurements from verified full links."""
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys

ROOT = Path('/workspace/bench-cloud/args-2026-10-11')
sys.path.insert(0, '/workspace/bench-cloud')
import run as c

os.sched_setaffinity(0, sorted(os.sched_getaffinity(0))[:2])
env = c.bench_env.cold_link_environment()
c.LINKERS['bald'] = Path('/workspace/bench-cloud/followup-install-root/bin/bald')
cases = [x for x in c.workloads() if x['name'] in
         ('chain-9', 'chain-2000', 'ripgrep-debug', 'ripgrep-release')]
report = dict(method='diagnostic only; fresh-process first calls plus 128 in-process repetitions; not a linker comparison',
              affinity=sorted(os.sched_getaffinity(0)), baseline=str(c.LINKERS['bald']),
              probe_sha256=hashlib.sha256((ROOT/'probe').read_bytes()).hexdigest(),
              samples=[], blocks=[], full_links=[], rows=[])
if '--resume-full-links' in sys.argv:
    report = json.loads((ROOT/'measurements.json').read_text())

def stat():
    return dict((k, int(v)) for k, v in
                (line.split() for line in Path('/sys/fs/cgroup/cpu.stat').read_text().splitlines()))

def save():
    (ROOT/'measurements.json').write_text(json.dumps(report, indent=2)+'\n')

def quiet():
    c.bench_host.assert_no_compilers()
    busy = c.bench_host.wait_for_quiet_host(timeout=10)
    assert busy <= 1, busy
    return busy

def finish(block, start, busy):
    end = stat()
    end_busy = c.bench_host.busy_cores()
    valid = end['nr_throttled'] == start['nr_throttled'] and end_busy <= 1
    report['blocks'].append(dict(block=block, start=start, end=end,
                                 busy_start=busy, busy_end=end_busy, valid=valid))
    if not valid:
        report['status'] = 'invalid-interference'
        save()
        raise RuntimeError('Interference detected; retained all observations, no retry')

c.bench_host.assert_output_space(c.OUT)
tasks = [] if '--resume-full-links' in sys.argv else [(case, mode) for case in cases for mode in ('direct', 'response')]
for case, mode in tasks:
    args = c.command(case, 'bald', 1, ROOT/'unused-output')[1:]
    rsp = ROOT/(case['name']+'.rsp')
    # GNU response quoting preserves every token, including backslashes and quotes.
    rsp.write_text('\n'.join('"'+x.replace('\\', '\\\\').replace('"', '\\"')+'"' for x in args)+'\n')
    actual = args if mode == 'direct' else ['@'+str(rsp)]
    busy = quiet()
    start = stat()
    for round_ in range(32):
        p = subprocess.run([str(ROOT/'probe'), *actual], cwd=case['cwd'], env=env,
                           text=True, capture_output=True, check=True)
        value = json.loads(p.stdout)
        assert value['expanded_argc'] == len(args), value
        report['samples'].append(dict(case=case['name'], mode=mode, round=round_,
                                       process_argc=len(actual), **value))
    finish(case['name']+'-'+mode, start, busy)
    samples = [x for x in report['samples'] if x['case'] == case['name'] and x['mode'] == mode]
    row = dict(case=case['name'], mode=mode, process_argc=len(actual),
               expanded_argc=len(args), samples=len(samples),
               median_us={key: statistics.median(x[key] for x in samples)/1000
                          for key in samples[0] if key.endswith('_ns')})
    report['rows'].append(row)
    save()
    print(json.dumps(row), flush=True)

# Full links run afterward, with their existing ready/go boundary and functional checks.
for case in cases:
    if any(x['case'] == case['name'] for x in report['full_links']):
        assert len([x for x in report['full_links'] if x['case'] == case['name']]) == 16
        continue
    busy = quiet()
    start = stat()
    for round_ in range(16):
        output = ROOT/(case['name']+f'-{round_}.out')
        try:
            elapsed = c.measured(case, 'bald', 1, output, env)
            report['full_links'].append(dict(case=case['name'], round=round_, elapsed=elapsed))
        finally:
            output.unlink(missing_ok=True)
    finish(case['name']+'-full-links', start, busy)
    save()
    print(json.dumps(dict(case=case['name'], full_link_median_ms=statistics.median([x['elapsed'] for x in report['full_links'] if x['case']==case['name']]))), flush=True)
report['status'] = 'completed'
save()
