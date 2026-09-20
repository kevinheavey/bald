"""Untimed phase diagnostics after replay.py; never run beside benchmarks."""
import hashlib
import importlib.util
import json
import random
import subprocess
import sys
import time
from pathlib import Path

root = Path(__file__).resolve().parent
repo = root.parents[2]
sys.path.insert(0, str(repo / 'scripts'))
spec = importlib.util.spec_from_file_location('captured', repo / 'scripts/bench-captured-apps.py')
bench = importlib.util.module_from_spec(spec)
sys.modules['captured'] = bench
spec.loader.exec_module(bench)
report = json.loads((root / 'replay.json').read_text())
results = []
for project in ('onefetch', 'rainfrog'):
    row = next(row for row in report['results'] if row['project'] == project)
    for trial in range(3):
        arms = ['cpp-aug-system', 'cpp-sep-system', 'rust-pgo-mimalloc', 'bald']
        random.Random(735 + trial).shuffle(arms)
        for arm in arms:
            record = row['invocations']['ext4:' + arm]
            command = list(record['argv']) + (['--stats'] if arm == 'bald' else ['--perf', '--no-fork'])
            binary = Path(command[0])
            assert hashlib.sha256(binary.read_bytes()).hexdigest() == report['arms'][arm]['sha256']
            output = Path(report['filesystems']['ext4']['path']) / 'out'
            bench.clean_output(output)
            environment = bench.controlled_environment()
            environment.update(record['protocol_environment'])
            start = time.perf_counter()
            proc = subprocess.run(command, cwd=record['cwd'], env=environment,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
            elapsed = (time.perf_counter() - start) * 1000
            diagnostic = proc.stdout.decode(errors='replace')
            assert diagnostic and bench.validate_elf(output, proc.returncode)[0], diagnostic
            results.append(dict(project=project, arm=arm, trial=trial, wall_ms=elapsed, diagnostic=diagnostic))
            bench.clean_output(output)
    print(project, 'profiled', flush=True)
(root / 'profiles.json').write_text(json.dumps(results, indent=2) + '\n')
