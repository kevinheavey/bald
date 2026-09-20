"""Phase diagnostics from an existing bounded benchmark report."""
import argparse
import json
import re
import struct
import sys
from pathlib import Path

root = Path(__file__).resolve().parent
sys.path.insert(0, str(root.parents[2] / 'scripts'))
import bench_env
import bench_exec

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('report')
args = p.parse_args()
report = json.loads((root / (args.report + '.json')).read_text())
environment = bench_env.controlled_environment()
environment['BALD_CACHE'] = '0'
results = []
for name in ('xplr', 'generated-api-server-auto', 'scale-262144-auto'):
    row = next(r for r in report['results'] if r['name'] == name)
    for trial in range(5):
        for arm in ('AB' if trial % 2 == 0 else 'BA'):
            output = Path('/tmp/bald-symbol-ideas/profile.out')
            output.unlink(missing_ok=True)
            command = [report['arms'][arm]['path'], *row['argv'], '-o', str(output), '--stats']
            elapsed, rc, drained, diagnostic = bench_exec.run(command, cwd=row['cwd'], environment=environment)
            assert rc == 0 and drained, diagnostic
            phases = {key: float(value) for key, value in re.findall(r'bald:\s+([\w-]+):\s+([\d.]+) ms', diagnostic)}
            data = output.read_bytes()
            shoff = struct.unpack_from('<Q', data, 40)[0]
            stride, count = struct.unpack_from('<HH', data, 58)
            dynsyms = []
            for i in range(count):
                at = shoff + stride * i
                if struct.unpack_from('<I', data, at + 4)[0] == 11:
                    size = struct.unpack_from('<Q', data, at + 32)[0]
                    entsize = struct.unpack_from('<Q', data, at + 56)[0]
                    dynsyms.append(size // entsize)
            results.append(dict(name=name, arm=arm, trial=trial, wall_ms=elapsed, phases=phases, dynsyms=dynsyms, diagnostic=diagnostic))
            output.unlink()
    print(name, 'profiled', flush=True)
(root / (args.report + '-profiles.json')).write_text(json.dumps(results, indent=2) + '\n')
