"""Final one-pass full-corpus correctness check, not a timing qualification."""
import argparse
import gzip
import hashlib
import importlib.util
import json
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parent
repo = root.parents[2]
sys.path.insert(0, str(repo / 'scripts'))
spec = importlib.util.spec_from_file_location('captured', repo / 'scripts/bench-captured-apps.py')
bench = importlib.util.module_from_spec(spec)
sys.modules['captured'] = bench
spec.loader.exec_module(bench)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('candidate', type=Path)
args = parser.parse_args()
baseline = Path('/home/user/reference/bald-captured-apps/linkers/optimization-20260919-v2/bald/ld')
with gzip.open(root.parent / 'captured-optimization-2026-09-19/mold.json.gz', 'rt') as source:
    rows = json.load(source)['results']
output = Path('/tmp/bald-symbol-ideas/verify.out')
report = {'note': 'One correctness pass. Non-LTO outputs must match the previously qualified Bald binary byte for byte. Full-LTO compiler temporary names are nondeterministic and are not byte-compared.', 'results': []}
for row in rows:
    non_lto = row['lto_stratum'] == 'non-lto'
    hashes = {}
    arms = {'candidate': args.candidate.resolve()}
    if non_lto:
        arms['baseline'] = baseline
    record = {'project': row['project_id'], 'lto_stratum': row['lto_stratum'], 'arms': {}}
    for name, binary in arms.items():
        bench.clean_output(output)
        inv = bench.cached_invocation(row['a_invocation'], driver=binary.parent, output=output)
        assert Path(inv['command'][0]).resolve() == binary.resolve()
        elapsed, rc, drained, diagnostic = bench.bench_exec.run(inv['command'], cwd=inv['cwd'], environment=inv['environment'], timeout=300)
        valid, size = bench.validate_elf(output, rc)
        assert valid and drained, (row['project_id'], name, diagnostic)
        with output.open('rb') as file:
            hashes[name] = hashlib.file_digest(file, 'sha256').hexdigest()
        record['arms'][name] = {'sha256': hashes[name], 'size_bytes': size}
        if name == 'candidate' and row['project_id'] in ('xplr', 'sysbench', 'valkey'):
            proc = subprocess.run([str(output), '--version'], capture_output=True, env=inv['environment'], timeout=30)
            assert proc.returncode == 0, (row['project_id'], proc.stderr)
            record['startup'] = proc.stdout.decode(errors='replace')
        bench.clean_output(output)
    if non_lto:
        assert hashes['candidate'] == hashes['baseline'], row['project_id']
    report['results'].append(record)
    (root / 'corpus-verification.json').write_text(json.dumps(report, indent=2) + '\n')
    print(len(report['results']), row['project_id'], row['lto_stratum'], 'OK', flush=True)
