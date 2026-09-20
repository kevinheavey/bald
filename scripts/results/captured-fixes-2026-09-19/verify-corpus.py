"""Replay the frozen corpus, audit exports, and compare non-LTO output bytes."""
import argparse
import gzip
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import sys

REPO = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(REPO / 'scripts'))
spec = importlib.util.spec_from_file_location('captured', REPO / 'scripts/bench-captured-apps.py')
bench = importlib.util.module_from_spec(spec)
sys.modules['captured'] = bench
spec.loader.exec_module(bench)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--candidate', type=Path, required=True, help='directory containing ld')
parser.add_argument('--baseline', type=Path, required=True)
parser.add_argument('--output-dir', type=Path, required=True)
parser.add_argument('--json', type=Path, required=True)
parser.add_argument('--non-lto', action='store_true')
args = parser.parse_args()
args.output_dir.mkdir(parents=True, exist_ok=True)
prior = REPO / 'scripts/results/latest-linkers-captured-2026-09-19'
def read(name):
    with gzip.open(prior / name, 'rt') as source:
        return json.load(source)
rows = read('mold-primary.json.gz')['results']
audits = {(r['project_id'], r['lto_stratum']): r for r in read('export-audit-with-mold.json.gz')}
def exports(path):
    result = subprocess.run(['readelf', '--dyn-syms', '--wide', str(path)], check=True, capture_output=True, text=True)
    return sorted({p[7] for line in result.stdout.splitlines()
                   if len(p := line.split()) >= 8 and p[0].rstrip(':').isdigit()
                   and p[4] in ('GLOBAL', 'WEAK', 'UNIQUE')
                   and p[5] in ('DEFAULT', 'PROTECTED') and p[6] != 'UND'})
def digest(path):
    with path.open('rb') as source:
        return hashlib.file_digest(source, 'sha256').hexdigest()
report = {'candidate_sha256': digest(args.candidate / 'ld'),
          'baseline_sha256': digest(args.baseline / 'ld'), 'results': []}
for row in rows:
    if args.non_lto and row['lto_stratum'] != 'non-lto':
        continue
    key = row['project_id'], row['lto_stratum']
    audit = audits.get(key)
    public = row.get('a_invocation') or audit['arms']['gnu']['invocation']
    record = {k: row[k] for k in ('project_id', 'binary', 'lto_stratum')}
    for arm in ('baseline', 'candidate'):
        if arm == 'baseline' and row['lto_stratum'] == 'full-lto':
            continue  # Generated LTO temporary names are not deterministic.
        output = args.output_dir / (arm + '.out')
        inv = bench.cached_invocation(public, driver=getattr(args, arm), output=output)
        _, rc, drained, diagnostic = bench.bench_exec.run(
            inv['command'], cwd=inv['cwd'], environment=inv['environment'], timeout=300)
        valid, size = bench.validate_elf(output, rc)
        result = {'valid': valid and drained, 'diagnostic': diagnostic, 'output_bytes': size}
        if result['valid']:
            result['sha256'] = digest(output)
            if arm == 'candidate' and audit:
                result['exports'] = exports(output)
                result['missing_application_exports'] = sorted(
                    set(audit['arms']['gnu']['defined_dynamic_exports']) - set(result['exports'])
                    - {'__bss_start', '_edata', '_end'})
            if arm == 'candidate' and key[0] in ('xplr', 'sysbench', 'valkey'):
                smoke = subprocess.run([str(output), '--version'], capture_output=True, text=True, timeout=30)
                result['version_smoke'] = {'returncode': smoke.returncode, 'stdout': smoke.stdout, 'stderr': smoke.stderr}
        record[arm] = result
        bench.clean_output(output)
    if record.get('baseline', {}).get('valid') and record['candidate']['valid']:
        record['identical_bytes'] = record['baseline']['sha256'] == record['candidate']['sha256']
    report['results'].append(record)
    args.json.write_text(json.dumps(report, indent=2) + '\n')
    print(key, 'valid', record['candidate']['valid'], 'identical', record.get('identical_bytes'),
          'missing', record['candidate'].get('missing_application_exports'), flush=True)
failed = [r for r in report['results'] if not r['candidate']['valid']
          or r['candidate'].get('missing_application_exports')
          or r['candidate'].get('version_smoke', {}).get('returncode', 0)]
raise SystemExit(bool(failed))
