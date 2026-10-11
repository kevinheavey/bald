#!/usr/bin/env python3
"""Replay recorded checks after an unrelated merge; timing is not repeated."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'scripts'))
import bench_env

parser = argparse.ArgumentParser()
parser.add_argument('measurements', type=Path)
parser.add_argument('merged', type=Path)
parser.add_argument('--output', type=Path, required=True)
args = parser.parse_args()
recorded = json.loads(args.measurements.read_text())
work = Path(next(iter(recorded['cases'].values()))['argv']['cand'][-1]).parents[1]
env = bench_env.controlled_environment()
env.update(RAYON_NUM_THREADS='1', BALD_CACHE='0')
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
checks = []
for row in recorded['validation']:
    if row['arm'] != 'cand':
        continue
    directory = work / row['arch']
    a, b = [(1, 3), (1, 2), (0, 3)][row['case']]
    definitions = [directory/f'common-{count}-{private}.o' for count in (4, 8) for private in (False, True)]
    prefix = directory / f'cand-{row["case"]}-{row["reverse"]}'
    if row['stage'] == 1:
        inputs = [directory/'caller.o', *([definitions[b], definitions[a]] if row['reverse'] else [definitions[a], definitions[b]])]
    else:
        inputs = [prefix.with_suffix('.stage1.o')]
    partial = prefix.with_suffix(f'.stage{row["stage"]}.o')
    final = prefix.with_suffix(f'.stage{row["stage"]}.dylib')
    subprocess.run([str(args.merged), '-arch', row['arch'], '-r', *map(str, inputs), '-o', str(partial)], env=env, check=True, capture_output=True)
    assert sha(partial) == row['partial_sha256']
    subprocess.run([str(args.merged), '-arch', row['arch'], '-platform_version', 'macos', '11', '11', '-dylib', '-install_name', '/x/output.dylib', str(partial), '-o', str(final)], env=env, check=True, capture_output=True)
    assert sha(final) == row['final_sha256']
    checks.append({'arch':row['arch'],'case':row['case'],'reverse':row['reverse'],'stage':row['stage'],'partial_identical':True,'final_identical':True})
for name, row in recorded['cases'].items():
    argv = row['argv']['cand'].copy()
    argv[0] = str(args.merged)
    subprocess.run(argv, env=env, check=True, capture_output=True)
    assert sha(argv[-1]) == row['output_sha256']
    checks.append({'benchmark':name,'output_identical':True})
report = {'merged_revision':subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(), 'merged_binary_sha256':sha(args.merged), 'measured_fix_revision':recorded['candidate_revision'], 'scope':'Correctness and exact byte equality after the ELF-only main merge. Native timings remain attributed to the original measured fix.', 'checks':checks}
args.output.write_text(json.dumps(report,indent=2)+'\n')
print('24 partial/final pairs and six benchmark outputs byte-identical after merge')
