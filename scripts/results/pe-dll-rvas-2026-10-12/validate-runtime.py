#!/usr/bin/env python3
"""Execute every benchmark arm and explicit-import-library control under Wine."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('measurements', type=Path)
p.add_argument('--wine-prefix', type=Path, required=True)
p.add_argument('--output', type=Path, required=True)
a = p.parse_args()
r = json.loads(a.measurements.read_text())
env = dict(os.environ, WINEPREFIX=str(a.wine_prefix.resolve()), WINEDEBUG='-all')
report = {'wine_version': subprocess.check_output(['wine', '--version'], text=True).strip(), 'cases': {}}
for name, row in r['cases'].items():
    results = []
    for arm, argv in row['argv'].items():
        image = Path(argv[-1])
        for arg in argv:
            dll = Path(arg)
            if dll.suffix == '.dll' and dll.is_file():
                shutil.copyfile(dll, image.parent/dll.name)
        assert hashlib.sha256(image.read_bytes()).hexdigest() == row['output_sha256']
        proc = subprocess.run(['wine', str(image)], env=env, cwd=image.parent, capture_output=True, timeout=60)
        assert proc.returncode == 42, (name, arm, proc.returncode, proc.stderr)
        results.append({'arm': arm, 'exit': proc.returncode})
    if row['reference']:
        image = Path(row['reference'])
        proc = subprocess.run(['wine', str(image)], env=env, cwd=image.parent, capture_output=True, timeout=60)
        assert proc.returncode == 42, (name, 'LLVM control', proc.returncode, proc.stderr)
        results.append({'arm': 'LLVM control', 'exit': proc.returncode})
    report['cases'][name] = {'output_sha256': row['output_sha256'], 'expected_exit': 42, 'all_passed': True, 'results': results}
    a.output.write_text(json.dumps(report, indent=2)+'\n')
    print(name, 'all arms returned 42', flush=True)
