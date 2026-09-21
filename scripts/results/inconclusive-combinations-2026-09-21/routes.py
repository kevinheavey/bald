import json, subprocess, sys, tempfile, hashlib
from pathlib import Path
sys.path.insert(0, '/root/projects/bald-large-cpp/scripts')
from bench_env import controlled_environment
root = Path(__file__).resolve().parent
binary = Path(sys.argv[1]).resolve()
cases = [('clang-release', 'auto', {}, [], 16), ('blender-release', 'auto', {}, [], 16), ('godot-debug', 'auto', {}, [], 48), ('blender-debug', 'auto', {}, [], 48), ('blender-debug', 'gc', {}, ['--gc-sections'], 16), ('blender-debug', 'environment', {'RAYON_NUM_THREADS': '8'}, [], 8), ('blender-debug', 'explicit', {'RAYON_NUM_THREADS': '8'}, ['--threads=4'], 4)]
report = {'binary': str(binary), 'sha256': hashlib.sha256(binary.read_bytes()).hexdigest(), 'cases': []}
with tempfile.TemporaryDirectory(prefix='bald-workers48-routes-', dir='/tmp') as tmp:
    tmp = Path(tmp)
    for work, label, overrides, args, expected in cases:
        route_dir = tmp / (work + '-' + label); route_dir.mkdir()
        env = controlled_environment(); env['BALD_CACHE'] = 'off'; env['BALD_ROUTE_DIR'] = str(route_dir); env.update(overrides)
        subprocess.run([str(binary), '@rsp', '--no-fork', *args, '-o', str(tmp / 'out')], cwd='/dev/shm/bald-article-inputs/bench/' + work, env=env, check=True, capture_output=True)
        records = list(route_dir.glob('*.json')); assert len(records) == 1
        record = json.loads(records[0].read_text())
        actual = record['route']['workers']
        assert expected is None or expected == actual, (work, label, actual, expected)
        report['cases'].append({'workload': work, 'label': label, 'overrides': overrides, 'arguments': args, 'expected': expected, 'record': record})
        print(work, label, record['route'], flush=True)
(root / 'routes.json').write_text(json.dumps(report, indent=2) + '\n')
