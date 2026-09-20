"""Bounded Mold source/build attribution; fresh ext4 and tmpfs outputs."""
import gzip
import hashlib
import importlib.util
import json
import random
import statistics
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[2]
sys.path.insert(0, str(REPO / 'scripts'))
spec = importlib.util.spec_from_file_location('captured', REPO / 'scripts/bench-captured-apps.py')
bench = importlib.util.module_from_spec(spec)
sys.modules['captured'] = bench
spec.loader.exec_module(bench)
LINKERS = Path('/home/user/reference/bald-captured-apps/linkers')
CONTROLS = LINKERS / 'mold-attribution-20260919'
ARMS = {
    'cpp-aug-system': Path('/home/user/reference/mold/build/mold'),
    'cpp-sep-system': CONTROLS / 'mold-cpp-sep-system',
    'rust-no-pgo-system': CONTROLS / 'mold-no-pgo-system',
    'rust-no-pgo-mimalloc': CONTROLS / 'mold-no-pgo-mimalloc',
    'rust-pgo-system': CONTROLS / 'mold-pgo-system',
    'rust-pgo-mimalloc': LINKERS / 'latest-20260919-captured/mold/ld',
    'bald': LINKERS / 'optimization-20260919-v2/bald/ld',
}
LOCATIONS = {
    'ext4': Path('/tmp/bald-mold-attribution-output'),
    'tmpfs': Path('/dev/shm/bald-mold-attribution-output'),
}
RUNS = 8
SEED = 924831
report = {'runs': RUNS, 'seed': SEED, 'arms': {}, 'filesystems': {}, 'results': []}
drivers = Path('/dev/shm/bald-mold-attribution-drivers')
for name, binary in ARMS.items():
    report['arms'][name] = {
        'path': str(binary),
        'sha256': hashlib.sha256(binary.read_bytes()).hexdigest(),
        'version': subprocess.check_output([str(binary), '--version'], text=True).strip(),
    }
    driver = drivers / name
    driver.mkdir(parents=True, exist_ok=True)
    link = driver / 'ld'
    if not link.exists():
        link.symlink_to(binary)
    assert link.resolve() == binary.resolve()
for fs, directory in LOCATIONS.items():
    directory.mkdir(exist_ok=True)
    actual = subprocess.check_output(['findmnt', '-n', '-o', 'FSTYPE', '-T', str(directory)], text=True).strip()
    assert actual == fs, (fs, actual)
    report['filesystems'][fs] = {'path': str(directory), 'type': actual}
with gzip.open(ROOT.parent / 'captured-optimization-2026-09-19/mold.json.gz', 'rt') as source:
    rows = json.load(source)['results']
for project_index, project in enumerate(['onefetch', 'cargo-audit', 'rainfrog', 'ruff']):
    row = next(r for r in rows if r['project_id'] == project and r['lto_stratum'] == 'non-lto')
    samples = {f'{fs}:{name}': [] for fs in LOCATIONS for name in ARMS}
    sizes = {}
    invocations = {}
    orders = []
    for trial in range(-1, RUNS):
        order = list(samples)
        random.Random(SEED + 100 * project_index + trial // 2).shuffle(order)
        if trial >= 0 and trial % 2:
            order.reverse()
        orders.append(order)
        for key in order:
            fs, name = key.split(':')
            output = LOCATIONS[fs] / 'out'
            bench.clean_output(output)
            inv = bench.cached_invocation(row['a_invocation'], driver=drivers / name, output=output)
            invocations[key] = {
                'argv': inv['command'], 'cwd': str(inv['cwd']),
                'protocol_environment': inv['protocol_environment'],
                'input_manifest_sha256': inv['input_manifest_sha256'],
            }
            elapsed, rc, drained, diagnostic = bench.bench_exec.run(
                inv['command'], cwd=inv['cwd'], environment=inv['environment'], timeout=300)
            valid, size = bench.validate_elf(output, rc)
            if not valid or not drained:
                raise RuntimeError((project, key, rc, diagnostic))
            sizes[key] = size
            if trial >= 0:
                samples[key].append(elapsed)
            bench.clean_output(output)
    result = {
        'project': project, 'samples_ms': samples, 'sizes_bytes': sizes,
        'median_ms': {key: statistics.median(values) for key, values in samples.items()},
        'orders': orders, 'invocations': invocations,
    }
    report['results'].append(result)
    (ROOT / 'replay.json').write_text(json.dumps(report, indent=2) + '\n')
    print(project, result['median_ms'], flush=True)
