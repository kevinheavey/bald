#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Linux-native Mach-O/PE full-link benchmark: bald against the reference LLD.

    scripts/bench-linux-cross.py WORKLOAD... --result R.json [--bald PATH] [--runs 12]

Each WORKLOAD is a directory prepared by scripts/prepare-linux-cross.py; its
flavor picks the reference (ld64.lld, lld-link or ld.lld's MinGW driver, all
the pinned toolchain's: scripts/reference_lld.py), and bald gets the same
arguments. Uses warm filesystem pages, fresh outputs, BALD_CACHE=0 and
alternating arm order. bald's warm-up output must have the architecture and
export and import the symbol names the workload records; every timed output
of either linker must then be as large as its arm's warm-up output (not
byte-identical: lld-link stamps the time). Nothing
is executed: this measures cross-link throughput, not target runtime
correctness.
"""
import argparse
import json
import os
from pathlib import Path
import platform
import re
import statistics
import subprocess

import bench_env
import bench_exec
from reference_lld import reference_lld
from script_support import sha256_file as digest

ROOT = Path(__file__).resolve().parent.parent
REFERENCE = {'darwin': 'ld64.lld', 'link': 'lld-link', 'mingw': 'ld.lld'}


def run(argv):
    return subprocess.run(list(map(str, argv)), check=True, capture_output=True, text=True).stdout


def llvm_tool(name):
    """The pinned toolchain's llvm-tools copy, as reference_lld finds LLD."""
    sysroot = Path(run(['rustc', '--print', 'sysroot']).strip())
    found = sorted(sysroot.glob(f'lib/rustlib/*/bin/{name}'))
    if not found:
        raise SystemExit(f'Missing {name}: rustup component add llvm-tools')
    return str(found[0])


def interface(readobj, nm, flavor, output):
    """The output's architecture and the symbol names it exports and imports."""
    arch = re.search(r'^Arch: (\S+)', run([readobj, '--file-headers', output]), re.M).group(1)
    if flavor == 'darwin':
        lines = run([nm, '--extern-only', '--just-symbol-name', output]).split()
        undefined = set(run([nm, '--undefined-only', '--just-symbol-name', output]).split())
        # Only lazy binding imports it, and bald binds every import up front.
        undefined.discard('dyld_stub_binder')
        return arch, sorted(set(lines) - undefined - {'dyld_stub_binder'}), sorted(undefined)
    text = run([readobj, '--coff-exports', '--coff-imports', output])
    exports = re.findall(r'Export \{\n\s+Ordinal: \d+\n\s+Name: (\S*)', text)
    imports = re.findall(r'^\s+Symbol: (\S+)', text, re.M)
    return arch, sorted(exports), sorted(set(imports))


def parser():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('workloads', type=Path, nargs='+')
    p.add_argument('--bald', type=Path, default=ROOT / 'target/release/bald')
    p.add_argument('--runs', type=int, default=12)
    p.add_argument('--result', type=Path, required=True)
    return p


def bench(workload: Path, linkers: dict, environment: dict, runs: int, tools) -> dict:
    record = json.loads((workload / 'workload.json').read_text())
    flavor = record['flavor']
    case = {'workload': workload.name, 'flavor': flavor,
            'input_bytes': sum(p.stat().st_size for p in (workload / 'inputs').rglob('*') if p.is_file()),
            'arms': {}, 'schedule': []}
    for name, linker in (('bald', linkers['bald']), ('lld', linkers[REFERENCE[flavor]])):
        output = f'{name}.{record["output"]}'
        command = [linker, *(a.replace('{output}', output) for a in record['arguments'])]
        case['arms'][name] = {'command': command, 'output': output, 'samples_ms': []}

    def sample(name):
        arm = case['arms'][name]
        out = workload / arm['output']
        out.unlink(missing_ok=True)
        # A /debug link's PDB too: each sample writes a fresh one.
        out.with_suffix('.pdb').unlink(missing_ok=True)
        elapsed, code, drained, diagnostic = bench_exec.run(arm['command'], cwd=workload, environment=environment)
        if code or not drained:
            raise RuntimeError(f'{workload.name}/{name}: {diagnostic}')
        if 'output_bytes' in arm and out.stat().st_size != arm['output_bytes']:
            raise RuntimeError(f'{workload.name}/{name}: output size differs from the warm-up link')
        return elapsed

    for name, arm in case['arms'].items():
        sample(name)
        arm['output_bytes'] = (workload / arm['output']).stat().st_size
    arch, exports, imports = interface(*tools, flavor, workload / case['arms']['bald']['output'])
    if {'arch': arch, 'exports': exports, 'imports': imports} != record['interface']:
        raise RuntimeError(f'{workload.name}: bald output differs from the workload in architecture, '
                           'exports or imports')
    case['interface'] = {'arch': arch, 'exports': len(exports), 'imports': len(imports)}
    for round_index in range(runs):
        order = ['bald', 'lld'] if round_index % 2 == 0 else ['lld', 'bald']
        case['schedule'].append(order)
        for name in order:
            case['arms'][name]['samples_ms'].append(sample(name))
    for arm in case['arms'].values():
        arm['median_ms'] = statistics.median(arm['samples_ms'])
        arm['best_ms'] = min(arm['samples_ms'])
        (workload / arm['output']).unlink()
        (workload / arm['output']).with_suffix('.pdb').unlink(missing_ok=True)
    case['lld_over_bald_median'] = case['arms']['lld']['median_ms'] / case['arms']['bald']['median_ms']
    return case


def main():
    p = parser()
    args = p.parse_args()
    if platform.system() != 'Linux' or args.runs < 2:
        p.error('requires Linux and at least two runs')
    linkers = {'bald': str(args.bald.resolve()), **{f: str(reference_lld(f)) for f in REFERENCE.values()}}
    tools = (llvm_tool('llvm-readobj'), llvm_tool('llvm-nm'))
    environment = bench_env.cold_link_environment()
    report = {
        'commit': run(['git', '-C', ROOT, 'rev-parse', 'HEAD']).strip(),
        'host': platform.platform(), 'cpu': next(line.split(':', 1)[1].strip()
            for line in Path('/proc/cpuinfo').read_text().splitlines()
            if line.startswith('model name')),
        'affinity': sorted(os.sched_getaffinity(0)),
        'load_start': os.getloadavg(), 'runs': args.runs,
        # Store only controlled policy, not unrelated host environment/secrets.
        'environment': {k: environment[k] for k in ('BALD_CACHE', 'LANG', 'LC_ALL', 'TZ')},
        'regime': 'warm pages; fresh full links; BALD_CACHE=0; default thread policies',
        'validation': "bald: the workload's architecture, exports and imports; stable output sizes; no execution",
        'tools': {name: {'path': path, 'sha256': digest(path), 'version': run([path, '--version']).strip()}
                  for name, path in linkers.items()},
        'cases': [],
    }
    for workload in args.workloads:
        case = bench(workload.resolve(), linkers, environment, args.runs, tools)
        report['cases'].append(case)
        print(f"{case['workload']}: bald {case['arms']['bald']['median_ms']:.3f} ms, "
              f"lld {case['arms']['lld']['median_ms']:.3f} ms, "
              f"ratio {case['lld_over_bald_median']:.2f}x", flush=True)
    report['load_end'] = os.getloadavg()
    args.result.parent.mkdir(parents=True, exist_ok=True)
    args.result.write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()
