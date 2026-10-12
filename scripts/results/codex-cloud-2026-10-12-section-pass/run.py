#!/usr/bin/env python3
"""Cloud diagnostic: selected Bald workloads, shared timing/statistics helpers."""
import csv
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import sys
from datetime import datetime, timezone

REPO = Path('/workspace/bald')
ROOT = Path('/workspace/bench-cloud')
BENCH = Path('/workspace/reference/bench')
sys.path.insert(0, str(REPO / 'scripts'))
import bench_env
import bench_exec
import bench_host
import bench_manifest
import bench_rwargs
import bench_stats

LINKERS = {
    'bald': REPO / 'target/release/bald',
    'wild': Path('/workspace/reference/wild/target/release/wild'),
    'mold': Path('/workspace/reference/mold/target/release/mold'),
}
ROUNDS = 18
THREADS = [1, 4]
LAST_BUSY = None
OUT = ROOT / 'outputs'
OUT.mkdir(exist_ok=True)
(ROOT / 'traces').mkdir(exist_ok=True)


def synthetic(name, directory, objects, expected, extra=()):
    return dict(name=name, cwd=str(directory), args=[str(p) for p in objects] + list(extra),
                expected=expected, kind='generated')


def workloads():
    cases = []
    for n, code in [(9, 29), (61, 43), (201, 61)]:
        d = BENCH / f'mid{n}'
        cases.append(synthetic(f'chain-{n}', d, [d / f's{i}.o' for i in range(n-1)] + [d/'main.o'], code))
    d = BENCH / 'w1'
    cases.append(synthetic('chain-2000', d, sorted(d.glob('s*.o')) + [d/'main.o'], 17))
    for name, dirname, extra in [('cpp-debug', 'cpp-dbg', []),
                                 ('cpp-debug-gc', 'fs', ['--gc-sections']),
                                 ('cpp-release', 'cpp-rel', [])]:
        d = BENCH / dirname
        cases.append(synthetic(name, d, [d/'start.cpp.o'] + sorted(d.glob('tu*.cpp.o')), 26, extra))
    d = BENCH / 'archive-density'
    for label in ['01', '25', '100']:
        code = int((d / f'main{label}.expected').read_text())
        cases.append(synthetic(f'archive-{label}-percent', d, [d/f'main{label}.o', d/'libmembers.a'], code))
    d = BENCH / 'custom-sections'
    cases.append(synthetic('custom-sections-12288', d, [d/'custom-sections.o'], 23))
    d = BENCH / 'dso-rel'
    cases.append(synthetic('shared-library-400', d, sorted(d.glob('*.o')),
                           int((d/'score.expected').read_text()), ['-shared']))
    cases[-1]['kind'] = 'shared-library'
    for mode in ['debug', 'release']:
        capture = ROOT / f'ripgrep-{mode}-capture.txt'
        rw = capture.read_text().strip()
        args = bench_rwargs.argv(rw, [], '__OUTPUT__')[:-2]
        cases.append(dict(name=f'ripgrep-{mode}', cwd=str(ROOT), args=args,
                          expected='version', kind='real-application', capture=rw))
    return cases


def command(case, arm, threads, output):
    entry = [] if case['kind'] in ['real-application', 'shared-library'] else ['-e', '_start']
    return [str(LINKERS[arm]), '--no-fork', f'--threads={threads}', *entry,
            *case['args'], '-o', str(output)]


def verify(case, path, environment):
    if case['kind'] == 'shared-library':
        code = ('import ctypes,sys; lib=ctypes.CDLL(sys.argv[1]); '
                'lib.score.restype=ctypes.c_uint; '
                'sys.exit(0 if lib.score()==int(sys.argv[2]) else 1)')
        return subprocess.run([sys.executable, '-c', code, str(path), str(case['expected'])],
                              env=environment, capture_output=True).returncode == 0
    if case['kind'] == 'real-application':
        version = subprocess.run([str(path), '--version'], env=environment, capture_output=True)
        search = subprocess.run([str(path), '-n', 'marker', str(ROOT/'search-fixture.txt')],
                                env=environment, capture_output=True)
        return version.returncode == 0 and b'ripgrep 15.1.0' in version.stdout and (
            search.returncode == 0 and search.stdout == b'2:cloud marker\n')
    return bench_exec.verify_output(str(path), case['expected'], environment)


def measured(case, arm, threads, output, environment):
    global LAST_BUSY
    bench_host.assert_no_compilers()
    LAST_BUSY = bench_host.wait_for_quiet_host(timeout=10)
    if LAST_BUSY > 1.0:
        raise RuntimeError(f'Cloud host stayed busy: {LAST_BUSY:.2f} other CPUs')
    wall, rc, drained, error = bench_exec.run(command(case, arm, threads, output),
                                           cwd=case['cwd'], environment=environment)
    if rc or not drained or not verify(case, output, environment):
        raise RuntimeError(f"{case['name']}/{arm}/t{threads}: rc={rc}, drained={drained}: {error}")
    bench_exec.remove_output(str(output))
    bench_host.assert_no_compilers()
    return wall


def main():
    cpus = sorted(os.sched_getaffinity(0))[:4]
    if len(cpus) < 4:
        raise RuntimeError('four allowed CPUs are required')
    os.sched_setaffinity(0, cpus)
    environment = bench_env.cold_link_environment()
    free = bench_host.assert_output_space(OUT)
    cases = workloads()
    (ROOT/'search-fixture.txt').write_text('plain\ncloud marker\nlast\n')
    report = dict(status='running', started=datetime.now(timezone.utc).isoformat(),
                  scope='Selected cloud diagnostics; not the canonical scorecard or full corpus',
                  rounds=ROUNDS, thread_widths=THREADS, fork_mode='no-fork',
                  input_page_cache='warm', output_policy='fresh path; BALD_CACHE=0',
                  filesystem=subprocess.check_output(['stat', '-f', '-c', '%T', str(OUT)], text=True).strip(),
                  disk=free, uname=list(os.uname()), host=bench_manifest.linux_host_controls(),
                  measurement='caller wall via bench_exec ready/go boundary; descendants drained; every output executed',
                  limits=['overlayfs output', 'no delegated measurement cgroups',
                          'CPU/memory usage not measured', 'one cloud session',
                          'selected corpus; no full large-C++ or full captured-application corpus'],
                  linkers={}, cases=cases, measurements=[], comparisons=[], aa_controls=[])
    for arm, binary in LINKERS.items():
        source = REPO if arm == 'bald' else Path('/workspace/reference')/arm
        report['linkers'][arm] = dict(path=str(binary), sha256=bench_manifest.sha256(binary),
            revision=subprocess.check_output(['git', '-C', str(source), 'rev-parse', 'HEAD'], text=True).strip(),
            version=subprocess.check_output([str(binary), '--version'], text=True, env=environment).strip())
    inputs = set()
    for case in cases:
        for arm in LINKERS:
            output = OUT / f"provenance-{case['name']}-{arm}"
            trace = ROOT / 'traces' / f"{case['name']}-{arm}.strace"
            rc, error, opened = bench_manifest.trace_command_inputs(command(case, arm, 4, output),
                cwd=Path(case['cwd']), environment=environment, trace=trace,
                excluded=[output, trace])
            if rc or not verify(case, output, environment):
                raise RuntimeError(f"provenance {case['name']}/{arm}: {error}")
            inputs.update(opened)
            bench_exec.remove_output(str(output))
        print('provenance verified:', case['name'], flush=True)
    report['inputs'] = bench_manifest.file_identities(inputs)
    result = ROOT/'results.json'
    def save():
        result.write_text(json.dumps(report, indent=2))
    save()
    for threads in THREADS:
        for case in cases:
            for arm in LINKERS:
                measured(case, arm, threads, OUT/f"warm-{case['name']}-{arm}", environment)
            values = {arm: [] for arm in LINKERS}
            orders = bench_stats.balanced_arm_orders(list(LINKERS), ROUNDS, f"cloud:{case['name']}:t{threads}")
            for round_id, order in enumerate(orders):
                for arm in order:
                    output = OUT / f"{case['name']}-t{threads}-r{round_id}-{arm}"
                    wall = measured(case, arm, threads, output, environment)
                    values[arm].append(wall)
                    report['measurements'].append(dict(case=case['name'], threads=threads,
                        round=round_id, order=list(order), arm=arm, wall_ms=wall,
                        load_average=list(os.getloadavg()), verified=True))
                    report['measurements'][-1]['busy_other_cpus'] = LAST_BUSY
            for rival in ['wild', 'mold']:
                ratio = bench_stats.paired_ratio(values['bald'], values[rival])
                row = dict(case=case['name'], threads=threads, rival=rival,
                    bald_median_ms=statistics.median(values['bald']), rival_median_ms=statistics.median(values[rival]),
                    rival_over_bald=ratio[0], ci_low=ratio[1], ci_high=ratio[2],
                    verdict=bench_stats.verdict(ratio))
                report['comparisons'].append(row)
                print(f"{case['name']} t{threads} {rival}/Bald {ratio[0]:.3f} [{ratio[1]:.3f},{ratio[2]:.3f}]", flush=True)
            save()
    copy = ROOT/'bald-identical-copy'
    shutil.copy2(LINKERS['bald'], copy)
    original = LINKERS['bald']
    for name in ['chain-2000', 'cpp-debug', 'ripgrep-debug']:
        case = next(case for case in cases if case['name'] == name)
        samples = {'A': [], 'B': []}
        for round_id, order in enumerate(bench_stats.balanced_pair_orders(18, 'cloud-AA:'+name)):
            for arm in order:
                LINKERS['bald'] = original if arm == 'A' else copy
                samples[arm].append(measured(case, 'bald', 4, OUT/f'aa-{name}-{round_id}-{arm}', environment))
        ratio = bench_stats.paired_ratio(samples['A'], samples['B'])
        report['aa_controls'].append(dict(case=name, samples=samples, ratio=list(ratio), verdict=bench_stats.verdict(ratio)))
        print(f"A/A {name}: {ratio[0]:.3f} [{ratio[1]:.3f},{ratio[2]:.3f}]", flush=True)
    LINKERS['bald'] = original
    changed = bench_manifest.changed_file_identities(report['inputs'])
    if changed:
        raise RuntimeError(f'Inputs changed: {changed}')
    report['input_integrity_after_run'] = 'unchanged'
    report['completed'] = datetime.now(timezone.utc).isoformat()
    report['status'] = 'completed'
    save()
    with (ROOT/'summary.csv').open('w', newline='') as target:
        writer = csv.DictWriter(target, fieldnames=list(report['comparisons'][0]))
        writer.writeheader()
        writer.writerows(report['comparisons'])
    print('Saved', result, flush=True)


if __name__ == '__main__':
    main()
