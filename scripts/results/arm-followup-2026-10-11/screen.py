import argparse, hashlib, json, os, statistics, sys, time
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument('source', type=Path)
parser.add_argument('base', type=Path)
parser.add_argument('candidate', type=Path)
parser.add_argument('inputs', type=Path)
parser.add_argument('result', type=Path)
parser.add_argument('--workload', action='append', required=True)
parser.add_argument('--rounds', type=int, default=12)
parser.add_argument('--case', choices=['fresh.no-fork', 'fresh.fork', 'reuse.no-fork', 'reuse.fork'])
args = parser.parse_args()
sys.path.insert(0, str(args.source / 'scripts'))
from bench_env import cold_link_environment
from bench_exec import run, remove_output
from bench_host import assert_no_compilers, wait_for_quiet_host
from bench_stats import balanced_pair_orders, paired_ratio

env = cold_link_environment()
args.result.parent.mkdir(parents=True, exist_ok=True)
report = {'binaries': {name: {'path': str(path), 'sha256': hashlib.file_digest(path.open('rb'), 'sha256').hexdigest()}
                      for name, path in [('base', args.base), ('candidate', args.candidate)]},
          'host': os.uname().nodename, 'settling_timeout_seconds': 1.5, 'rounds': args.rounds, 'case_filter': args.case, 'cells': [], 'complete': False}
for workload in args.workload:
    for reuse in [False, True]:
        for fork in [False, True]:
            case = f'{"reuse" if reuse else "fresh"}.{"fork" if fork else "no-fork"}'
            if args.case and args.case != case:
                continue
            key = f'{workload}.{"reuse" if reuse else "fresh"}.{"fork" if fork else "no-fork"}'
            outputs = {arm: args.result.parent / f'{workload}-{arm}.out' for arm in report['binaries']}
            commands = {arm: [value['path'], '@rsp', '-o', str(outputs[arm]), *([] if fork else ['--no-fork'])]
                        for arm, value in report['binaries'].items()}
            digests = {}
            for arm in commands:
                remove_output(str(outputs[arm]))
                ms, code, drained, _ = run(commands[arm], cwd=str(args.inputs / workload), environment=env)
                assert code == 0 and drained, (key, arm, code, drained)
                with outputs[arm].open('rb') as image:
                    digests[arm] = hashlib.file_digest(image, 'sha256').hexdigest()
            assert len(set(digests.values())) == 1, (key, digests)
            times = {arm: [] for arm in commands}
            orders = balanced_pair_orders(args.rounds, key)
            samples = []
            for i, order in enumerate(orders):
                for arm in (['base', 'candidate'] if order == 'AB' else ['candidate', 'base']):
                    if not reuse:
                        remove_output(str(outputs[arm]))
                    time.sleep(1.0)
                    busy = wait_for_quiet_host(timeout=1.5)
                    assert_no_compilers()
                    ms, code, drained, diagnostic = run(commands[arm], cwd=str(args.inputs / workload), environment=env)
                    assert code == 0 and drained, (key, arm, code, drained)
                    assert_no_compilers()
                    times[arm].append(ms)
                    samples.append({'arm': arm, 'round': i, 'ms': ms, 'busy_cores': busy, 'diagnostic': diagnostic})
                    print(key, i, arm, round(ms, 3), 'busy', round(busy, 2), flush=True)
            cell = {'key': key, 'samples': samples, 'orders': orders, 'output_sha256': digests,
                    'median_ms': {arm: statistics.median(values) for arm, values in times.items()},
                    'candidate_over_base': paired_ratio(times['base'], times['candidate'], key)}
            report['cells'].append(cell)
            args.result.write_text(json.dumps(report, indent=1) + '\n')
            print(key, cell['median_ms'], cell['candidate_over_base'], flush=True)
            for output in outputs.values():
                remove_output(str(output))
report['complete'] = True
args.result.write_text(json.dumps(report, indent=1) + '\n')
