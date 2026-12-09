#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Time fresh ELF links of plain and Clang PGO-instrumented objects."""

import argparse
import json
from pathlib import Path
import shlex
import shutil
import statistics
import subprocess
import sys

from bench_env import cold_link_environment, controlled_environment
from bench_exec import remove_output, run
from bench_stats import balanced_arm_orders, paired_ratio
from script_support import sha256_file


INSTRUMENTATION = {
    'plain': [],
    'frontend': ['-fprofile-instr-generate'],
    'ir': ['-fprofile-generate'],
}


def checked(command, cwd, env):
    result = subprocess.run(command, cwd=cwd, env=env, capture_output=True, text=True, timeout=120)
    if result.returncode:
        raise RuntimeError(f'{shlex.join(map(str, command))}\n{result.stderr}')
    return result


def write_sources(work, units, functions):
    sources = []
    for unit in range(units):
        source = work / f'unit_{unit}.c'
        lines = []
        calls = []
        for index in range(functions):
            name = f'pgo_func_{unit}_{index}'
            offset = unit * functions + index
            lines.append(f'__attribute__((noinline)) unsigned {name}(unsigned x) {{'
                         f' if ((x + {offset}u) & 1u) __asm__ volatile("" ::: "memory");'
                         f' return x + {offset}u; }}')
            calls.append(f'    sum += {name}(x);')
            if index % 4 == 0:
                lines.append(f'unsigned dead_{unit}_{index}(unsigned x) {{ return x + {offset}u; }}')
        source.write_text('\n'.join([*lines, f'unsigned long long unit_{unit}(unsigned x) {{',
                                     '    unsigned long long sum = 0;', *calls, '    return sum;', '}\n']))
        sources.append(source)
    main = work / 'main.c'
    declarations = [f'unsigned long long unit_{unit}(unsigned);' for unit in range(units)]
    calls = [f'    sum += unit_{unit}(argc);' for unit in range(units)]
    main.write_text('\n'.join(['#include <stdio.h>', *declarations, 'int main(int argc, char **argv) {',
                               '    unsigned long long sum = 0;', *calls,
                               '    printf("%llu\\n", sum);', '    return 0;', '}\n']))
    return [main, *sources]


def prepare_objects(clang, sources, work, env):
    objects = {}
    for arm, flags in INSTRUMENTATION.items():
        folder = work / arm
        folder.mkdir()
        objects[arm] = []
        for source in sources:
            obj = folder / source.with_suffix('.o').name
            checked([clang, '-O2', '-ffunction-sections', '-fdata-sections', *flags,
                     '-c', source, '-o', obj], work, env)
            objects[arm].append(obj)
    return objects


def linker_command(clang, bald, flags, objects, output, gc, cwd, env):
    driver = [clang, '-###', f'--ld-path={bald}', *flags, *objects, '-o', output]
    driver += ['-Wl,--gc-sections' if gc else '-Wl,--no-gc-sections', '-Wl,-z,nostart-stop-gc']
    for line in checked(driver, cwd, env).stderr.splitlines():
        if not line.lstrip().startswith('"'):
            continue
        argv = shlex.split(line)
        if argv and argv[0] == str(bald):
            return argv
    raise RuntimeError(f'Clang did not emit a link command for {bald}')


def measure_links(args, objects, work, tool_env, case, expected):
    link_env = cold_link_environment()
    paths = {}
    commands = {}
    for mode, flags in INSTRUMENTATION.items():
        paths[mode] = work / f'{case}-{mode}'
        command = linker_command(args.clang, args.bald, flags, objects[mode], paths[mode],
                                 case == 'gc-sections', work, tool_env)
        command.append(f'--threads={args.threads}')
        commands[mode] = [*command, '--no-fork', '--no-incremental']
        if args.reference_lld:
            arm = f'lld/{mode}'
            paths[arm] = work / f'{case}-lld-{mode}'
            reference = [args.reference_lld, *command[1:]]
            reference[reference.index('-o') + 1] = str(paths[arm])
            commands[arm] = reference
    for command in commands.values():
        checked(command, work, link_env)

    schedule = balanced_arm_orders(list(commands), args.rounds, f'pgo-link:{case}')
    samples = {arm: [] for arm in commands}
    for order in schedule:
        for arm in order:
            remove_output(paths[arm])
            elapsed, code, drained, error = run(commands[arm], cwd=work, environment=link_env)
            if code or not drained:
                raise RuntimeError(f'{case}/{arm} link failed ({code}, drained={drained}): {error}')
            samples[arm].append(elapsed)

    profiles = {}
    for arm, path in paths.items():
        raw = path.with_suffix('.profraw')
        if checked([path], work, dict(link_env, LLVM_PROFILE_FILE=str(raw))).stdout != expected:
            raise RuntimeError(f'{case}/{arm} linked program produced the wrong result')
        if INSTRUMENTATION[arm.removeprefix('lld/')]:
            counts = checked([args.llvm_profdata, 'merge', '--text', raw, '-o', '-'], work, tool_env).stdout
            if 'pgo_func_0_0' not in counts.splitlines():
                raise RuntimeError(f'{case}/{arm} profile is missing pgo_func_0_0')
            profiles[arm] = counts

    medians = {arm: statistics.median(times) for arm, times in samples.items()}
    ratios = {arm: paired_ratio(samples['plain'], samples[arm]) for arm in INSTRUMENTATION if arm != 'plain'}
    relative_overheads = {}
    if args.reference_lld:
        for mode in ('frontend', 'ir'):
            arm = f'lld/{mode}'
            if profiles[mode] != profiles[arm]:
                raise RuntimeError(f'{case}/{mode} profile counters differ between Bald and LLD')
            ratios[arm] = paired_ratio(samples['lld/plain'], samples[arm])
            lld_overheads = [link / plain for link, plain in zip(samples[arm], samples['lld/plain'])]
            bald_overheads = [link / plain for link, plain in zip(samples[mode], samples['plain'])]
            relative_overheads[mode] = paired_ratio(lld_overheads, bald_overheads)
    print(f'{case}: ' + ', '.join(f'{arm} {ms:.3f} ms' for arm, ms in medians.items()))
    return {'commands': commands, 'schedule': schedule, 'samples_ms': samples, 'median_ms': medians,
            'paired_ratio_to_plain_and_95ci': ratios,
            'bald_over_lld_pgo_multiplier_and_95ci': relative_overheads,
            'output_bytes': {arm: path.stat().st_size for arm, path in paths.items()}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bald', type=Path, default=Path('target/release/bald'))
    parser.add_argument('--reference-lld', help='also time this ld.lld on the same inputs')
    parser.add_argument('--clang', default='clang')
    parser.add_argument('--llvm-profdata', default='llvm-profdata')
    parser.add_argument('--output-dir', type=Path, required=True, help='new directory for inputs and results')
    parser.add_argument('--units', type=int, default=32)
    parser.add_argument('--functions-per-unit', type=int, default=128)
    parser.add_argument('--rounds', type=int, default=6)
    parser.add_argument('--threads', type=int, default=4)
    args = parser.parse_args()
    if sys.platform != 'linux':
        parser.error('this benchmark requires a native Linux ELF toolchain')
    if min(args.units, args.functions_per_unit, args.threads) < 1 or args.rounds < 2:
        parser.error('units, functions per unit and threads must be positive, with at least two rounds')
    args.bald = args.bald.absolute()
    if not args.bald.is_file():
        parser.error(f'Bald executable not found at {args.bald}')
    for name in ('clang', 'llvm_profdata', 'reference_lld'):
        tool = getattr(args, name)
        if tool is None:
            continue
        path = shutil.which(tool)
        if path is None:
            parser.error(f'executable not found: {tool}')
        setattr(args, name, str(Path(path).absolute()))
    work = args.output_dir.resolve()
    work.mkdir(parents=True)
    tool_env = controlled_environment(preserve=('LD_LIBRARY_PATH',))
    sources = write_sources(work, args.units, args.functions_per_unit)
    objects = prepare_objects(args.clang, sources, work, tool_env)
    functions = args.units * args.functions_per_unit
    report = {
        'clang': checked([args.clang, '--version'], work, tool_env).stdout.strip(),
        'llvm_profdata': checked([args.llvm_profdata, '--version'], work, tool_env).stdout.strip(),
        'bald_sha256': sha256_file(args.bald),
        'start_stop_policy': 'nostart-stop-gc',
        'units': args.units, 'functions_per_unit': args.functions_per_unit, 'threads': args.threads,
        'object_bytes': {arm: sum(path.stat().st_size for path in paths) for arm, paths in objects.items()},
        'cases': {case: measure_links(args, objects, work, tool_env, case, f'{functions * (functions + 1) // 2}\n')
                  for case in ['keep-sections', 'gc-sections']},
    }
    if args.reference_lld:
        report['reference_lld'] = {
            'version': checked([args.reference_lld, '--version'], work, tool_env).stdout.strip(),
            'sha256': sha256_file(args.reference_lld),
        }
    (work / 'results.json').write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()
