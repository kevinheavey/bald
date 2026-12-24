#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Replay a pinned commit series through a Cargo or CMake build on Linux or macOS.

Each step checks out the next first-parent commit and runs the series'
build once (`cargo build`, or a CMake target built with Ninja and Clang),
with this script as Clang's `--ld-path`. Links other than the measured
binary go to Bald with its cache off, untimed. The measured link runs once
per arm, in an order that rotates each step, on the same inputs while the
build keeps them. Every arm writes its own output, so
Bald's incremental arm relinks the output its previous link left. Its
--stats lines say whether it patched, re-placed or linked in full, and why.

An arm's output goes where Cargo puts the binary, under a target directory
of the arm's own: a new dependency version changes the unit's hash, and so
the path, and the arm then starts there with no output and no cache. As
Cargo and rustc do, each step deletes the old output before the link and
hard-links the new one to `target/<profile>/` after it. `--fixed-output`
links every step to one path instead, over the previous output, as runs
before 2026-12-23 did: their times are not comparable with the default's.
CMake keeps its outputs, so its series always does that.

After each step, every arm's binary runs the series' check command, and the
arms' outputs must agree.

Arms:

- bald-incremental: Bald as a developer gets it (the incremental layout and
  relink cache on by default for debug-info links)
- bald-full: `--no-incremental --cache=0`
- with --baseline: `baseline-*` twins of both, run by another Bald binary,
  and paired ratios at the end (the way to compare two Bald commits)
- rivals: Mold and Wild on Linux, Apple `ld` and `ld64.lld` on macOS, where
  found (or named by --rival NAME=PATH)

Step 0 is the full link that starts the series. Totals exclude it. The
first relink of Bald's incremental arm also links in full, because no cache
exists after an output's first link.

Run a link-heavy step on a quiet host. Bald sizes its pool from the load
average, which includes the compile that just ran.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shlex
import shutil
import stat
import statistics
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import incremental_series as series_table  # noqa: E402

STATE = 'BALD_SERIES_STATE'


def outcome(stats: str) -> str:
    """How a Bald link ended, from its --stats lines."""
    if re.search(r'null.link', stats, re.I):
        return 'null'
    # A patch in place (`patch-link`), or one that re-placed nothing; a
    # re-placement can still be declined after it reports what it changes.
    if 'replace-link' in stats or 'patch-link' in stats:
        return 're-place' if 'incremental re-place:' in stats else 'patch'
    reasons = re.findall(r'(?:re-place (?:not tried|declined)|fast relink declined|incremental link resting)[:]? (.*)',
                         stats)
    return 'full: ' + ' / '.join(reasons) if reasons else 'full'


def kind(text: str) -> str:
    """`outcome` without its reason, numbers or detail."""
    return text.split(':', 1)[0]


def output_of(arguments: list[str]) -> int | None:
    """The index of the -o operand."""
    for index, value in enumerate(arguments[:-1]):
        if value == '-o':
            return index + 1
    return None


def expanded(arguments: list[str]) -> list[str]:
    """`arguments` with each response file (`@path`, as Clang passes a long
    command line: typst's) read in place, as GNU quoting splits it."""
    out = []
    for value in arguments:
        if value.startswith('@') and Path(value[1:]).is_file():
            out += expanded(shlex.split(Path(value[1:]).read_text(errors='replace')))
        else:
            out.append(value)
    return out


def warm(arguments: list[str], at: int | None):
    """Read every input file once, untimed, so each arm starts with them
    cached. A 20-second typst compile on a 16 GB Mac evicted ~0.9 GB of the
    unchanged inputs, and the first arm to run read them back: it took 2-3
    times as long as the others (parse below one CPU), whichever arm it was."""
    for index, value in enumerate(arguments):
        path = Path(value)
        if index == at or not path.is_file():
            continue
        with path.open('rb') as file:
            while file.read(1 << 22):
                pass


def arm_output(state: dict, arm: str, output: Path) -> tuple[Path, Path | None]:
    """Where `arm` links the build's `output`, and the name Cargo would
    hard-link it to: the same places in a target directory of its own, or
    one fixed path (and no link)."""
    root = Path(state['outputs']) / arm
    target = state.get('target')
    output = Path(os.path.abspath(output))
    if not target or not output.is_relative_to(target):
        return root / state['binary'], None
    relative = output.relative_to(target)
    # target/[<triple>/]<profile>/{deps/<file>,build/<package>/<hash>/out/<file>}
    depth = next((at for at, part in enumerate(relative.parts) if part in ('deps', 'build')), None)
    if depth is None:
        return root / relative, None
    return root / relative, root.joinpath(*relative.parts[:depth], state['binary'])


def as_cargo_leaves_it(path: Path):
    """Delete an old output as a Cargo build does before it links: the
    file, with the unit's whole `out/` in the layout that has one."""
    if path.parent.name == 'out':
        shutil.rmtree(path.parent, ignore_errors=True)
    path.unlink(missing_ok=True)
    path.parent.mkdir(parents=True, exist_ok=True)


def allocated(directory: Path) -> int:
    """The bytes the files under `directory` take on disk, a hard-linked
    one once."""
    files = {}
    for path in directory.rglob('*'):
        try:
            entry = path.lstat()
        except OSError:
            continue  # A linker's teardown may still be renaming its files.
        if stat.S_ISREG(entry.st_mode):
            files[entry.st_dev, entry.st_ino] = entry.st_blocks * 512
    return sum(files.values())


def as_linker(arguments: list[str]) -> int:
    """Clang runs this as its linker during a step."""
    state = json.loads(Path(os.environ[STATE]).read_text())
    given, arguments = arguments, expanded(arguments)
    at = output_of(arguments)
    output = Path(arguments[at]) if at is not None else Path()
    binary = state['binary']
    # rustc names a binary's output after its crate (`rust_analyzer-<hash>`,
    # or `rust_analyzer` where Cargo keeps it in `build/<package>/<hash>/out`).
    crate = binary.replace('-', '_')
    measured = at is not None and (output.name in (binary, crate) or (output.name.startswith(crate + '-')
                                                                      and '.' not in output.name))
    if not measured:
        quiet = [state['arms']['bald-full']['command'][0], '--no-incremental', '--cache=0']
        os.execv(quiet[0], quiet + given)
    names = list(state['arms'])
    shift = state['step'] % len(names)
    order = names[shift:] + names[:shift]
    warm(arguments, at)
    links = {}
    for arm in order:
        spec = state['arms'][arm]
        target, uplifted = arm_output(state, arm, output)
        target.parent.mkdir(parents=True, exist_ok=True)
        # Seen by whether an arm linked here before, not by its output: that
        # is deleted.
        seen = Path(state['outputs']) / arm / 'paths.txt'
        paths = seen.read_text().splitlines() if seen.exists() else []
        new_path = str(target) not in paths
        if new_path:
            seen.write_text('\n'.join([*paths, str(target)]))
        if uplifted:
            as_cargo_leaves_it(target)
        # Through a response file of its own: a long command line may not fit.
        response = Path(state['outputs']) / arm / 'arguments.rsp'
        response.write_text(shlex.join(arguments[:at] + [str(target)] + arguments[at + 1:]))
        command = spec['command'] + [f'@{response}']
        time.sleep(state['gap'])
        started = time.perf_counter()
        process = subprocess.run(command, capture_output=True, text=True, errors='replace')
        seconds = time.perf_counter() - started
        links[arm] = {'seconds': seconds, 'exit_code': process.returncode, 'path': str(target), 'new_path': new_path,
                      'stats': [line for line in process.stderr.splitlines() if line.startswith('bald: ')]}
        if process.returncode:
            links[arm]['stderr'] = process.stderr[-4000:]
            sys.stderr.write(f'{arm} failed ({process.returncode}):\n{process.stderr[-4000:]}\n')
        elif uplifted:
            uplifted.unlink(missing_ok=True)
            os.link(target, uplifted)
    record = {'order': order, 'links': links, 'arguments': arguments, 'output': os.path.abspath(output)}
    Path(state['record']).write_text(json.dumps(record), encoding='utf-8')
    if any(link['exit_code'] for link in links.values()):
        return 1
    shutil.copyfile(links['bald-full']['path'], output)
    output.chmod(0o755)
    return 0


def rivals(requested: list[str], system: str) -> dict[str, str]:
    found = {}
    if system == 'Linux':
        for name in ('mold', 'wild'):
            if path := shutil.which(name):
                found[name] = path
    elif system == 'Darwin':
        apple = subprocess.run(['xcrun', '-f', 'ld'], capture_output=True, text=True)
        if apple.returncode == 0 and apple.stdout.strip():
            found['apple-ld'] = apple.stdout.strip()
        for path in (shutil.which('ld64.lld'), '/opt/homebrew/opt/lld/bin/ld64.lld', '/usr/local/opt/lld/bin/ld64.lld'):
            if path and Path(path).is_file():
                found['ld64.lld'] = path
                break
    for value in requested:
        name, _, path = value.partition('=')
        if not path:
            found.pop(name, None)
        else:
            found[name] = str(Path(path).resolve())
    return found


def checked(executable: Path, checks: list, source: Path) -> dict:
    """Run the series' checks: each a list of arguments, or {'args', 'stdin'}
    where stdin names a file in the checkout. A name after `@`, as stdin or
    an argument, is one beside this script. The digest covers every check's
    exit code and output."""
    digest, codes, lines, errors = hashlib.sha256(), [], 0, ''
    for check in checks if isinstance(checks[0], (list, dict)) else [checks]:
        args, stdin = (check['args'], check.get('stdin')) if isinstance(check, dict) else (check, None)
        here = Path(__file__).resolve().parent
        args = [str(here / arg[1:]) if arg.startswith('@') else arg for arg in args]
        if stdin:
            stdin = here / stdin[1:] if stdin.startswith('@') else source / stdin
        try:
            data = stdin.read_bytes() if stdin else None
        except OSError as error:
            codes.append(f'missing {error.filename}')
            continue
        process = subprocess.run([str(executable), *args], cwd=source, input=data, capture_output=True, timeout=600)
        digest.update(process.returncode.to_bytes(4, 'little', signed=True) + process.stdout)
        codes.append(process.returncode)
        lines += process.stdout.count(b'\n')
        errors += process.stderr[-300:].decode('utf-8', 'replace')
    return {'exit_code': codes, 'lines': lines, 'digest': digest.hexdigest()[:16], 'stderr': errors[-600:]}


def summarize(report: dict) -> list[str]:
    for step in report['steps']:
        if 'links' in step:
            step['outcomes'] = {arm: outcome('\n'.join(link['stats'])) for arm, link in step['links'].items()
                                if arm.startswith(('bald-', 'baseline-'))}
    steps = [step for step in report['steps'][1:] if 'links' in step]
    lines = [f"{len(steps)} of {len(report['steps']) - 1} steps after the first linked"]
    for arm in report['arms']:
        times = [step['links'][arm]['seconds'] * 1000 for step in steps if arm in step['links']]
        if times:
            lines.append(f'{arm:22} total {sum(times) / 1000:7.2f} s  median {statistics.median(times):7.1f} ms  '
                         f'mean {statistics.mean(times):7.1f} ms  max {max(times):7.1f} ms')
    for arm in report['arms']:
        outcomes = [(step['outcomes'][arm], step['links'][arm]['seconds'] * 1000)
                    for step in steps if arm in step.get('outcomes', {})]
        if not outcomes or arm.endswith('-full'):
            continue
        for name, count in Counter(kind(text) for text, _ in outcomes).most_common():
            median = statistics.median(ms for text, ms in outcomes if kind(text) == name)
            lines.append(f'{arm}: {count} {name} (median {median:.1f} ms)')
        reasons = Counter(re.sub(r'\d+', 'N', text) for text, _ in outcomes if kind(text) == 'full')
        for reason, count in reasons.most_common(8):
            lines.append(f'    {count:3} {reason[:220]}')
        # A link at a path no cache was kept for, and the first after it.
        moved = [step for step in steps if step['links'].get(arm, {}).get('new_path')]
        after = [step for step, previous in zip(steps[1:], steps) if previous in moved and step not in moved]
        for name, group in (('at a new output path', moved), ('next after one', after)):
            if group:
                median = statistics.median(step['links'][arm]['seconds'] * 1000 for step in group)
                kinds = Counter(kind(step['outcomes'][arm]) for step in group)
                lines.append(f"{arm}: {len(group)} {name} (median {median:.1f} ms: "
                             f"{', '.join(f'{count} {name}' for name, count in kinds.most_common())})")
    for arm in report['arms']:
        disk = [step['links'][arm]['disk'] for step in steps if 'disk' in step['links'].get(arm, {})]
        if disk:
            lines.append(f'{arm:22} {disk[-1] / 1e6:7.0f} MB on disk at the end (outputs and caches beside them)')
    lines += series_table.paired(report['steps'])
    disagreed = [step['step'] for step in report['steps'] if step.get('disagree')]
    failed = [step['step'] for step in report['steps'] if step.get('build_exit_code')]
    lines.append(f"outputs disagreed at steps: {disagreed or 'none'}; failed builds: {failed or 'none'}")
    return lines


def cargo(series: dict, source: Path, work: Path, wrapper: Path, system: str, environment: dict):
    """A Cargo build: rustc links through Clang with the wrapper as its linker."""
    flags = f'-C linker=clang -C link-arg=--ld-path={wrapper}'
    if system == 'Linux':
        # rustc's own rust-lld would bypass --ld-path.
        flags += ' -C linker-features=-lld -C link-self-contained=-linker'
    environment = dict(environment, CARGO_TARGET_DIR=str(work / 'target'), CARGO_TERM_COLOR='never', RUSTFLAGS=flags)
    environment.pop('CARGO_ENCODED_RUSTFLAGS', None)
    build = series['build']
    package = build[build.index('-p') + 1] if '-p' in build else series['binary']

    def step(index: int):
        if index == 0:
            # A target directory from an earlier run would not link step 0.
            subprocess.run(['cargo', 'clean', '--quiet', '-p', package], cwd=source, env=environment, check=True)
        process = subprocess.run(['cargo', *build], cwd=source, env=environment, capture_output=True, text=True,
                                 errors='replace')
        compiled = [line.split()[1] for line in process.stderr.splitlines() if line.strip().startswith('Compiling')]
        prune_codegen_objects(work / 'target')
        return process, compiled
    return step


def prune_codegen_objects(target: Path):
    """Delete the per-codegen-unit objects rustc leaves beside an rlib on
    macOS (for debug info, under new names each compile) that are older
    than the rlib: no later link reads them. Left alone, typst's series grew
    its target directory by ~150 GB a day (13,315 objects, 4.4 GB, beside
    typst-library's rlib). Whole build directories stay: a package has
    several in use at once (its build script, the script's output, its
    library for target and host), and deleting the newest four of each
    rebuilt ~130 crates a step."""
    for rlib in target.glob('*/build/*/*/out/lib*.rlib'):
        # Objects written by the compile that wrote this rlib come shortly
        # before it.
        before = rlib.stat().st_mtime - 120
        for unit in rlib.parent.glob('*.rcgu.o'):
            if unit.stat().st_mtime < before:
                unit.unlink(missing_ok=True)


def cmake(series: dict, source: Path, work: Path, wrapper: Path, system: str, environment: dict):
    """A CMake build with Ninja and Clang, the wrapper as Clang's linker:
    configured once, then built for the series' target at each step."""
    directory = work / 'build'

    def step(index: int):
        if index == 0:
            shutil.rmtree(directory, ignore_errors=True)
            configure = subprocess.run(
                ['cmake', '-S', str(source), '-B', str(directory), '-G', 'Ninja', '-DCMAKE_C_COMPILER=clang',
                 '-DCMAKE_CXX_COMPILER=clang++', f'-DCMAKE_EXE_LINKER_FLAGS=--ld-path={wrapper}',
                 *series.get('configure', [])], env=environment, capture_output=True, text=True, errors='replace')
            if configure.returncode:
                return configure, []
        process = subprocess.run(['cmake', '--build', str(directory), '--target', series['target']], env=environment,
                                 capture_output=True, text=True, errors='replace')
        compiled = [line.split()[-1] for line in process.stdout.splitlines() if ' Building ' in line]
        return process, compiled
    return step


BUILDS = {'cargo': cargo, 'cmake': cmake}


def main() -> int:
    if os.environ.get(STATE):
        return as_linker(sys.argv[1:])
    system = platform.system()
    cargo_series = sorted(name for name, entry in series_table.SERIES.items() if entry['script'] in BUILDS)
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--summarize', type=Path, metavar='REPORT', help="Print an earlier run's summary again")
    parser.add_argument('--series', choices=cargo_series)
    parser.add_argument('--directory', type=Path,
                        help="Work directory: the project's checkout, target directory, outputs and logs")
    parser.add_argument('--source', type=Path, help='An existing checkout to use (default: DIRECTORY/source)')
    parser.add_argument('--bald', type=Path, help='The Bald binary to measure')
    parser.add_argument('--baseline', type=Path, help='Another Bald binary, for paired baseline-* arms')
    parser.add_argument('--rival', action='append', default=[], metavar='NAME=PATH',
                        help='Add or replace a rival linker; NAME= drops a detected one')
    parser.add_argument('--no-rivals', action='store_true')
    parser.add_argument('--limit', type=int, help='Stop after this many steps past the first')
    parser.add_argument('--fixed-output', action='store_true',
                        help='Link every step of a Cargo series to one path, over the previous output')
    parser.add_argument('--gap', type=float, default=1.0, help='Seconds to wait before each arm link')
    parser.add_argument('--json', type=Path, help='Write the report here (default: DIRECTORY/report.json)')
    args = parser.parse_args()
    if args.summarize:
        report = json.loads(args.summarize.read_text())
        print('\n'.join(summarize(report)))
        return 0
    if not (args.series and args.directory and args.bald):
        parser.error('--series, --directory and --bald are required')
    if system not in ('Linux', 'Darwin'):
        parser.error('Linux and macOS only (Windows: bench-incremental-windows-apps.py)')
    series = series_table.SERIES[args.series]
    work = args.directory.resolve()
    work.mkdir(parents=True, exist_ok=True)
    source = (args.source or work / 'source').resolve()
    if not source.exists():
        subprocess.run(['git', 'clone', '--quiet', '--filter=blob:none', series['repository'], str(source)],
                       check=True)
    base, head = series_table.resolve(args.series, source, series['script']).split('..')
    commits = [base] + subprocess.run(['git', '-C', str(source), 'rev-list', '--first-parent', '--reverse',
                                       f'{base}..{head}'], capture_output=True, text=True,
                                      check=True).stdout.split()
    if args.limit is not None:
        commits = commits[:args.limit + 1]

    bald, baseline = args.bald.resolve(), args.baseline.resolve() if args.baseline else None
    arms = {'bald-incremental': {'command': [str(bald), '--stats']},
            'bald-full': {'command': [str(bald), '--stats', '--no-incremental', '--cache=0']}}
    if baseline:
        arms['baseline-incremental'] = {'command': [str(baseline), '--stats']}
        arms['baseline-full'] = {'command': [str(baseline), '--stats', '--no-incremental', '--cache=0']}
    for name, path in ({} if args.no_rivals else rivals(args.rival, system)).items():
        arms[name] = {'command': [path]}

    # Each run starts with empty relink caches: they live under the user
    # cache root, keyed by output path, so an earlier run's refusal record
    # and patch ledger would otherwise decide this run's first attempts.
    outputs, logs, caches = work / 'outputs', work / 'logs', work / 'caches'
    for directory in (outputs, logs, caches):
        shutil.rmtree(directory, ignore_errors=True)
        directory.mkdir()
    # Bald keeps an output's relink cache beside it under a directory
    # marked as a cache, as Cargo marks its target directory.
    target_directory = str(work / 'target') if series['script'] == 'cargo' and not args.fixed_output else None
    for arm in arms if target_directory else ():
        (outputs / arm).mkdir()
        (outputs / arm / 'CACHEDIR.TAG').write_text('Signature: 8a477f597d28d172789f06886806bc55\n')
    wrapper = work / 'ld-wrapper'
    wrapper.write_text(f'#!/bin/sh\nexec "{sys.executable}" -I "{Path(__file__).resolve()}" "$@"\n')
    wrapper.chmod(0o755)
    state = work / 'state.json'
    build_step = BUILDS[series['script']](series, source, work, wrapper, system, dict(os.environ, **{STATE: str(state), 'XDG_CACHE_HOME': str(caches)}))

    report = {'series': args.series, 'host': platform.node(), 'system': system, 'machine': platform.machine(),
              'started': time.strftime('%Y-%m-%dT%H:%M:%S%z'), 'bald': str(bald),
              'baseline': str(baseline) if baseline else None, 'fixed_output': target_directory is None,
              'arms': {name: spec['command'] for name, spec in arms.items()}, 'steps': []}
    target = args.json or work / 'report.json'
    for step, commit in enumerate(commits):
        subprocess.run(['git', '-C', str(source), 'checkout', '--quiet', '--detach', commit], check=True)
        record = logs / f'step-{step:04}.json'
        state.write_text(json.dumps({'step': step, 'binary': series['binary'], 'gap': args.gap,
                                     'target': target_directory,
                                     'outputs': str(outputs), 'record': str(record), 'arms': arms}))
        started = time.perf_counter()
        build, compiled = build_step(step)
        entry = {'step': step, 'commit': commit, 'build_seconds': time.perf_counter() - started,
                 'build_exit_code': build.returncode, 'compiled': compiled}
        if build.returncode:
            entry['build_stderr'] = (build.stdout + build.stderr)[-3000:]
        if record.exists():
            linked = json.loads(record.read_text())
            entry['order'], entry['links'] = linked['order'], linked['links']
            for arm, link in entry['links'].items():
                link['disk'] = allocated(outputs / arm)
            entry['outcomes'] = {arm: outcome('\n'.join(link['stats']))
                                 for arm, link in linked['links'].items() if arm.startswith(('bald-', 'baseline-'))}
            if build.returncode == 0:
                # Each arm's binary runs from the build's own output path: a
                # build-tree CMake finds its modules from there.
                real = Path(linked['output'])
                entry['checks'] = {}
                for arm in [*arms, 'bald-full']:
                    # A new file: a check may have left the last one running
                    # (Wild's), and a running program cannot be written.
                    real.unlink(missing_ok=True)
                    shutil.copyfile(entry['links'][arm]['path'], real)
                    real.chmod(0o755)
                    entry['checks'][arm] = checked(real, series['check'], source)
                entry['disagree'] = len({(str(c['exit_code']), c['digest']) for c in entry['checks'].values()}) > 1
        report['steps'].append(entry)
        target.write_text(json.dumps(report, indent=1))
        times = ' '.join(f"{arm}={link['seconds'] * 1000:.0f}ms" for arm, link in entry.get('links', {}).items())
        kinds = ' '.join(f'{arm}:{kind(text)}' for arm, text in entry.get('outcomes', {}).items()
                         if not arm.endswith('-full'))
        print(f"[{step}/{len(commits) - 1}] {commit[:10]} build {entry['build_seconds']:.1f}s "
              f"exit {build.returncode} {times or 'no link'} {kinds}"
              f"{' OUTPUTS DISAGREE' if entry.get('disagree') else ''}", flush=True)
    report['summary'] = summarize(report)
    target.write_text(json.dumps(report, indent=1))
    print('\n'.join(report['summary']))
    print(f'report: {target}')
    bad = any(step.get('disagree') or step.get('build_exit_code') for step in report['steps'])
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
