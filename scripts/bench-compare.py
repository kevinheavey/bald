#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Compare two Bald builds over every kind of link: time, instructions, memory and sizes.

    scripts/bench-compare.py gen ROOT [--only NAME ...]
    scripts/bench-compare.py run --base OLD --new NEW --result R.json WORKLOAD ...
        [--measure wall,resources,syscalls,instructions,instructions4]
        [--rounds 15] [--jobs 1]
        [--modes default,incremental] [--steps cold,over,first,second,null,edits]
    scripts/bench-compare.py report R.json ... [--threshold 1.0]

A WORKLOAD is a directory as scripts/prepare-linux-cross.py and
scripts/bench-linux-cross-relink.py write them: `workload.json` (`arguments`,
`output`), the inputs and, for an edit loop, `edits.json` and `steps/`.
Optional keys in `workload.json`: `program`, the name Bald is started under
(default `bald`); `incremental`, the arguments that ask for the incremental
layout (default `--incremental`; `null` skips that mode); and `tree`, a
directory to link in instead of the workload's own `inputs/`, for captures
whose arguments are relative to it (edited files are then named from it too).

`gen` compiles C++ programs with Clang for each output format, in several
sizes, with edit loops (a same-size constant, a longer body, an added
function, a revert). Small programs are most links, so sizes start at one
object.

Each workload is linked by both builds in the same states:

    cold   a fresh output, no cache       over   the same over an existing output
    first  a fresh output, empty cache    second the same link again, which by
    null   and once more                         default prepares ELF's cache
    and each edit, relinked from the previous state

All but `cold` and `over` run in Bald's default mode and with the incremental
layout. Each build has its own directory and cache, renamed to one path while
it links, since outputs record paths. `--measure` chooses:

    instructions   one `--no-fork` run under callgrind with one thread. Hardware
                   counters are often missing in virtual machines, and these
                   counts repeat to within about 0.02% on a busy host.
    instructions4  the same with four threads (any number works). Idle workers
                   spin, so expect a few percent of noise.
    syscalls       system calls of a `--no-fork` run at four threads, by strace,
                   without the futex and sched_yield calls that waiting makes.
    resources      median peak RSS, page faults, bytes read and written by
                   system calls (not through mappings) and CPU time of
                   `--no-fork` links.
    wall           interleaved rounds, timed to the original process's exit.

The first four work on a shared machine, CPU time excepted. They miss what
mappings, locks and thread scaling cost, which only `wall` shows, and `wall`
needs a quiet one: no other work, fixed CPU frequency if possible, warm inputs
on a real disk (not tmpfs) with 20% free, and at least 15 rounds. It first links
with a second copy of BASE as a control, and marks a difference only when its 95%
interval clears both 1% and the control's own. Needs Clang, and Valgrind and
strace for their measures.

Bald links in full where patches have been slower, which measuring distorts, so
all but `wall` turn that off: there, a link that changes from patched to full
changed for another reason.

Every link also records its `--stats` outcome, output size and cache size, and
whether both builds wrote the same bytes.

`report` prints each state's change from BASE to NEW and lists links that one
build patched and the other did not.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import sys
import threading
import time

import bench_env
import bench_exec
import bench_stats

ARMS = ('base', 'cand')
CONTROL = 'ctrl'  # the base build again: its difference from `base` is the noise
STATES = ('cold', 'over', 'first', 'second', 'null', 'edits')
MODES = ('default', 'incremental')
MEASURES = ('instructions', 'syscalls', 'resources', 'wall')

# --- Generated programs ----------------------------------------------------

EDITS = ('constant', 'body', 'function', 'revert')
TARGETS = {
    'elf-x64': dict(triple='x86_64-linux-gnu', program='ld.lld', output='out', link=[]),
    'elf-x64-gnu': dict(triple='x86_64-linux-gnu', program='ld', output='out', link=[]),
    'elf-x64-so': dict(triple='x86_64-linux-gnu', program='ld.lld', output='out.so', link=['-shared'],
                       flags=['-fPIC']),
    'elf-a64': dict(triple='aarch64-linux-gnu', program='ld.lld', output='out', link=[]),
    'macho-a64': dict(triple='arm64-apple-macos11', program='bald', output='out.dylib', entry=False,
                      link=['-arch', 'arm64', '-platform_version', 'macos', '11.0', '11.0', '-dylib',
                            '-install_name', '@rpath/out.dylib']),
    'pe-msvc': dict(triple='x86_64-pc-windows-msvc', program='lld-link', output='out.exe',
                    link=['/entry:entry', '/subsystem:console', '/nodefaultlib'], out='/out:{output}',
                    debug='/debug', gc='/opt:ref', incremental=['/incremental'], flags=['-fno-use-cxa-atexit']),
    'mingw': dict(triple='x86_64-w64-mingw32', program='bald', output='out.exe',
                  link=['-m', 'i386pep', '-e', 'entry', '--subsystem', 'console']),
    'wasm': dict(triple='wasm32-unknown-unknown', program='wasm-ld', output='out.wasm',
                 link=['--no-entry', '--export=entry']),
    'elf-x64-r': dict(triple='x86_64-linux-gnu', program='ld.lld', output='out.o', link=['-r']),
    'wasm-r': dict(triple='wasm32-unknown-unknown', program='wasm-ld', output='out.o', link=['-r']),
}
SIZES = {'1': (1, 1), '20': (20, 10), '300': (300, 40)}
# (name suffix, size, debug, gc)
KINDS = (('1', '1', False, False), ('20', '20', False, False), ('20-debug', '20', True, False),
         ('300-debug', '300', True, False), ('300-gc', '300', False, True))


def source(unit: int, units: int, functions: int, edit: str | None) -> str:
    """One C++ translation unit: inline (COMDAT) helpers shared by all units,
    typed data, strings, and functions that call into the next unit."""
    lines = ['typedef unsigned long long u64; typedef unsigned u32;',
             'template <int N> struct Box { u64 v[N]; Box *next; '
             'u64 total() const { u64 t = 0; for (int i = 0; i < N; i++) t += v[i]; return t; } };',
             f'template <int N> __attribute__((noinline)) u64 fold(const Box<N> &b) '
             '{ return b.total() * 31 + N; }',
             'namespace app { struct Item { const char *name; u64 (*run)(u64); u32 kind; }; }']
    if unit + 1 < units:
        lines += [f'namespace app {{ u64 unit{unit + 1}_function{f}(u64); }}' for f in range(functions)]
    lines.append('namespace app {')
    lines.append(f'static Box<{unit % 7 + 2}> state{unit};')
    for f in range(functions):
        callee = f'unit{unit + 1}_function{f}(x + {f})' if unit + 1 < units else 'x'
        constant = 1000 + f
        extra = ''
        if f == 0 and edit in ('constant', 'body', 'function'):
            constant += 5000
        if f == 0 and edit in ('body', 'function'):
            extra = f'  for (u32 i = 0; i < 9; i++) {{ state{unit}.v[i & 1] += x * i; x ^= x >> 3; }}\n'
        if f == 0 and edit == 'function':
            lines.append('__attribute__((noinline)) u64 added_function(u64 x) { return x * 77 + 5; }')
            extra += '  x += added_function(x);\n'
        lines.append(f'u64 unit{unit}_function{f}(u64 x) {{\n{extra}  state{unit}.v[0] += x ^ {constant};\n'
                     f'  return {callee} + fold(state{unit});\n}}')
    lines.append(f'extern const Item items{unit}[]; const Item items{unit}[] = {{')
    lines += [f'  {{"item number {f} of unit {unit}", unit{unit}_function{f}, {f}}},' for f in range(functions)]
    lines.append('};')
    if units > 2 and unit % 3 == 0:
        # Unreferenced outside this file: section GC drops it.
        lines.append(f'u64 unused{unit}(u64 x) {{ return fold(state{unit}) + x; }}')
    lines.append(f'u64 pick{unit}(u32 i, u64 x) {{ return items{unit}[i % {functions}].run(x); }}')
    lines.append('}')
    if unit == 0:
        lines.append('extern "C" __attribute__((visibility("default"))) u64 entry() '
                     '{ return app::pick0(0, 3); }')
        lines.append('extern "C" void _start() { entry(); for (;;) {} }')
    return '\n'.join(lines) + '\n'


def compile_source(clang: str, target: dict, debug: bool, text: str, path: Path):
    path.parent.mkdir(parents=True, exist_ok=True)
    command = [clang, f'--target={target["triple"]}', '-x', 'c++', '-std=c++17', '-O1', '-ffreestanding',
               '-fno-rtti', '-ffunction-sections', '-fdata-sections', *target.get('flags', []),
               *(['-g'] if debug else []), '-c', '-', '-o', str(path)]
    done = subprocess.run(command, input=text, text=True, capture_output=True)
    if done.returncode:
        raise SystemExit(f'{" ".join(command)}\n{done.stderr}')


def generate(root: Path, only: list[str] | None, clang: str):
    jobs = []
    for target_name, target in TARGETS.items():
        for suffix, size, debug, gc in KINDS:
            name = f'{target_name}-{suffix}'
            if only and name not in only and target_name not in only:
                continue
            units, functions = SIZES[size]
            workload = root / name
            shutil.rmtree(workload, ignore_errors=True)
            pe = target_name == 'pe-msvc'
            arguments = [*target['link']]
            if debug and 'debug' in target:
                arguments.append(target['debug'])
            if gc and '-r' not in arguments:
                arguments.append(target.get('gc', '-dead_strip' if target_name.startswith('macho') else '--gc-sections'))
            arguments += [target['out']] if pe else ['-o', '{output}']
            arguments += [f'inputs/unit{u}.o' for u in range(units)]
            incremental = target.get('incremental', ['--incremental'])
            record = {'program': target['program'], 'output': target['output'], 'arguments': arguments,
                      'incremental': incremental}
            workload.mkdir(parents=True)
            (workload / 'workload.json').write_text(json.dumps(record, indent=1) + '\n')
            jobs += [(target, debug, source(u, units, functions, None), workload / f'inputs/unit{u}.o')
                     for u in range(units)]
            edited = units // 2
            steps = []
            for index, edit in enumerate(EDITS):
                directory = f'steps/{index + 1:02}-{edit}'
                steps.append({'name': edit, 'directory': directory, 'files': [f'unit{edited}.o']})
                jobs.append((target, debug, source(edited, units, functions, None if edit == 'revert' else edit),
                             workload / directory / f'unit{edited}.o'))
            (workload / 'edits.json').write_text(json.dumps({'steps': steps}, indent=1) + '\n')
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        for future in [pool.submit(compile_source, clang, *job) for job in jobs]:
            future.result()


# --- Running ---------------------------------------------------------------

print_lock = threading.Lock()


def sha256(path: Path) -> str:
    with open(path, 'rb') as file:
        return hashlib.file_digest(file, 'sha256').hexdigest()


def tree_size(path: Path) -> int:
    return sum(p.lstat().st_size for p in path.rglob('*') if p.is_file()) if path.is_dir() else 0


def outcome(diagnostic: str) -> str:
    """The --stats lines that say how a link ended and why."""
    lines = [line.strip() for line in diagnostic.splitlines()]
    text = ' | '.join(line for line in lines
                      if re.search(r'patch|declin|refus|null-link|cold execution|full link|relink|re-?place|incremental', line, re.I))
    return re.sub(r'\d+(\.\d+)?\s*(ms|us|µs|s)\b', 'T', text)


class Arm:
    """One build's private copy of a workload, its cache and its output."""

    def __init__(self, root: Path, name: str, linker: Path, workload: Path, record: dict):
        self.workload, self.record = workload, record
        self.parked, self.root = root / name, root / 'run'
        self.directory = self.root / 'w'
        self.directory.mkdir(parents=True)
        # Hard links: an edit renames a new file into place, so the arms and
        # the workload stay apart.
        tree = record.get('tree')
        self.originals = Path(tree) if tree else workload / 'inputs'
        self.inputs = self.directory if tree else self.directory / 'inputs'
        shutil.copytree(self.originals, self.inputs, copy_function=os.link, symlinks=True, dirs_exist_ok=True)
        programs = self.root / 'bin'
        programs.mkdir()
        self.program = programs / record.get('program', 'bald')
        shutil.copy2(linker, self.program)
        self.cache = self.root / 'cache'
        self.home = self.root / 'home'
        self.home.mkdir()
        self.output = self.directory / record['output']
        self.arguments = record['arguments']
        self.root.rename(self.parked)

    def __enter__(self):
        self.parked.rename(self.root)
        return self

    def __exit__(self, *_):
        self.root.rename(self.parked)

    def reset(self):
        """No output and no cache."""
        for path in (self.output, self.output.with_suffix('.pdb')):
            path.unlink(missing_ok=True)
        shutil.rmtree(self.cache, ignore_errors=True)
        self.cache.mkdir()

    def restore(self):
        """The inputs before any edit."""
        for relative in {f for step in edits(self.workload) for f in [*step['files'], *(x[1] for x in step.get('links', []))]}:
            original = self.originals / relative
            target = self.inputs / relative
            if original.exists():
                self.replace(original, target)
            else:
                target.unlink(missing_ok=True)
        self.arguments = self.record['arguments']

    @staticmethod
    def replace(source: Path, target: Path):
        """As a compiler writes: a new file renamed into place."""
        target.parent.mkdir(parents=True, exist_ok=True)
        temporary = target.with_name(target.name + '.tmp')
        shutil.copyfile(source, temporary)
        os.replace(temporary, target)

    def apply(self, step: dict):
        for relative in step['files']:
            self.replace(self.workload / step['directory'] / relative, self.inputs / relative)
        for old, new in step.get('links', []):
            target = self.inputs / new
            target.unlink(missing_ok=True)
            os.link(self.inputs / old, target)
        self.arguments = step.get('arguments', self.arguments)

    def command(self, extra: list[str]) -> list[str]:
        arguments = [a.replace('{output}', self.record['output']) for a in self.arguments]
        return [str(self.program), *extra, *arguments]

    def environment(self, cached: bool) -> dict:
        environment = bench_env.controlled_environment()
        # The shipped default: links with debug information may be incremental.
        environment.pop('BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL', None)
        environment.update(HOME=str(self.home), XDG_CACHE_HOME=str(self.cache))
        # bench_exec.run and controls default this to 0; `1` is the shipped default.
        environment['BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL'] = '1' if cached else '0'
        if not cached:
            environment['BALD_CACHE'] = '0'
        return environment


def edits(workload: Path) -> list[dict]:
    path = workload / 'edits.json'
    return json.loads(path.read_text())['steps'] if path.is_file() else []


# exec keeps the peak RSS of the image it replaces, so a child started from this
# process would report Python's. This one starts it from a small image.
LAUNCHER = r'''
#include <stdio.h>
#include <signal.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>
int main(int argc, char **argv) {
    pid_t child = fork(); siginfo_t info;
    if (child == 0) { execv(argv[2], argv + 2); _exit(127); }
    int status; struct rusage u;
    /* The I/O counters are readable until the child is reaped. */
    if (child < 0 || waitid(P_PID, child, &info, WEXITED | WNOWAIT)) return 125;
    char path[64]; long read_bytes = -1, written = -1;
    snprintf(path, sizeof path, "/proc/%d/io", (int)child);
    FILE *io = fopen(path, "r");
    if (io) { if (fscanf(io, "rchar: %ld wchar: %ld", &read_bytes, &written) != 2) read_bytes = -1; fclose(io); }
    if (wait4(child, &status, 0, &u) != child) return 125;
    FILE *out = fopen(argv[1], "w");
    if (!out) return 125;
    fprintf(out, "%ld %ld %ld %ld %ld %ld", u.ru_maxrss, u.ru_minflt + u.ru_majflt, read_bytes, written, u.ru_utime.tv_sec * 1000000L + u.ru_utime.tv_usec,
            u.ru_stime.tv_sec * 1000000L + u.ru_stime.tv_usec);
    fclose(out);
    return WIFEXITED(status) ? WEXITSTATUS(status) : 128 + WTERMSIG(status);
}
'''


def launcher(scratch: Path) -> Path:
    path = scratch / 'launcher'
    if not path.exists():
        subprocess.run(['clang', '-O1', '-x', 'c', '-', '-o', path], input=LAUNCHER, text=True, check=True)
    return path


def link(arm: Arm, measure: str, extra: list[str], cached: bool, scratch: Path) -> dict:
    environment = arm.environment(cached)
    # Bald reads a file again whose times are within a clock tick of now.
    time.sleep(0.1)
    if measure == 'wall':
        # No --stats: reading its clocks is not part of a user's link.
        elapsed, code, drained, diagnostic = bench_exec.run(
            arm.command(extra), cwd=arm.directory, environment=environment, timeout=900)
        if code or not drained:
            raise RuntimeError(f'{arm.workload.name}: exit {code}: {diagnostic}')
        return {'wall_ms': elapsed}
    command = arm.command(['--no-fork', '--stats', *extra])
    # Bald gives up patching where patches took longer than full links. Measuring
    # slows each by a different factor, so let no link follow from a time.
    environment['BALD_INTERNAL_REPLACE_SPACING'] = '0'
    counts = scratch / 'callgrind.out'
    if measure == 'syscalls':
        environment['BALD_THREADS'] = '4'
        command = [shutil.which('strace'), '-f', '-qq', '-c', '-U', 'calls,name', '-o', str(counts), *command]
    if measure.startswith('instructions'):
        environment['BALD_THREADS'] = measure.removeprefix('instructions') or '1'
        command = [shutil.which('valgrind'), '--tool=callgrind', '--fair-sched=yes', f'--callgrind-out-file={counts}', *command]
    with open(scratch / 'stderr', 'w+') as errors:
        usage = scratch / 'usage'
        child = subprocess.run([launcher(scratch), usage, *command], cwd=arm.directory,
                               env=environment, stdin=subprocess.DEVNULL, stdout=errors, stderr=errors)
        errors.seek(0)
        diagnostic = errors.read()
    if child.returncode:
        raise RuntimeError(f'{arm.workload.name}: exit {child.returncode}: {diagnostic[-3000:]}')
    text = outcome(diagnostic)
    sample = {'route': kind(text), 'outcome': text[-700:], 'output_bytes': arm.output.stat().st_size,
              'cache_bytes': tree_size(arm.cache), 'sha256': sha256(arm.output)}
    pdb = arm.output.with_suffix('.pdb')
    if pdb.is_file():
        sample['pdb_bytes'] = pdb.stat().st_size
    if measure == 'syscalls':
        calls = {name: int(n) for n, name in re.findall(r'^\s*(\d+) (\w+)$', counts.read_text(), re.M)}
        # Waiting depends on how the threads were scheduled.
        waits = {'futex', 'sched_yield', 'total'}
        if not calls:
            raise RuntimeError('strace wrote no counts')
        sample.update(calls=calls, syscalls=sum(n for name, n in calls.items() if name not in waits))
        counts.unlink()
    elif measure.startswith('instructions'):
        sample[measure] = int(re.search(r'^summary: (\d+)', counts.read_text(), re.M).group(1))
        counts.unlink()
    else:
        peak, faults, read, written, user, system = map(int, usage.read_text().split())
        sample.update(rss_kib=peak, faults=faults, read_bytes=read, written_bytes=written, cpu_ms=(user + system) / 1000)
    return sample


def states(workload: Path, record: dict, args) -> list[tuple[str, str, dict | None]]:
    """The links to make, in order: (mode, state, edit)."""
    wanted = args.steps.split(',')
    result = [('full', s, None) for s in ('cold', 'over') if s in wanted]
    for mode in args.modes.split(','):
        if mode == 'incremental' and record.get('incremental', ['--incremental']) is None:
            continue
        # Each state follows from the ones before it, so those run regardless.
        last = max((i for i, s in enumerate(('first', 'second', 'null', 'edits')) if s in wanted), default=-1)
        result += [(mode, s, None) for s in ('first', 'second', 'null')[:last + 1]]
        if 'edits' in wanted:
            result += [(mode, step['name'], step) for step in edits(workload)]
    return result


def run_workload(workload: Path, args, measure: str, scratch: Path) -> dict:
    record = json.loads((workload / 'workload.json').read_text())
    root = scratch / f'{workload.name}.{measure}'
    shutil.rmtree(root, ignore_errors=True)
    linkers = {'base': args.base, 'cand': args.new}
    if measure == 'wall':
        linkers[CONTROL] = args.base
    arms = {name: Arm(root, name, linker, workload, record) for name, linker in linkers.items()}
    plan = states(workload, record, args)
    samples = {f'{mode}/{state}': {name: [] for name in arms} for mode, state, _ in plan}
    rounds = {'wall': args.rounds, 'resources': args.resource_rounds}.get(measure, 1)
    # The first timed round only warms the page cache.
    for index in range(-1 if measure == 'wall' else 0, rounds):
        for arm in arms.values():
            with arm:
                arm.restore()
        for position, (mode, state, step) in enumerate(plan):
            names = list(arms)
            shift = (index + position) % len(names)
            order = names[shift:] + names[:shift]
            if (index // len(names)) % 2:
                order.reverse()
            for name in order:
                extra = record.get('incremental', ['--incremental']) if mode == 'incremental' else []
                with arms[name] as arm:
                    if state in ('cold', 'first'):
                        arm.reset()
                        arm.restore()
                    if step is not None:
                        arm.apply(step)
                    sample = link(arm, measure, extra, mode != 'full', root)
                if index >= 0:
                    samples[f'{mode}/{state}'][name].append(sample)
    shutil.rmtree(root)
    with print_lock:
        print(f'{workload.name}: {measure} done', file=sys.stderr, flush=True)
    return {'workload': workload.name, 'measure': measure, 'samples': samples}


def run(args):
    if args.base.read_bytes() == args.new.read_bytes() and not args.same:
        sys.exit('both builds are the same file (pass --same to measure the noise)')
    scratch = args.scratch or Path(args.result).resolve().parent / 'bench-compare-scratch'
    scratch.mkdir(parents=True, exist_ok=True)
    workloads = [w.resolve() for w in args.workloads]
    report = {'base': sha256(args.base), 'new': sha256(args.new), 'load_start': os.getloadavg(), 'cases': []}
    failed = []

    def guarded(workload, measure):
        try:
            return run_workload(workload, args, measure, scratch)
        except Exception as error:  # one workload must not lose the others' results
            failed.append(f'{workload.name} ({measure}): {error}')
            return None

    for measure in args.measure.split(','):
        # Only instruction counts stand other work on the host.
        with ThreadPoolExecutor(1 if measure in ('wall', 'resources') else args.jobs) as pool:
            for case in pool.map(lambda w: guarded(w, measure), workloads):
                if case:
                    report['cases'].append(case)
                    args.result.write_text(json.dumps(report) + '\n')
    shutil.rmtree(scratch, ignore_errors=True)
    report['load_end'] = os.getloadavg()
    args.result.write_text(json.dumps(report) + '\n')
    show([args.result], args.threshold)
    if failed:
        sys.exit('failed:\n' + '\n'.join(failed))


# --- Reporting -------------------------------------------------------------

def kind(text: str) -> str:
    if 'null-link' in text:
        return 'null'
    if re.search(r'declined|cold execution|full link', text):
        return 'full'
    return 'patched' if re.search(r'patch-|replace-|re-place:', text) else 'full'


def show(paths: list[Path], threshold: float):
    ratios, routes, differing = {}, [], []
    cases = [case for path in paths for case in json.loads(Path(path).read_text())['cases']]
    counted = sorted({c['measure'] for c in cases if c['measure'].startswith('instructions')})
    columns = [*counted, 'syscalls', 'faults', 'read_bytes', 'written_bytes', 'rss_kib', 'cpu_ms', 'wall',
               'output_bytes', 'pdb_bytes', 'cache_bytes']
    for case in cases:
        for state, arms in case['samples'].items():
            base, new = arms['base'], arms['cand']
            row = ratios.setdefault((case['workload'], state), {})
            if case['measure'] == 'wall':
                a, b = ([s['wall_ms'] for s in arm] for arm in (base, new))
                ratio, low, high = bench_stats.paired_ratio(a, b)
                noise = [s['wall_ms'] for s in arms[CONTROL]]
                _, control_low, control_high = bench_stats.paired_ratio(a, noise)
                row['wall'] = (ratio, low, high, max(control_high, 1 / control_low, 1.01))
                continue
            for key in columns:
                if key in base[0] and key in new[0]:
                    a, b = (statistics.median(s[key] for s in arm) for arm in (base, new))
                    row[key] = (b / a if a else (1.0 if not b else math.inf), a)
            before, after = base[0]['route'], new[0]['route']
            if base[0]['sha256'] != new[0]['sha256']:
                differing.append(f'{case["workload"]} {state}')
            if before != after:
                routes.append(f'{case["workload"]} {state} ({case["measure"]}): {before} -> {after}: '
                              f'{new[0]["outcome"][-300:]}')
    columns = [c for c in columns if any(c in row for row in ratios.values())]
    print(f'{"workload":34} {"state":24}' + ''.join(f'{c.split("_")[0][:13]:>14}' for c in columns))
    for (workload, state), row in ratios.items():
        cells, marked = [], False
        for column in columns:
            if column not in row:
                cells.append(f'{"":>14}')
                continue
            change = (row[column][0] - 1) * 100
            text = f'{change:+.2f}%'
            clear = abs(change) >= max(threshold, 0.01)
            if column == 'wall':
                clear = row[column][1] > row[column][3] or row[column][2] < 1 / row[column][3]
            # CPU time is too noisy to select a row by itself.
            marked |= clear and column != 'cpu_ms'
            cells.append(f'{text + ("*" if clear else " "):>14}')
        if marked or threshold <= 0:
            print(f'{workload:34} {state:24}' + ''.join(cells))
    states_seen = sorted({state for _, state in ratios})
    print('\ngeometric means over workloads')
    for state in states_seen:
        rows = [row for (_, s), row in ratios.items() if s == state]
        cells = []
        for column in columns:
            logs = [math.log(row[column][0]) for row in rows if column in row and 0 < row[column][0] < math.inf]
            cells.append(f'{(math.exp(statistics.fmean(logs)) - 1) * 100:+.2f}%' if logs else '')
        print(f'{"":34} {state:24}' + ''.join(f'{c + " ":>14}' for c in cells))
    if differing:
        print(f'\n{len(set(differing))} links whose outputs differ: ' + ', '.join(sorted(set(differing))[:40]))
    if routes:
        print('\nlinks that took another route:\n  ' + '\n  '.join(routes))


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = p.add_subparsers(dest='action', required=True)
    g = commands.add_parser('gen', help='compile the generated programs')
    g.add_argument('root', type=Path)
    g.add_argument('--only', nargs='+', help='workloads, or targets: ' + ', '.join(TARGETS))
    g.add_argument('--clang', default='clang')
    r = commands.add_parser('run', help='link every workload with both builds')
    r.add_argument('workloads', type=Path, nargs='+')
    r.add_argument('--base', type=Path, required=True)
    r.add_argument('--new', type=Path, required=True)
    r.add_argument('--result', type=Path, required=True)
    r.add_argument('--scratch', type=Path, help='where to link (default: beside the result, on a disk)')
    r.add_argument('--measure', default=','.join(MEASURES))
    r.add_argument('--modes', default=','.join(MODES))
    r.add_argument('--steps', default=','.join(STATES))
    r.add_argument('--rounds', type=int, default=15)
    r.add_argument('--resource-rounds', type=int, default=3)
    r.add_argument('--jobs', type=int, default=1, help='workloads counted at once (not wall or resources)')
    r.add_argument('--threshold', type=float, default=1.0, help='show rows that moved by this percentage')
    r.add_argument('--same', action='store_true', help='allow identical builds, to measure the noise')
    s = commands.add_parser('report', help='print recorded results')
    s.add_argument('results', type=Path, nargs='+')
    s.add_argument('--threshold', type=float, default=1.0)
    args = p.parse_args()
    if args.action == 'gen':
        generate(args.root, args.only, args.clang)
    elif args.action == 'run':
        for path in (args.base, args.new):
            if not path.is_file():
                p.error(f'{path} is not a file')
        args.result = args.result.resolve()
        run(args)
    else:
        show(args.results, args.threshold)


if __name__ == '__main__':
    main()
