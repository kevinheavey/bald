#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Compare two Bald builds over every kind of link: time, instructions, memory and sizes.

    scripts/bench-compare.py gen ROOT [--only NAME ...]
    scripts/bench-compare.py run --base OLD --new NEW --result R.json WORKLOAD ...
        [--measure wall,resources,syscalls,instructions,instructions4]
        [--rounds 15] [--jobs 1]
        [--modes default,incremental] [--steps cold,over,first,second,null,edits]
    scripts/bench-compare.py report R.json ... [--threshold 1.0]
    scripts/bench-compare.py versions [--old c54505df23] [--new main]
        [--threads N] [--rounds 15] [--size 1.0] [--only NAME ...]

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

`versions` needs nothing prepared: it builds two commits (or takes binaries by
`--old-binary` and `--new-binary`), generates four PE and MinGW workloads and
prints one table of the time and peak memory of their full links. See
`scripts/bench-compare.py versions --help`.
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
import signal
import statistics
import struct
import subprocess
import sys
import tempfile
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
#include <time.h>
#include <unistd.h>
#ifdef __APPLE__
#define RSS_UNIT 1024 /* ru_maxrss is in bytes there, else in KiB */
#else
#define RSS_UNIT 1
#endif
int main(int argc, char **argv) {
    struct timespec start, end;
    clock_gettime(CLOCK_MONOTONIC, &start);
    pid_t child = fork(); siginfo_t info;
    if (child == 0) { execv(argv[2], argv + 2); _exit(127); }
    int status; struct rusage u;
    /* The I/O counters are readable until the child is reaped. */
    if (child < 0 || waitid(P_PID, child, &info, WEXITED | WNOWAIT)) return 125;
    clock_gettime(CLOCK_MONOTONIC, &end);
    char path[64]; long read_bytes = -1, written = -1;
    snprintf(path, sizeof path, "/proc/%d/io", (int)child);
    FILE *io = fopen(path, "r");
    if (io) { if (fscanf(io, "rchar: %ld wchar: %ld", &read_bytes, &written) != 2) read_bytes = -1; fclose(io); }
    if (wait4(child, &status, 0, &u) != child) return 125;
    FILE *out = fopen(argv[1], "w");
    if (!out) return 125;
    fprintf(out, "%ld %ld %ld %ld %ld %ld %ld", (long)u.ru_maxrss / RSS_UNIT, u.ru_minflt + u.ru_majflt, read_bytes, written, u.ru_utime.tv_sec * 1000000L + u.ru_utime.tv_usec,
            u.ru_stime.tv_sec * 1000000L + u.ru_stime.tv_usec,
            (end.tv_sec - start.tv_sec) * 1000000000L + end.tv_nsec - start.tv_nsec);
    fclose(out);
    return WIFEXITED(status) ? WEXITSTATUS(status) : 128 + WTERMSIG(status);
}
'''


def launcher(scratch: Path, clang: str = 'clang') -> Path:
    path = scratch / 'launcher'
    if not path.exists():
        subprocess.run([clang, '-O1', '-x', 'c', '-', '-o', path], input=LAUNCHER, text=True, check=True)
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
        peak, faults, read, written, user, system, _ = map(int, usage.read_text().split())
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


# --- Two versions, from nothing --------------------------------------------

VERSIONS = """Compare the full PE and MinGW links of two versions of Bald on this machine.

    scripts/bench-compare.py versions

builds commits c54505df23 and main, generates the workloads with Clang, links
each with both in turn and prints one table: median and best time, and peak
memory. Needs git, cargo and clang (any with the x86-64 target, Apple's too).

    pe-objects        300 objects with CodeView, linked with /debug
    mingw-objects     300 objects with DWARF
    pe-large          23 objects of 8 MB, almost all of it type records
    pe-symbols        one object with 300,000 external symbols
    pe-symbols-alone  the same object in a link without an archive

All but the last also link an archive, as real links do, and take its only
member. With an archive Bald makes one table of all names and uses it to the
end. Without one it numbers the names later, while it lays out the sections:
the last workload shows what that costs. Few real links are like it.

`--size` scales the numbers of objects and symbols.

The commits are built from a clone in the work directory (a temporary one, or
in `--work`) that borrows this repository's objects: the checkout, its `.git`,
its target directory and its caches are only read. Cargo's own registry is
used as always. Both are built by `scripts/build-release.sh`, with the profile
that users get but no debug information, in one target directory, so the
second build is shorter.
It asks for 10 GB of free disk before it starts (2 of them for the workloads),
and removes everything at the end unless `--keep` is given.

Time and memory are of the same process: links run with `--no-fork`, so no
worker process hides memory or finishes work after the time is taken. The time
is until that process has ended, including the release of its memory, which a
normal link does after it reports to the build. Relink caches are off, every
output is new, and one round before the first timed one warms the files up.
The order of the two versions changes from round to round.

A time is marked with `*` where the 95% interval of its change leaves out
zero. Other work on the machine can still cause that: look at the load.
"""


BUILD_GB = 8  # room for the target directory; with ci-test it took 2
VERSION_WORKLOADS = ('pe-objects', 'mingw-objects', 'pe-large', 'pe-symbols', 'pe-symbols-alone')
# What the archives' member defines, and assembly that refers to it.
MEMBER = 'int in_the_archive(void) { return 1; }\n'
MEMBER_SYMBOL = 'in_the_archive'
MEMBER_REFERENCE = f'.data\n.quad {MEMBER_SYMBOL}\n'


def many_types(unit: int, types: int) -> str:
    """A C unit of `types` structures; other units have every fourth too."""
    lines = []
    for index in range(types):
        name = f'shared_{index}' if index % 4 == 0 else f'{unit}_{index}'
        tag = f'struct Type_with_a_long_name_{name}'
        lines.append(f'{tag} {{ int first_member_{name}; {tag} *next_member_{name}; '
                     f'double value_member_{name}[{index % 50 + 1}]; char *text_member_{name}; '
                     f'long long tail_member_{name}; }};\n{tag} *var_{unit}_{index};')
    lines.append(f'int unit{unit}(int x) {{ return x + {unit}; }}')
    if unit == 0:
        lines.append('int entry(void) { return unit0(1); }')
    return '\n'.join(lines) + '\n'


def many_symbols(symbols: int) -> str:
    """Assembly that defines `symbols` external names in one section."""
    lines = ['.text', '.globl entry', 'entry:', 'ret']
    for index in range(symbols):
        name = f'a_name_as_long_as_those_that_a_cxx_compiler_writes_{index:07}'
        lines.append(f'.globl {name}\n{name}:\n.byte 0')
    return '\n'.join(lines) + '\n'


def archive(member: bytes, symbol: str, microsoft: bool) -> bytes:
    """An archive of one object that defines `symbol`, with its index.

    Apple's Clang comes without `llvm-ar`. GNU and Microsoft archives start
    with the same index; Microsoft's have a second one, sorted by name.
    """
    def entry(name: str, data: bytes) -> bytes:
        return f'{name:16}{0:<12}{0:<6}{0:<6}{644:<8}{len(data):<10}`\n'.encode() + data + b'\n' * (len(data) % 2)

    name = symbol.encode() + b'\0'

    def indexes(offset: int) -> bytes:
        first = entry('/', struct.pack('>II', 1, offset) + name)
        # The members' offsets, then the number of the member of each symbol.
        return first + (entry('/', struct.pack('<IIIH', 1, offset, 1, 1) + name) if microsoft else b'')

    magic = b'!<arch>\n'
    return magic + indexes(len(magic) + len(indexes(0))) + entry('member.o/', member)


def version_workloads(root: Path, clang: str, size: float, only: list[str] | None) -> list[Path]:
    """Generate the workloads of `versions`, and return their directories."""
    pe, mingw = TARGETS['pe-msvc'], TARGETS['mingw']
    objects, functions = max(2, round(300 * size)), 40
    programs = [source(unit, objects, functions, None) for unit in range(objects)]
    cxx = ['-x', 'c++', '-std=c++17', '-O1', '-ffreestanding', '-fno-rtti', '-ffunction-sections', '-fdata-sections']
    link_pe = [*pe['link'], '/debug', '/out:{output}']
    symbols = many_symbols(max(1, round(300_000 * size)))
    plans = {
        'pe-objects': (pe, link_pe, [*cxx, *pe['flags'], '-g'], programs),
        'mingw-objects': (mingw, [*mingw['link'], '-o', '{output}'], [*cxx, '-g'], programs),
        'pe-large': (pe, link_pe, ['-x', 'c', '-g', '-gcodeview'],
                     [many_types(unit, 20_000) for unit in range(max(1, round(23 * size)))]),
        'pe-symbols': (pe, link_pe, ['-x', 'assembler'], [symbols]),
        'pe-symbols-alone': (pe, link_pe, ['-x', 'assembler'], [symbols]),
    }
    chosen, jobs, archives = [], [], []
    for name, (target, link_arguments, flags, texts) in plans.items():
        if only and name not in only:
            continue
        workload = root / name
        (workload / 'inputs').mkdir(parents=True)
        inputs = [f'inputs/unit{unit}.o' for unit in range(len(texts))]
        arguments = [*link_arguments, *inputs]
        compiler = [clang, f'--target={target["triple"]}']
        if name != 'pe-symbols-alone':
            library = 'inputs/library.lib' if target is pe else 'inputs/liblibrary.a'
            arguments.append(library)
            member = workload / 'member.o'
            jobs.append(([*compiler, '-x', 'c', '-c', '-', '-o', str(member)], MEMBER))
            archives.append((member, workload / library, target is pe))
            reference = MEMBER_REFERENCE if 'assembler' in flags else f'__asm__({json.dumps(MEMBER_REFERENCE)});\n'
            texts = [texts[0] + reference, *texts[1:]]
        record = {'program': target['program'], 'output': target['output'], 'arguments': arguments}
        (workload / 'workload.json').write_text(json.dumps(record))
        chosen.append(workload)
        for text, path in zip(texts, inputs):
            jobs.append(([*compiler, *flags, '-c', '-', '-o', str(workload / path)], text))

    def compile_job(job):
        done = subprocess.run(job[0], input=job[1], text=True, capture_output=True)
        if done.returncode:
            raise SystemExit(f'{" ".join(job[0])}\n{done.stderr[-3000:]}')

    with ThreadPoolExecutor(os.cpu_count()) as pool:
        list(pool.map(compile_job, jobs))
    for member, path, microsoft in archives:
        path.write_bytes(archive(member.read_bytes(), MEMBER_SYMBOL, microsoft))
        member.unlink()
    return chosen


def build_version(repository: Path, work: Path, commit: str, profile: str, target: Path) -> Path:
    """Build `commit` in a clone in `work`, and return a copy of its binary."""
    clone = work / 'clone'
    git = ['git', '-C', str(clone), '-c', 'advice.detachedHead=false']
    if not clone.exists():
        subprocess.run(['git', 'clone', '--quiet', '--shared', '--no-checkout', str(repository), str(clone)], check=True)
    subprocess.run([*git, 'checkout', '--quiet', '--force', '--detach', commit], check=True)
    # As the script's releases are built: no settings of this shell's.
    environment = {name: value for name, value in bench_env.controlled_environment().items()
                   if not name.startswith(('CARGO_BUILD_', 'CARGO_PROFILE_', 'BALD_', 'RUSTFLAGS', 'RUSTC_'))}
    environment.pop('CARGO_ENCODED_RUSTFLAGS', None)
    environment.pop('CARGO_TARGET_DIR', None)
    command = (['scripts/build-release.sh'] if profile == 'release' else
               ['cargo', 'build', '--locked', '--profile', profile])
    # Neither changes the code, and they are most of what a build writes.
    for setting in ('debug=0', 'incremental=false'):
        command += ['--config', f'profile.{profile}.{setting}']
    command += ['-p', 'bald', '--bin', 'bald', '--message-format=json-render-diagnostics']
    print(f'building {commit[:10]} ({profile})', file=sys.stderr, flush=True)
    done = subprocess.run(command, cwd=clone, env=environment, stdout=subprocess.PIPE, text=True)
    if done.returncode:
        raise SystemExit(f'cannot build {commit}')
    messages = [json.loads(line) for line in done.stdout.splitlines() if line.startswith('{')]
    built = [m['executable'] for m in messages if m.get('executable') and m['target']['name'] == 'bald']
    if not built:
        raise SystemExit(f'cargo names no binary of {commit}')
    shutil.copy2(built[-1], target)
    return target


def cold_link(arm: Arm, scratch: Path, threads: int | None, clang: str) -> dict:
    arm.reset()
    environment = bench_env.thread_environment(arm.environment(False), threads)
    usage = scratch / 'usage'
    with open(scratch / 'stderr', 'w+') as errors:
        child = subprocess.run([launcher(scratch, clang), usage, *arm.command(['--no-fork'])], cwd=arm.directory,
                               env=environment, stdin=subprocess.DEVNULL, stdout=errors, stderr=errors)
        errors.seek(0)
        if child.returncode:
            raise SystemExit(f'{arm.workload.name}: exit {child.returncode}: {errors.read()[-3000:]}')
    peak, *_, elapsed = map(int, usage.read_text().split())
    outputs = [path for path in (arm.output, arm.output.with_suffix('.pdb')) if path.is_file()]
    return {'ms': elapsed / 1e6, 'mb': peak / 1024, 'hashes': [sha256(path) for path in outputs]}


def compare_versions(args):
    repository = Path(__file__).resolve().parent.parent
    build = not (args.old_binary and args.new_binary)
    missing = [tool for tool in [args.clang, *(['git', 'cargo'] if build else [])] if not shutil.which(tool)]
    if missing:
        raise SystemExit(f'not found: {", ".join(missing)}. This needs Clang for the workloads'
                         + (', and git and cargo to build Bald.' if build else '.'))
    names = {}
    for name in ('old', 'new'):
        if binary := getattr(args, f'{name}_binary'):
            names[name] = str(binary)
            if not binary.is_file():
                raise SystemExit(f'{binary} is not a file')
            continue
        commit = getattr(args, name)
        for spelling in (commit, f'origin/{commit}'):
            found = subprocess.run(['git', '-C', str(repository), 'rev-parse', '--verify', '--quiet', f'{spelling}^{{commit}}'],
                                   capture_output=True, text=True)
            if not found.returncode:
                break
        else:
            raise SystemExit(f'no commit {commit} in {repository}: git fetch it first')
        names[name] = found.stdout.strip()
    if args.work:
        args.work.mkdir(parents=True, exist_ok=True)
    space = shutil.disk_usage(args.work or tempfile.gettempdir())
    needed = (BUILD_GB if build else 0) + max(1, 2 * args.size)
    if space.free < needed * 1e9:
        raise SystemExit(f'{args.work or tempfile.gettempdir()} has {space.free / 1e9:.0f} GB free, and this needs '
                         f'about {needed:.0f}: name another directory with --work')
    work = Path(tempfile.mkdtemp(prefix='bald-versions-', dir=args.work)).resolve()
    # So that `kill` cleans up as Ctrl-C does.
    signal.signal(signal.SIGTERM, lambda *_: sys.exit(143))
    try:
        binaries = {}
        for name, version in names.items():
            binaries[name] = getattr(args, f'{name}_binary') or build_version(
                repository, work, version, args.profile, work / f'bald-{name}')
        print('compiling the workloads', file=sys.stderr, flush=True)
        workloads = version_workloads(work / 'workloads', args.clang, args.size, args.only)
        load = os.getloadavg()[0]
        rows = []
        for workload in workloads:
            print(f'linking {workload.name}', file=sys.stderr, flush=True)
            record = json.loads((workload / 'workload.json').read_text())
            scratch = work / 'scratch' / workload.name
            arms = {name: Arm(scratch, name, binary, workload, record) for name, binary in binaries.items()}
            samples = {name: [] for name in arms}
            orders = ['AB', *bench_stats.balanced_pair_orders(args.rounds, workload.name)]
            for index, order in enumerate(orders):
                for name in ('old', 'new') if order == 'AB' else ('new', 'old'):
                    with arms[name] as arm:
                        sample = cold_link(arm, scratch, args.threads, args.clang)
                    if index:
                        samples[name].append(sample)
            shutil.rmtree(scratch)
            rows.append((workload.name, samples))
        print_versions(names, rows, args, load)
    finally:
        if args.keep:
            print(f'kept {work}', file=sys.stderr)
        else:
            shutil.rmtree(work, ignore_errors=True)


def print_versions(names: dict, rows: list, args, load: float):
    cores = len(os.sched_getaffinity(0)) if hasattr(os, 'sched_getaffinity') else os.cpu_count()
    print(f'\nold: {names["old"]}\nnew: {names["new"]}')
    print(f'{os.uname().sysname} {os.uname().machine}, {cores} cores, '
          f'{args.threads or "default"} threads, {args.rounds} rounds, size {args.size:g}, '
          f'load {load:.1f} before and {os.getloadavg()[0]:.1f} after')

    def cell(old: float, new: float, mark: str = '') -> str:
        return f'{old:8.1f} -> {new:8.1f} {100 * (new / old - 1):+6.1f}%{mark or " "}'

    print(f'\n{"full link":16} {"median ms":>29} {"best ms":>29} {"peak memory, MB":>29}  outputs')
    for name, samples in rows:
        (old_ms, new_ms), (old_mb, new_mb) = ([[s[key] for s in samples[arm]] for arm in ('old', 'new')]
                                              for key in ('ms', 'mb'))
        _, low, high = bench_stats.paired_ratio(old_ms, new_ms)
        same = {tuple(s['hashes']) for arm in samples.values() for s in arm}
        print(f'{name:16} {cell(statistics.median(old_ms), statistics.median(new_ms), "*" if low > 1 or high < 1 else "")}'
              f' {cell(min(old_ms), min(new_ms))} {cell(statistics.median(old_mb), statistics.median(new_mb))}'
              f'  {"same" if len(same) == 1 else "differ"}')
    print('\n* the 95% interval of the change leaves out zero')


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
    v = commands.add_parser('versions', help='build two commits and compare their PE and MinGW links',
                            description=VERSIONS, formatter_class=argparse.RawDescriptionHelpFormatter)
    v.add_argument('--old', default='c54505df23', help='commit (default: %(default)s)')
    v.add_argument('--new', default='main', help='commit (default: %(default)s)')
    v.add_argument('--old-binary', type=Path, help='a built Bald, instead of --old')
    v.add_argument('--new-binary', type=Path, help='a built Bald, instead of --new')
    v.add_argument('--profile', default='release', help="Cargo's profile for both (default: %(default)s, by scripts/build-release.sh)")
    v.add_argument('--threads', type=int, help="threads of each link (default: Bald's own choice)")
    v.add_argument('--rounds', type=int, default=15, help='timed links of each version (default: %(default)s)')
    v.add_argument('--size', type=float, default=1.0, help='scale of the workloads (default: %(default)s)')
    v.add_argument('--only', nargs='+', choices=VERSION_WORKLOADS, help='some of the workloads')
    v.add_argument('--work', type=Path, help='where to make the work directory (default: the temporary directory)')
    v.add_argument('--keep', action='store_true', help='keep the work directory')
    v.add_argument('--clang', default='clang')
    args = p.parse_args()
    if args.action == 'versions':
        if args.rounds < 1 or args.size <= 0:
            p.error('--rounds and --size must be positive')
        compare_versions(args)
    elif args.action == 'gen':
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
