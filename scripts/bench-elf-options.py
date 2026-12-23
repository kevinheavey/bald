#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Time the ELF links that the main suites leave out: single options, partial
links (`-r`) and GNU mode.

The Mold README suite and the scorecard time one ordinary link of each
program. An option that runs on one thread, or a mode whose slow path nobody
takes there, can cost several times the whole link without either showing it:
`-r` took nine times as long as the full link before this script existed, and
`--build-id=sha256` twice as long.

Each case is one link with one thing changed, timed for every arm in balanced
order beside that arm's own plain link. The report gives, for each case:

  - what the change costs over the same arm's plain link (for a partial link,
    its plain `-r`);
  - whether a rival that accepts the option is faster;
  - with a second `--bald`, how it compares with the first, and whether both
    wrote the same bytes.

  scripts/bench-elf-options.py --inputs ~/reference/mold-readme/bench \\
      --bald base=OLD --bald new=NEW --rival mold=MOLD --json R.json

`--inputs` holds a directory for each workload with its response file `rsp`
(see bench-large-cpp.py). Give an ext4 directory with room for the largest
output as `--output-root`; Bald and Mold behave differently on tmpfs. `--only`
takes a regular expression over case names, for a quick look at one area.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import sys
import time

import bench_env
import bench_host
import bench_stats

# One change each. Add an option here when it gets, or could use, work of its
# own; that is what keeps it from getting slow unseen.
OPTIONS = [
    '--build-id=sha1', '--build-id=sha256', '--build-id=md5',
    '-Map={dir}/link.map', '--cref', '-Map={dir}/link.map --cref',
    '--separate-debug-file', '--gdb-index', '--separate-debug-file --gdb-index',
    '--compress-debug-sections=zlib', '--compress-debug-sections=zstd',
    '--strip-debug', '--strip-all', '--discard-all', '--discard-locals',
    '--retain-symbols-file={dir}/keep', '--emit-relocs',
    '--gc-sections', '--gc-sections --print-gc-sections', '--icf=all', '--icf=safe',
    '--icf=all --print-icf-sections', '-O2', '--sort-section=name', '--sort-section=alignment',
    '--shuffle-sections', '--symbol-ordering-file={dir}/keep', '--unique',
    '--pack-dyn-relocs=relr', '--hash-style=both', '--export-dynamic', '--warn-common',
    '-y main', '--dependency-file={dir}/link.d',
    '--version-script={dir}/version', '--dynamic-list={dir}/dynamic', '--exclude-libs=ALL', '-Bsymbolic',
    '-Bsymbolic-functions', '--wrap=bench_unused', '--defsym=bench_alias=main', '--trace', '--print-dependencies',
    '--reproduce={dir}/repro.tar', '--repro', '-z pack-relative-relocs', '-z rewrite-endbr', '-z separate-code',
    '-z separate-loadable-segments', '-z nosectionheader', '--no-eh-frame-hdr', '--reverse-sections',
    '--package-metadata={{}}', '--allow-multiple-definition', '--noinhibit-exec', '--stats',
    '--threads=1', '--threads=2', '--threads=4', '--threads=8',
]
PARTIAL = [
    '', '--strip-debug', '-x', '--gc-sections -u main', '--unique', '-z unique-symbol',
    '--force-group-allocation', '--compress-debug-sections=zstd', '--build-id=sha256',
]
MODES = {'lld': [], 'gnu': ['--flavor', 'ld.bfd']}
DEFAULT_WORKLOADS = ['clang-release', 'godot-debug']
# Below this a difference is the host's.
MARGIN = 0.03
# An option costing more than this share of the plain link, and this many
# milliseconds, is listed for a look.
COSTLY = (0.25, 25.0)


def named(value: str) -> tuple[str, str]:
    name, _, path = value.partition('=')
    if not name or not path:
        raise argparse.ArgumentTypeError('expected NAME=PATH')
    return name, str(Path(path).expanduser().resolve())


def partial_inputs(workload: Path) -> list[str]:
    """The link's own objects and archives. The C runtime's startup files and
    the system libraries are not what a partial link is given."""
    tokens = (workload / 'rsp').read_text().split()
    return [
        token for token in tokens
        if token.endswith(('.o', '.a')) and not token.startswith('-')
        and 'crt' not in Path(token).name and (workload / token).exists()
    ]


def digest(directory: Path) -> str:
    """The bytes of the output and of any file beside it."""
    total = hashlib.blake2b(digest_size=12)
    for path in sorted(directory.glob('out*')):
        with path.open('rb') as file:
            total.update(path.name.encode() + hashlib.file_digest(file, 'blake2b').digest())
    return total.hexdigest()


class Runner:
    def __init__(self, scratch: Path, settle: float, busy: float):
        self.scratch, self.settle, self.busy = scratch, settle, busy
        self.environment = bench_env.cold_link_environment()

    def clear(self) -> None:
        for path in self.scratch.glob('out*'):
            path.unlink()

    def link(self, command: list[str], cwd: Path) -> float | str:
        """Milliseconds, or the first line of why it failed. Leaves the output."""
        self.clear()
        time.sleep(self.settle)
        bench_host.assert_quiet_host(limit=self.busy, timeout=120)
        start = time.perf_counter()
        done = subprocess.run(
            command + ['-o', str(self.scratch / 'out')], cwd=cwd, env=self.environment,
            stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
        )
        elapsed = (time.perf_counter() - start) * 1000
        if done.returncode:
            lines = done.stderr.decode(errors='replace').strip().splitlines() or ['no message']
            return lines[0][:160]
        return elapsed


def measure(runner: Runner, cwd: Path, name: str, commands: dict[str, list[str]], rounds: int,
            compare: list[str]) -> dict:
    """Time each arm that accepts the link; the first, untimed one is a warm-up."""
    failed, digests = {}, {}
    for arm, command in commands.items():
        result = runner.link(command, cwd)
        if isinstance(result, str):
            failed[arm] = result
        elif arm in compare:
            digests[arm] = digest(runner.scratch)
    arms = [arm for arm in commands if arm not in failed]
    samples: dict[str, list[float]] = {arm: [] for arm in arms}
    # An option may leave one arm that accepts it.
    orders = bench_stats.balanced_arm_orders(arms, rounds, name) if len(arms) > 1 else [tuple(arms)] * rounds
    for order in orders:
        for arm in order:
            result = runner.link(commands[arm], cwd)
            if isinstance(result, str):
                raise SystemExit(f'{name}: {arm} failed after it had linked: {result}')
            samples[arm].append(result)
    runner.clear()
    return {'case': name, 'samples': samples, 'failed': failed, 'digests': digests,
            'medians': {arm: statistics.median(values) for arm, values in samples.items()}}


def cases(options: list[str], partial: list[str]):
    """(kind, option, name) with the plain link of each kind first."""
    for option in ['', *options]:
        yield 'link', option, option or '(plain)'
    for option in partial:
        yield 'partial', option, f'-r {option}'.strip()


def findings(rows: list[dict], balds: list[str], rivals: list[str]) -> list[str]:
    notes = []
    # A partial link's options are measured against a plain partial link.
    plain = {(row['workload'], row['case']): row['medians'] for row in rows if row['case'] in ('(plain)', '-r')}
    for row in rows:
        label, medians = f"{row['workload']} {row['case']}", row['medians']
        rival = min((medians[arm], arm) for arm in rivals if arm in medians) if any(
            arm in medians for arm in rivals) else None
        for mode in MODES:
            arms = [f'{bald}:{mode}' for bald in balds]
            latest = arms[-1]
            if latest not in medians:
                continue
            mine = medians[latest]
            if rival and mine > rival[0] * (1 + MARGIN):
                notes.append(f'LOSS   {label} [{mode}]: {mine:.0f} ms, {rival[1]} {rival[0]:.0f} ms')
            partial = row['case'].startswith('-r ')
            base = plain.get((row['workload'], '-r' if partial else '(plain)'), {}).get(latest)
            if base and row['case'] != '-r' and '--threads' not in row['case']:
                cost = mine - base
                if cost > base * COSTLY[0] and cost > COSTLY[1]:
                    notes.append(f'COSTLY {label} [{mode}]: {cost:+.0f} ms on a {base:.0f} ms link')
            if len(arms) > 1 and arms[0] in medians:
                ratio, low, high = bench_stats.paired_ratio(
                    row['samples'][arms[0]], row['samples'][latest], key=label)
                if low > 1 + MARGIN:
                    notes.append(f'SLOWER {label} [{mode}]: {ratio:.3f} of {balds[0]} ({low:.3f}-{high:.3f})')
                if row['digests'].get(arms[0]) != row['digests'].get(latest):
                    notes.append(f'BYTES  {label} [{mode}]: {balds[0]} and {balds[-1]} wrote different files')
            elif len(arms) > 1:
                notes.append(f'FIXED  {label} [{mode}]: only {balds[-1]} links it')
        for mode in MODES if len(balds) > 1 else ():
            if f'{balds[0]}:{mode}' in medians and f'{balds[-1]}:{mode}' in row['failed']:
                notes.append(f"BROKEN {label} [{mode}]: {row['failed'][f'{balds[-1]}:{mode}']}")
    order = ['BROKEN', 'BYTES', 'SLOWER', 'LOSS', 'COSTLY', 'FIXED']
    return sorted(notes, key=lambda note: order.index(note.split()[0]))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--inputs', type=Path, required=True)
    parser.add_argument('--bald', type=named, action='append', required=True, metavar='NAME=PATH',
                        help='once, or twice to compare a candidate (second) with a base (first)')
    parser.add_argument('--rival', type=named, action='append', default=[], metavar='NAME=PATH')
    parser.add_argument('--workload', action='append', help=f'default: {" ".join(DEFAULT_WORKLOADS)}')
    parser.add_argument('--mode', choices=MODES, action='append', help='default: both')
    parser.add_argument('--only', help='regular expression over case names; the plain links always run')
    parser.add_argument('--rounds', type=int, default=5)
    parser.add_argument('--settle', type=float, default=0.3, help='seconds before each link')
    parser.add_argument('--busy', type=float, default=1.0, help='CPUs other processes may keep busy')
    parser.add_argument('--output-root', type=Path, default=Path.home() / '.cache/bald-bench-options')
    parser.add_argument('--json', type=Path)
    parser.add_argument('--strict', action='store_true', help='fail on BROKEN, BYTES, SLOWER or LOSS')
    args = parser.parse_args()
    if len(args.bald) > 2:
        parser.error('give --bald once or twice')
    balds, rivals = [name for name, _ in args.bald], [name for name, _ in args.rival]
    if len({*balds, *rivals}) != len(balds) + len(rivals):
        parser.error('arm names must differ')
    wanted = re.compile(args.only) if args.only else None
    modes = {mode: MODES[mode] for mode in args.mode or MODES}

    scratch = args.output_root / 'scratch'
    shutil.rmtree(scratch, ignore_errors=True)
    scratch.mkdir(parents=True)
    (scratch / 'keep').write_text('main\n_start\n')
    (scratch / 'version').write_text('{ global: main; _Z*; local: *; };\n')
    (scratch / 'dynamic').write_text('{ main; _ZN*; };\n')
    runner = Runner(scratch, args.settle, args.busy)
    rows = []
    for workload in args.workload or DEFAULT_WORKLOADS:
        cwd = (args.inputs / workload).expanduser().resolve()
        (scratch / 'partial.rsp').write_text('\n'.join(partial_inputs(cwd)))
        for kind, option, name in cases(OPTIONS, PARTIAL):
            if wanted and name not in ('(plain)', '-r') and not wanted.search(name):
                continue
            inputs = ['@rsp'] if kind == 'link' else ['-r', f'@{scratch}/partial.rsp']
            tail = [part.format(dir=scratch) for part in option.split()]
            # `--flavor` has to come first, an option after the response file.
            commands = {f'{bald}:{mode}': [path, *flags, *inputs, *tail]
                        for bald, path in args.bald for mode, flags in modes.items()}
            commands |= {rival: [path, *inputs, *tail] for rival, path in args.rival}
            compare = list(commands)[:len(args.bald) * len(modes)] if len(args.bald) > 1 else []
            row = {'workload': workload, **measure(runner, cwd, name, commands, args.rounds, compare)}
            rows.append(row)
            figures = '  '.join(
                f"{arm} {row['medians'][arm]:7.0f}" if arm in row['medians'] else f'{arm}       -'
                for arm in commands)
            print(f'{workload:16} {name:46} {figures}', flush=True)
            if args.json:
                args.json.write_text(json.dumps({'balds': balds, 'rivals': rivals, 'rounds': args.rounds,
                                                 'commands': dict(args.bald + args.rival), 'rows': rows}, indent=1))
    shutil.rmtree(scratch, ignore_errors=True)
    notes = findings(rows, balds, rivals)
    print('\n' + ('\n'.join(notes) or 'nothing stands out'))
    return int(args.strict and any(not note.startswith(('COSTLY', 'FIXED')) for note in notes))


if __name__ == '__main__':
    sys.exit(main())
