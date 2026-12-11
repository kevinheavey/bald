#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Mach-O/PE edit-loop benchmark on Linux (and Mach-O on macOS): relinks after source edits.

    scripts/bench-linux-cross-relink.py WORK --result R.json [--edits DIR]
        [--only aarch64-apple-darwin ...] [--bald PATH] [--rounds 5]

WORK is a directory scripts/prepare-linux-cross.py prepared (its ripgrep
source is reused). For each Rust target and Cargo profile (release, as the
full-link workload, and dev), this records ripgrep's edit loop once as an
edit workload, `DIR/<workload>-edits` or `DIR/<workload>-dev-edits` (DIR
defaults to WORK): the workload of its first build, recorded as
prepare-linux-cross.py records one (`workload.json` and `inputs/`), plus
`edits.json` and `steps/`, the files each later build wrote. Each step is
a cumulative source edit of crates/core/main.rs rebuilt with Cargo: a
rebuild without changes, a longer message, a same-size constant, a longer
function body, an added function, then the original source again. A dev
build names its objects after the compilation session, so its steps also
carry their own arguments, and the codegen units it reused are hard links
of the earlier objects. An edit workload is rebuilt when this script,
prepare-linux-cross.py or the toolchain changes.

Every round replays each edit workload once per arm, from fresh hard-linked
copies: step files are renamed into place, as a compiler writes them, and the
output path stays the same, so a link sees its previous output and cache.
The arms are Bald's default, `--incremental`, `--no-incremental` and the
reference LLD (ld64.lld or ld.lld's MinGW driver). Bald's cache stays on
(each arm has its own digest cache under XDG_CACHE_HOME) and its default is
the shipped one: on Linux the first relink after a clean build prepares the
cache, later ones may patch. Arms alternate order per step. Bald links pass
`--stats`, and each sample records how the link ended (patched or in full,
and why). On macOS only the Mach-O workloads run, linked against the real SDK
rather than stubs, and Apple's ld is a fifth arm. Every Bald output must export and import the same names as the
`--no-incremental` arm's output of that step. Nothing is executed.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import statistics
import subprocess
import sys
import time

import bench_env
import bench_exec
from reference_lld import reference_lld
from script_support import load_script

ROOT = Path(__file__).resolve().parent.parent
PREPARE = load_script('prepare-linux-cross.py', 'linux_cross_prepare')
BENCH = PREPARE.BENCH
MAIN = Path('crates/core/main.rs')
# Cumulative edits of crates/core/main.rs: (step, old text, new text).
EDITS = [
    ('rebuild', None, None),
    ('message', "No files were searched, which means", "No files at all were searched, which means"),
    ('constant', '"human": format!("{:0.6}s"', '"human": format!("{:0.3}s"'),
    ('body', '{searches} files searched\n', '{searches} files searched\n{searches} haystacks\n'),
    ('function', 'fn eprint_nothing_searched() {\n',
     '#[inline(never)]\nfn nothing_searched_hint() -> usize {\n'
     '    std::env::args_os().filter(|arg| arg.len() > 2).count()\n}\n\n'
     'fn eprint_nothing_searched() {\n    if nothing_searched_hint() == 0 {\n'
     '        err_message!("ripgrep searched nothing.");\n    }\n'),
    ('revert', 'original', None),
]
# Cargo profiles and the edit workloads' suffixes: release as the full-link
# workload, and dev, whose incremental compilation rewrites only the changed
# codegen units.
PROFILES = (('release', '-edits'), ('dev', '-dev-edits'))
ARMS = {'bald': ['{bald}'], 'bald-incremental': ['{bald}', '--incremental'],
        'bald-no-incremental': ['{bald}', '--no-incremental'], 'lld': ['{lld}']}
if platform.system() == 'Darwin':
    # A Mac also has Apple's linker, and only the Mach-O workloads.
    ARMS['apple'] = ['{apple}']


def run(argv, **kwargs):
    return subprocess.run(list(map(str, argv)), check=True, capture_output=True, text=True, **kwargs).stdout


def recipe_key() -> str:
    digest = hashlib.sha256()
    for path in (Path(__file__), ROOT / 'scripts/prepare-linux-cross.py', ROOT / 'rust-toolchain.toml'):
        digest.update(path.read_bytes())
    return digest.hexdigest()[:16]


def version(linker: str) -> str:
    """The linker's version line; Apple's ld prints it for -v, to stderr."""
    try:
        return run([linker, '--version']).strip()
    except subprocess.CalledProcessError:
        return subprocess.run([linker, '-v'], capture_output=True, text=True).stderr.splitlines()[0]


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build_edits(work: Path, target: str, profile: str, destination: Path):
    """Record ripgrep's edit loop for `target` and Cargo `profile` as the edit workload `destination`."""
    flavor, name = PREPARE.RUST_TARGETS[target]
    version = PREPARE.RIPGREP[0]
    original = work / 'sources' / f'ripgrep-{version}'
    if not original.is_dir():
        raise SystemExit(f'{original} is missing: run scripts/prepare-linux-cross.py {work} first')
    build = destination.with_name(destination.name + '.build')
    shutil.rmtree(build, ignore_errors=True)
    source = build / f'ripgrep-{version}'
    shutil.copytree(original, source)
    wrapper = build / 'link-shim'  # not 'ld': rustc infers the flavor from the name
    wrapper.write_text(f'#!/bin/sh\nexec {sys.executable} {ROOT / "scripts/prepare-linux-cross.py"} '
                       '--link-shim "$@"\n')
    wrapper.chmod(0o755)
    channel = re.search(r'channel = "([^"]+)"', (ROOT / 'rust-toolchain.toml').read_text()).group(1)
    target_dir = build / 'target'
    log = build / 'links.jsonl'
    env = dict(os.environ, RUSTUP_TOOLCHAIN=channel, CARGO_TARGET_DIR=str(target_dir), SHIM_LOG=str(log),
               PYTHONPATH=str(ROOT / 'scripts'))
    if flavor == 'darwin':
        env['SHIM_REAL'] = reference_lld('ld64.lld')
        if platform.system() == 'Linux':
            env['SHIM_STUBS'] = str(build / 'macos-stubs')
        env['RUSTFLAGS'] = f'-C linker={wrapper} -C linker-flavor=ld64.lld'
    else:
        env['SHIM_REAL'] = shutil.which('x86_64-w64-mingw32-ld') or sys.exit('needs x86_64-w64-mingw32-ld')
        env['SHIM_DRIVER'] = 'x86_64-w64-mingw32-gcc'
        env['RUSTFLAGS'] = f'-C linker={wrapper}'
    text = (source / MAIN).read_text()
    shutil.rmtree(destination, ignore_errors=True)
    relocated, current, steps = None, {}, []
    for step, old, new in [('base', None, None), *EDITS]:
        if old == 'original':
            text = (original / MAIN).read_text()
        elif old is not None:
            if text.count(old) != 1:
                raise SystemExit(f'{step}: the edit does not apply to {MAIN} exactly once')
            text = text.replace(old, new)
        (source / MAIN).write_text(text)
        log.unlink(missing_ok=True)
        started = time.time()
        subprocess.run(['cargo', 'build', '--profile', profile, '--locked', '--target', target],
                       cwd=source, env=env, check=True)
        records = [json.loads(line) for line in log.read_text().splitlines()]
        final = [r for r in records if Path(r['argv'][r['argv'].index('-o') + 1]).stem == 'rg']
        if len(final) != 1:
            raise SystemExit(f'{target} {step}: expected one recorded rg link, found {len(final)}')
        record = final[0]
        snapshot = Path(record['snapshot'])
        files = sorted(p for p in snapshot.rglob('*') if p.is_file())
        if relocated is None:
            PREPARE.package(record, flavor, destination, 'rg' if flavor == 'darwin' else 'rg.exe',
                            reference_lld(PREPARE.REFERENCE[flavor]))
            arguments = json.loads((destination / 'workload.json').read_text())['arguments']
            relocated = dict(zip(record['argv'], arguments))
            inputs = destination / 'inputs'
            current = {p.relative_to(inputs): sha(p) for p in inputs.rglob('*') if p.is_file()}
            continue
        directory = destination / 'steps' / f'{len(steps) + 1:02}-{step}'
        changed, links, by_digest = [], [], {digest: path for path, digest in current.items()}
        for path in files:
            relative = workload_path(destination / 'inputs', path.relative_to(snapshot))
            digest = sha(path)
            # An object the build wrote again counts even when it is unchanged.
            rewritten = path.stat().st_mtime >= started and path.is_relative_to(snapshot / target_dir.relative_to('/'))
            if digest == current.get(relative) and not rewritten:
                continue
            if relative not in current and digest in by_digest:
                # A codegen unit rustc's incremental compilation reused under
                # this session's name: a hard link of the earlier object.
                links.append([str(by_digest[digest]), str(relative)])
            else:
                (directory / relative).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(path, directory / relative)
                changed.append(str(relative))
            current[relative] = digest
        # A dev build names each object after its compilation session.
        arguments = [relocated.get(argument) or argument_path(argument, snapshot, destination)
                     for argument in record['argv']]
        shutil.rmtree(snapshot)
        steps.append({'name': step, 'directory': str(directory.relative_to(destination)), 'files': changed,
                      'links': links, 'arguments': arguments})
        print(f'{destination.name}: {step} rewrites {len(changed)} files and links {len(links)}', flush=True)
    (destination / 'edits.json').write_text(json.dumps({'key': recipe_key(), 'target': target, 'steps': steps},
                                                       indent=1) + '\n')
    shutil.rmtree(build)


TEMPORARY = re.compile(r'/rustc[A-Za-z0-9]{6}/')


def temporary_free(argument: str) -> str:
    """`argument` without the name of rustc's per-link temporary directory."""
    return TEMPORARY.sub('/rustc*/', argument)


def workload_path(inputs: Path, relative: Path) -> Path:
    """`relative` (an input's absolute path, less '/'), or the first build's
    name for it when only rustc's temporary directory differs."""
    if (inputs / relative).exists() or not TEMPORARY.search('/' + str(relative)):
        return relative
    found = list((inputs / relative.parent.parent).glob(f'rustc*/{relative.name}'))
    return found[0].relative_to(inputs) if len(found) == 1 else relative


def argument_path(argument: str, snapshot: Path, destination: Path) -> str:
    """A step's argument naming an input as the workload names it."""
    if not argument.startswith('/'):
        return argument
    relative = Path(argument).relative_to('/')
    if not (snapshot / relative).is_file():
        raise SystemExit(f'{argument}: a new argument names no input the link read')
    return str(Path('inputs') / workload_path(destination / 'inputs', relative))


def prepare(work: Path, edits: Path, targets: list[str]) -> list[Path]:
    workloads = []
    for target in targets:
        for profile, suffix in PROFILES:
            destination = edits / f'{PREPARE.RUST_TARGETS[target][1]}{suffix}'
            manifest = destination / 'edits.json'
            if not manifest.is_file() or json.loads(manifest.read_text()).get('key') != recipe_key():
                build_edits(work, target, profile, destination)
            workloads.append(destination)
    return workloads


def copy_tree(source: Path, destination: Path):
    """Hard-link `source` under `destination`; renaming a step file over one leaves the original alone."""
    shutil.copytree(source, destination, copy_function=os.link)


def apply_step(workload: Path, step: dict, arm: Path):
    for relative in step['files']:
        target = arm / 'inputs' / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        temporary = target.with_name(target.name + '.relink-tmp')
        shutil.copy2(workload / step['directory'] / relative, temporary)
        os.replace(temporary, target)
    for source, relative in step.get('links', []):
        target = arm / 'inputs' / relative
        target.unlink(missing_ok=True)
        os.link(arm / 'inputs' / source, target)


def outcome(diagnostic: str) -> str:
    """How a Bald link ended, from its --stats lines."""
    lines = [line.strip() for line in diagnostic.splitlines()
             if re.search(r'patch|declin|refus|full link|relink|replay|incremental', line, re.I)]
    return ' | '.join(lines)[-600:]


def bench(workload: Path, scratch: Path, linkers: dict, environment: dict, rounds: int, tools) -> dict:
    record = json.loads((workload / 'workload.json').read_text())
    manifest = json.loads((workload / 'edits.json').read_text())
    flavor = record['flavor']
    steps = [{'name': 'base', 'directory': '', 'files': []}, *manifest['steps']]
    case = {'workload': workload.name, 'flavor': flavor, 'steps': [s['name'] for s in steps],
            'arms': {name: {'samples_ms': [[] for _ in steps], 'outcomes': [[] for _ in steps]} for name in ARMS},
            'schedule': []}
    for round_index in range(rounds):
        root = scratch / workload.name
        shutil.rmtree(root, ignore_errors=True)
        for name in ARMS:
            copy_tree(workload / 'inputs', root / name / 'inputs')
        arguments = record['arguments']
        for step_index, step in enumerate(steps):
            arguments = step.get('arguments', arguments)
            names = list(ARMS)
            shift = (round_index + step_index) % len(names)
            order = names[shift:] + names[:shift]
            case['schedule'].append(order)
            interfaces = {}
            for name in order:
                arm = root / name
                apply_step(workload, step, arm)
                linker = (linkers['bald'] if name.startswith('bald') else linkers['apple'] if name == 'apple'
                          else linkers[PREPARE.REFERENCE[flavor]])
                command = [linker, *ARMS[name][1:], *(['--stats'] if name.startswith('bald') else []),
                           *(a.replace('{output}', record['output']) for a in arguments)]
                env = dict(environment, XDG_CACHE_HOME=str(arm / 'xdg-cache'))
                elapsed, code, drained, diagnostic = bench_exec.run(command, cwd=arm, environment=env)
                if code or not drained:
                    raise RuntimeError(f'{workload.name}/{step["name"]}/{name}: {diagnostic}')
                case['arms'][name]['samples_ms'][step_index].append(elapsed)
                if name.startswith('bald'):
                    case['arms'][name]['outcomes'][step_index].append(outcome(diagnostic))
                    if round_index == 0:
                        interfaces[name] = BENCH.interface(*tools, flavor, arm / record['output'])
            for name, found in interfaces.items():
                if found != interfaces['bald-no-incremental']:
                    raise RuntimeError(f'{workload.name}/{step["name"]}/{name}: the output exports or imports '
                                       'other names than the --no-incremental link')
        shutil.rmtree(root)
    for arm in case['arms'].values():
        arm['median_ms'] = [statistics.median(s) for s in arm['samples_ms']]
    return case


def parser():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('work', type=Path)
    p.add_argument('--edits', type=Path, help='where edit workloads go (default: WORK)')
    p.add_argument('--only', nargs='+', choices=list(PREPARE.RUST_TARGETS))
    p.add_argument('--bald', type=Path, default=ROOT / 'target/release/bald')
    p.add_argument('--rounds', type=int, default=5)
    p.add_argument('--scratch', type=Path, help='where the arms link (default: beside the edit workloads)')
    p.add_argument('--result', type=Path, required=True)
    return p


def main():
    p = parser()
    args = p.parse_args()
    darwin = platform.system() == 'Darwin'
    if platform.system() != 'Linux' and not darwin or args.rounds < 1:
        p.error('requires Linux or macOS and at least one round')
    if darwin and any(PREPARE.RUST_TARGETS[t][0] != 'darwin' for t in args.only or []):
        p.error('macOS runs only the Mach-O workloads')
    work = args.work.resolve()
    edits = (args.edits or work).resolve()
    targets = args.only or [t for t in PREPARE.RUST_TARGETS if not darwin or PREPARE.RUST_TARGETS[t][0] == 'darwin']
    workloads = prepare(work, edits, targets)
    linkers = {'bald': str(args.bald.resolve()),
               **{f: str(reference_lld(f)) for f in {PREPARE.REFERENCE[PREPARE.RUST_TARGETS[t][0]] for t in targets}}}
    if darwin:
        linkers['apple'] = run(['xcrun', '--find', 'ld']).strip()
    tools = (BENCH.llvm_tool('llvm-readobj'), BENCH.llvm_tool('llvm-nm'))
    environment = bench_env.controlled_environment()
    # The shipped default: links with debug information may be incremental.
    environment['BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL'] = '1'
    scratch = (args.scratch or edits / 'relink-scratch').resolve()
    report = {
        'commit': run(['git', '-C', ROOT, 'rev-parse', 'HEAD']).strip(),
        'host': platform.platform(), 'affinity': sorted(os.sched_getaffinity(0)) if hasattr(os, 'sched_getaffinity') else None,
        'load_start': os.getloadavg(), 'rounds': args.rounds,
        'regime': 'warm pages; one output path per arm across steps; Bald cache on; alternating arm order',
        'tools': {name: {'path': path, 'version': version(path)} for name, path in linkers.items()},
        'cases': [],
    }
    for workload in workloads:
        case = bench(workload, scratch, linkers, environment, args.rounds, tools)
        report['cases'].append(case)
        for index, step in enumerate(case['steps']):
            cells = ', '.join(f"{name} {arm['median_ms'][index]:.1f}" for name, arm in case['arms'].items())
            print(f"{case['workload']} {step}: {cells} ms", flush=True)
    shutil.rmtree(scratch, ignore_errors=True)
    report['load_end'] = os.getloadavg()
    args.result.parent.mkdir(parents=True, exist_ok=True)
    args.result.write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()
