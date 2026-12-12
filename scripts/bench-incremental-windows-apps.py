#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Replay source edits through a captured application's own build and time Bald's relinks.

Diagnostic dev-loop benchmark for native Windows, as bench-incremental-windows.py
is for Debug LLVM, but on an application the corpus already builds (Blender,
O3DE's launcher, Godot's editor, CMake's MSVC Debug build). Each step edits one
function in a source of a library the executable links (or, with --commits or
--series, checks out the next commit), rebuilds the link's inputs (never the
final link), then relinks with each arm from the captured command line:

- bald-incremental: /INCREMENTAL with Bald's relink cache
- bald-full: /INCREMENTAL:NO, BALD_CACHE=0

With --baseline, each Bald arm has a `baseline-*` twin linked by that binary
from the same inputs, in rotated order, and the replay ends with paired
ratios of the two: the way to compare two Bald commits on one series.

ruff is a Cargo dev build: there each arm runs the edit's `cargo build` in a
target directory of its own, with its Bald as rustc's linker
(scripts/time-link.py times the link), as a Rust developer's loop runs.

Bald's --stats line says whether a relink patched, null-linked or fell back,
and why; each arm's link log is kept beside its output. The edited files are
restored, and the inputs rebuilt, when the replay ends. The corpus's captured
links read copies of their inputs, so they are not affected; the build tree is
left as an ordinary rebuild of the pinned sources leaves it. Outputs are not
run: these executables need their whole runtime directory to start.
"""
from __future__ import annotations

import argparse
from collections import Counter
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import random
import shutil
import subprocess
import sys
import time

import incremental_series as series_table
import windows_app_common as common
from script_support import load_script, save_json

replay = load_script('bench-incremental-windows.py', 'llvm_replay')

APPS = {
    'blender': {
        'source': 'blender',
        'build': 'blender-build',
        'target': 'bin/blender.exe',
        'sources': [
            'source/blender/blenkernel/intern/object.cc', 'source/blender/editors/object/object_edit.cc',
            'source/blender/makesrna/intern/rna_access.cc', 'source/blender/windowmanager/intern/wm_operators.cc',
            'source/blender/blenkernel/intern/mesh.cc', 'source/blender/blenlib/intern/string.cc',
            'source/blender/gpu/intern/gpu_shader.cc', 'source/blender/draw/intern/draw_manager.cc',
        ],
    },
    'o3de': {
        'source': 'o3de',
        'build': 'o3de-build',
        'target': 'bin/profile/MultiplayerSample.GameLauncher.exe',
        # A commit that changes CMake files reconfigures, which reads the
        # manifest and package cache scripts/prepare-windows-o3de.py made.
        'environment': {'USERPROFILE': 'o3de-home', 'HOME': 'o3de-home', 'LY_3RDPARTY_PATH': 'o3de-packages'},
        'sources': [
            'Code/Legacy/CrySystem/System.cpp', 'Code/Framework/AzCore/AzCore/Component/ComponentApplication.cpp',
            'Code/Framework/AzFramework/AzFramework/Application/Application.cpp',
            'Gems/Atom/RPI/Code/Source/RPI.Public/RPISystem.cpp',
        ],
    },
    # SCons: the captured build command, given the link's inputs as targets.
    'godot': {
        'source': 'godot',
        'build': 'godot',
        'scons': True,
        'target': 'bin/godot.windows.editor.x86_64.llvm.exe',
        'sources': [
            'scene/main/node.cpp', 'core/object/object.cpp', 'scene/gui/control.cpp', 'editor/editor_node.cpp',
            'core/string/ustring.cpp', 'scene/2d/node_2d.cpp',
        ],
        # The capture's GDScript fixture (scripts/probe-windows-app.py), run
        # headless: it loads a scene, does some math and parses JSON.
        'validate': (['--headless', '--path', '{fixtures}', '--script', '{fixtures}/check.gd'], 'BALD_GODOT_OK:42'),
    },
    # CMake's MSVC Debug build (/ZI objects naming compiler PDBs, /DEBUG
    # /INCREMENTAL), as a Visual Studio developer links it
    # (prepare-windows-quick-apps.py --only cmake-debug).
    'cmake-debug': {
        'source': 'cmake-debug',
        'build': 'cmake-debug-build',
        'target': 'bin/cmake.exe',
        'sources': [
            'Source/cmakemain.cxx', 'Source/cmMakefile.cxx', 'Source/cmSystemTools.cxx',
            'Source/cmGlobalGenerator.cxx',
        ],
        'validate': (['--version'], 'cmake version'),
    },
    # ruff's Cargo dev profile (prepare-windows-quick-apps.py --only ruff):
    # incremental compilation, full debug information, rustc's own flags.
    'ruff': {
        'source': 'ruff',
        'cargo': ['build', '--locked', '--bin', 'ruff'],
        'binary': 'ruff',
        'sources': [
            'crates/ruff/src/lib.rs', 'crates/ruff_linter/src/linter.rs',
            'crates/ruff_workspace/src/configuration.rs', 'crates/ruff_python_parser/src/parser/mod.rs',
        ],
        'validate': (['--version'], 'ruff '),
    },
}
ARMS = ['bald-incremental', 'bald-full']


def sites(text: str) -> list[tuple[int, int]]:
    """Function definitions as (first signature line, opening-brace line): a
    brace that ends its signature line (LLVM's style), or one alone on its line
    at the signature's indentation (Blender's at column 0, O3DE's inside
    indented namespaces)."""
    lines = text.split('\n')
    found = [(i, i) for i in replay.functions(text)]
    for i, line in enumerate(lines):
        if line.strip() != '{' or i == 0:
            continue
        indent = line[:len(line) - len(line.lstrip())]
        end = lines[i - 1].rstrip()
        if not end.endswith((')', ') const', ') override', ') noexcept', ') const override', ') final')):
            continue
        start = i - 1
        # Continuation lines of a long signature are indented further.
        while start > 0 and len(lines[start]) - len(lines[start].lstrip()) > len(indent) and i - start < 8:
            start -= 1
        header = lines[start]
        if not header.startswith(indent) or len(header) - len(header.lstrip()) != len(indent):
            continue
        body = header.strip()
        words = body.split('(')[0].split()
        if (not words or body[0] in '#/{}:' or body.endswith((';', ',')) or
                any(word in body for word in ('constexpr', 'consteval', 'template', '=')) or
                words[0] in ('if', 'for', 'while', 'switch', 'return', 'else', 'do', 'case',
                             'catch', 'namespace', 'class', 'struct', 'enum', 'union')):
            continue
        if start > 0 and lines[start - 1].rstrip().endswith('\\'):
            continue
        found.append((start, i))
    return sorted(set(found))


# MSVC deprecates `getenv` (C4996), which builds that treat warnings as
# errors (O3DE) refuse: the inserted lines silence it.
MSVC = '#if defined(_MSC_VER) && !defined(__clang__)\n'
UNSAFE = f'{MSVC}#pragma warning(push)\n#pragma warning(disable: 4996)\n#endif\n'
SAFE = f'\n{MSVC}#pragma warning(pop)\n#endif'


def edit(text: str, kind: str, step: int, rng: random.Random) -> str:
    """bench-incremental-windows.py's edits, at either brace style's functions."""
    lines = text.split('\n')
    header, brace = rng.choice(sites(text))
    at = brace + 1
    tag = f'BALD_REPLAY_{step}'
    if kind == 'lines':
        lines.insert(at, f'  // {tag}: a comment that moves every later line')
    elif kind == 'body':
        lines.insert(at, f'  {{ volatile int {tag.lower()} = {step}; (void){tag.lower()}; }}')
    elif kind == 'print':
        lines.insert(at, f'{UNSAFE}  if (::getenv("{tag}")) ::fputs("{tag}\\n", stderr);{SAFE}')
        lines.insert(0, '#include <cstdio>\n#include <cstdlib>')
    elif kind == 'call':
        lines.insert(at, f'{UNSAFE}  if (::getenv("{tag}")) ::abort();{SAFE}')
    else:
        lines.insert(at, f'  {{ volatile int r = baldReplayHelper{step}({step}); (void)r; }}')
        lines.insert(header, f'static int baldReplayHelper{step}(int x) {{ return x * {step} + 1; }}')
    return '\n'.join(lines)


def rust_sites(text: str) -> list[int]:
    """Lines that open a Rust function body: a signature ending in `{`,
    outside macros (`$`) and not `const fn`, whose body an edit can extend."""
    found = []
    for i, line in enumerate(text.split('\n')):
        stripped = line.strip()
        words = stripped.split('(')[0].split()
        if ('fn' in words and stripped.endswith('{') and '$' not in line and 'const' not in words
                and not stripped.startswith(('//', '#', '*'))):
            found.append(i)
    return found


def rust_edit(text: str, kind: str, step: int, rng: random.Random) -> str:
    """`edit`'s kinds as Rust: each inserts a statement block at the top of a function body."""
    lines = text.split('\n')
    at = rng.choice(rust_sites(text)) + 1
    tag = f'BALD_REPLAY_{step}'
    if kind == 'lines':
        line = f'    // {tag}: a comment that moves every later line'
    elif kind == 'body':
        line = f'    {{ let _ = std::hint::black_box({step}u32); }}'
    elif kind == 'print':
        line = f'    if std::env::var_os("{tag}").is_some() {{ eprintln!("{tag}"); }}'
    elif kind == 'call':
        line = f'    if std::env::var_os("{tag}").is_some() {{ std::process::abort(); }}'
    else:
        line = (f'    {{ #[inline(never)] fn bald_replay_helper(x: u32) -> u32 {{ x * {step} + 1 }} '
                f'let _ = std::hint::black_box(bald_replay_helper({step})); }}')
    lines.insert(at, line)
    return '\n'.join(lines)


def stamps(build: Path, inputs: list[str]) -> dict[str, int]:
    """Each existing input's modification time, to tell which a rebuild changed."""
    out = {}
    for name in inputs:
        path = build / name
        if path.is_file():
            out[name] = path.stat().st_mtime_ns
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('app', nargs='?', choices=sorted(APPS), help='The app (implied by --series)')
    parser.add_argument('--root', type=Path, default=Path(r'D:\bald-workloads'))
    parser.add_argument('--llvm', type=Path, default=Path(r'C:\bald-tools\llvm-22.1.8'))
    parser.add_argument('--bald', type=Path, required=True)
    parser.add_argument('--baseline', type=Path,
                        help='A second Bald: each Bald arm gets a baseline-* twin, and the replay ends with '
                             'paired ratios')
    parser.add_argument('--steps', type=int, default=8)
    parser.add_argument('--seed', type=int, default=1)
    parser.add_argument('--kinds', nargs='+', choices=replay.KINDS + replay.EXTRA_KINDS, default=replay.KINDS,
                        help='Edit kinds, used in turn')
    parser.add_argument('--sources', nargs='+', help='Files to edit, in turn (default: the app\'s list)')
    parser.add_argument('--edits-per-file', type=int, default=2,
                        help='Consecutive edits to each file, as an edit loop revisits one file')
    parser.add_argument('--commits', metavar='BASE..HEAD',
                        help='Instead of edits, step through these first-parent commits of the source (fetched '
                             'already): a series of commits, built and linked one by one')
    parser.add_argument('--series', choices=sorted(name for name, entry in series_table.SERIES.items()
                                                    if entry['script'] == 'apps'),
                        help='A pinned commit series (scripts/incremental_series.py), fetched if missing')
    parser.add_argument('--arms', nargs='+', choices=ARMS, default=['bald-incremental'])
    parser.add_argument('--trace-step', type=int, nargs='+', default=[],
                        help="Record this step's incremental link's CPU stacks (scripts/windows-cpu-stacks.md) "
                             'in the evidence directory')
    parser.add_argument('--validate', action='store_true',
                        help="Run each incremental link's output (Godot's fixture, CMake's and ruff's --version)")
    parser.add_argument('--fixtures', type=Path, default=Path(r'D:\bald-workloads\fixtures'))
    parser.add_argument('--jobs', type=int, default=os.cpu_count())
    parser.add_argument('--capture', type=Path,
                        help="The link capture to replay (default: the app's own); a commit series far from the "
                             "captured source needs one captured at its base")
    parser.add_argument('--evidence', type=Path,
                        default=Path(os.environ.get('USERPROFILE', '.')) / 'bald-results/incremental-apps')
    args = parser.parse_args()
    if os.name != 'nt':
        parser.error('Run on native Windows after loading windows-env.ps1')
    if args.series:
        if args.commits:
            parser.error('--series names its own commits')
        name = series_table.SERIES[args.series]['app']
        if args.app and args.app != name:
            parser.error(f'series {args.series} is for {name}')
        args.app = name
    if not args.app:
        parser.error('name an app or a --series')
    app = APPS[args.app]
    root = args.root.resolve()
    source = root / app['source']
    if args.series:
        args.commits = series_table.resolve(args.series, source, 'apps')
    cargo = 'cargo' in app
    sources = args.sources or app['sources']
    arms = series_table.with_baseline(args.arms) if args.baseline else list(args.arms)
    bald = args.bald.resolve()
    tools = {arm: bald if arm.startswith('bald-') else args.baseline.resolve() for arm in arms}
    directory = args.evidence / datetime.now(timezone.utc).strftime(f'{args.app}-%Y%m%d-%H%M%S')
    directory.mkdir(parents=True)
    log = directory / 'build.log'
    report_path = directory / 'replay.json'
    report = {'schema': 'bald.windows-incremental-app-replay', 'performance_claim_allowed': False,
              'app': args.app, 'bald': common.record(bald), 'arms': arms, 'seed': args.seed, 'steps': []}
    if args.baseline:
        report['baseline'] = common.record(args.baseline.resolve())
    if args.series:
        report['series'] = args.series
    print('REPORT', report_path, flush=True)

    python = root / 'python/Scripts/python.exe'
    ninja = python.parent / 'ninja.exe'
    prepare = replay.common_prepare()
    env = prepare.capture_environment(root, args.app, args.llvm, python)
    env['PATH'] = str(python.parent) + os.pathsep + env['PATH']
    env.update({name: str(root / value) for name, value in app.get('environment', {}).items()})
    inputs: list[str] = []
    if cargo:
        prepare.shim(root)
        build = source
        manifest, values, lib, command = None, [], '', []
    else:
        build = root / app['build']
        capture = args.capture or root / f'{args.app}-capture/capture.json'
        manifest = json.loads(capture.read_text(encoding='utf-8'))
        lib = manifest.get('lib_environment') or env.get('LIB', '')
        if not isinstance(lib, str):
            lib = ';'.join(lib)
        values = common.expand(manifest['original_arguments'], Path(manifest['cwd']))
        if app.get('scons'):
            # The captured link's inputs that the build makes: files in its tree.
            cwd = Path(manifest['cwd'])
            inputs = [value for value in manifest['original_arguments']
                      if value.lower().endswith(('.obj', '.lib', '.res')) and not value.startswith(('/', '-'))
                      and (cwd / value).is_file()]
            command = [*manifest['source']['build_command'][:3], f'-j{args.jobs}',
                       *(flag for flag in manifest['source']['build_command'][3:] if not flag.startswith('-j'))]
        else:
            inputs = replay.direct_inputs(build, ninja, app['target'])
            command = [ninja, '-C', build, '-j', args.jobs]
    edited: set[Path] = set()
    git = lambda *a: subprocess.run(['git', '-C', str(source), *a], check=True, capture_output=True,
                                    text=True).stdout.strip()
    commits, started_at = [], git('rev-parse', 'HEAD')
    if args.commits:
        base = args.commits.split('..')[0]
        commits = git('rev-list', '--reverse', '--first-parent', args.commits).split()
        if git('rev-parse', base) != started_at:
            git('checkout', '-q', '--detach', base)
        args.steps = len(commits)
        report['commits'] = args.commits

    def rebuild() -> bool:
        if cargo:
            # Each arm's cargo build compiles what the step changed.
            return True
        # A commit may change the build graph (O3DE's package libraries):
        # regenerate it, then build what the link reads now.
        if commits and not app.get('scons'):
            if replay.log_run([ninja, '-C', build, 'build.ninja'], build, log, env, check=False) != 0:
                return False
            inputs[:] = replay.direct_inputs(build, ninja, app['target'])
        return replay.log_run([*command, *inputs], build, log, env, check=False) == 0

    def restore():
        for path in edited:
            subprocess.run(['git', '-C', str(source), 'checkout', '--', str(path.relative_to(source))], check=True)
        if commits:
            git('checkout', '-q', '--detach', started_at)
        if edited or commits:
            rebuild()

    def link(step: int, arm: str, out_dir: Path) -> tuple[dict, Path]:
        """One arm's link for this step: from the capture, or (Cargo) the
        arm's own build with its Bald as the linker."""
        link_env = dict(env)
        link_env.pop('BALD_CACHE', None)
        if arm.endswith('-full'):
            link_env['BALD_CACHE'] = '0'
        if cargo:
            timed = out_dir / 'links.jsonl'
            before = timed.read_text(encoding='utf-8').count('\n') if timed.exists() else 0
            link_env.update(CARGO_TARGET_DIR=str(out_dir / 'target'), CARGO_INCREMENTAL='1',
                            CARGO_TARGET_X86_64_PC_WINDOWS_MSVC_LINKER=str(root / 'capture-bin/link.exe'),
                            BALD_CAPTURE_PYTHON=str(python),
                            BALD_CAPTURE_SCRIPT=str(Path(__file__).with_name('time-link.py')),
                            BALD_TIMED_LINKER=str(tools[arm]), BALD_TIMED_LOG=str(timed))
            if arm.endswith('-full'):
                link_env['BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL'] = '0'
            started = time.perf_counter()
            process = subprocess.run(['cargo', *app['cargo'], '-j', str(args.jobs)], cwd=source, env=link_env,
                                     capture_output=True, text=True, errors='replace')
            build_seconds = time.perf_counter() - started
            (out_dir / f'build-{step}.log').write_text(process.stdout + process.stderr, encoding='utf-8')
            links = [json.loads(line) for line in timed.read_text(encoding='utf-8').splitlines()[before:]] \
                if timed.exists() else []
            main = [entry for entry in links
                    if Path(entry['output']).stem.split('-')[0] == app['binary'] and entry['output'].endswith('.exe')]
            sample = {'cargo_seconds': build_seconds, 'exit_code': process.returncode,
                      'other_links': len(links) - len(main)}
            if main:
                sample.update(seconds=main[-1]['seconds'], outcome=replay.outcome('\n'.join(main[-1]['stats'])))
            else:
                sample.update(seconds=0.0, outcome='no link' if not process.returncode else 'build failed')
            sample['worker_seconds'] = replay.wait_for_workers(tools[arm])
            return sample, out_dir / 'target/debug' / f'{app["binary"]}.exe'
        executable = out_dir / Path(app['target']).name
        rsp = out_dir / 'link.rsp'
        arguments = replay.arm_arguments(values, executable, series_table.mode(arm), lib)
        if arm.endswith('-incremental'):
            # Release builds pass /OPT:REF, which turns /INCREMENTAL
            # off, as it does in lld-link: an incremental setup drops it.
            arguments = [value for value in arguments
                         if not value.lower().lstrip('/-').startswith('opt:ref')]
        common.response(rsp, arguments)
        link_env['LIB'] = lib
        traced = step in args.trace_step and arm == 'bald-incremental'
        if traced:
            profile = Path(__file__).with_name('windows-cpu-stacks.wprp')
            subprocess.run(['wpr', '-start', f'{profile}!BaldStacks', '-instancename', 'BaldReplay'], check=True)
        started = time.perf_counter()
        process = subprocess.run([str(tools[arm]), '--stats', '@' + str(rsp)], cwd=manifest['cwd'], env=link_env,
                                 capture_output=True, text=True, errors='replace')
        seconds = time.perf_counter() - started
        if traced:
            subprocess.run(['wpr', '-stop', str(directory / f'step-{step}.etl'), '-instancename', 'BaldReplay'],
                           check=True)
        (out_dir / f'link-{step}.log').write_text(process.stdout + process.stderr, encoding='utf-8')
        sample = {'seconds': seconds, 'exit_code': process.returncode,
                  'worker_seconds': replay.wait_for_workers(tools[arm]), 'outcome': replay.outcome(process.stderr)}
        return sample, executable

    if not rebuild():
        print('the build tree does not rebuild cleanly; see', log, flush=True)
        if commits:
            git('checkout', '-q', '--detach', started_at)
        return 1
    rng = random.Random(args.seed)
    try:
        for step in range(args.steps + 1):
            record = {'step': step, 'links': {}}
            if step and commits:
                commit = commits[step - 1]
                git('checkout', '-q', '--detach', commit)
                record.update(commit=commit[:10], kind='commit', file=git('log', '-1', '--format=%s', commit)[:60])
                before = stamps(build, inputs)
                started = time.perf_counter()
                record['compile_failed'] = not rebuild()
                record['rebuild_seconds'] = time.perf_counter() - started
                after = stamps(build, inputs)
                record['changed_inputs'] = sorted(name for name in after if after[name] != before.get(name))
                if not cargo and (not record['changed_inputs'] or record['compile_failed']):
                    # A build relinks only when an input changed.
                    print(f'step {step} {record["commit"]}: '
                          f'{"compile failed" if record["compile_failed"] else "no link input changed"}  '
                          f'{record["file"]}', flush=True)
                    report['steps'].append(record)
                    save_json(report_path, report)
                    continue
            elif step:
                path = source / sources[(step - 1) // args.edits_per_file % len(sources)]
                kind = args.kinds[(step - 1) % len(args.kinds)]
                original = path.read_text(encoding='utf-8')
                edited.add(path)
                path.write_text((rust_edit if cargo else edit)(original, kind, step, rng), encoding='utf-8')
                record.update(file=str(path.relative_to(source)), kind=kind)
                before = stamps(build, inputs)
                started = time.perf_counter()
                if not rebuild():
                    path.write_text(original, encoding='utf-8')
                    record['compile_failed'] = True
                    rebuild()
                record['rebuild_seconds'] = time.perf_counter() - started
                after = stamps(build, inputs)
                record['changed_inputs'] = sorted(name for name in after if after[name] != before.get(name))
            # Rotated, so no arm always links first after the rebuild.
            turn = step % len(arms)
            for arm in arms[turn:] + arms[:turn]:
                out_dir = root / f'{args.app}-replay-out' / arm
                if step == 0:
                    shutil.rmtree(out_dir, ignore_errors=True)
                out_dir.mkdir(parents=True, exist_ok=True)
                sample, executable = link(step, arm, out_dir)
                if (args.validate and arm.endswith('-incremental') and app.get('validate')
                        and not sample['exit_code'] and executable.is_file()):
                    arguments, expected = app['validate']
                    arguments = [value.replace('{fixtures}', str(args.fixtures)) for value in arguments]
                    try:
                        ran = subprocess.run([str(executable), *arguments], capture_output=True, text=True,
                                             errors='replace', timeout=300)
                        sample['valid'] = expected in ran.stdout + ran.stderr
                    except subprocess.TimeoutExpired:
                        sample['valid'] = False
                    if not sample['valid']:
                        sample['outcome'] += ' INVALID OUTPUT'
                record['links'][arm] = sample
                changed = len(record.get('changed_inputs', []))
                print(f'step {step} {arm}: {sample["seconds"]:.3f}s {sample["outcome"]} '
                      f'{"FAILED " + str(sample["exit_code"]) if sample["exit_code"] else ""}'
                      f'{" cargo %.1fs" % sample["cargo_seconds"] if "cargo_seconds" in sample else ""}'
                      f'{" " + record["kind"] + " " + record.get("commit", "") + " " + record["file"] if step else ""}'
                      f'{" changed " + str(changed) if step and not cargo else ""}'
                      f'{" compile-failed" if record.get("compile_failed") else ""}', flush=True)
            report['steps'].append(record)
            save_json(report_path, report)
    finally:
        restore()
    # What the series cost each arm, past the full link that starts it.
    for arm in arms:
        links = [step['links'][arm] for step in report['steps'][1:] if arm in step.get('links', {})]
        outcomes = Counter(link['outcome'].split(':')[0] for link in links)
        cargo_total = (f', cargo {sum(link["cargo_seconds"] for link in links):.3f}s'
                       if cargo else '')
        print(f'TOTAL {arm}: {sum(link["seconds"] for link in links):.3f}s over {len(links)} links'
              f'{cargo_total} {dict(outcomes)}', flush=True)
    for line in series_table.paired(report['steps']):
        print(line, flush=True)
    print('REPORT', report_path, flush=True)
    return 0


if __name__ == '__main__':
    sys.exit(main())
