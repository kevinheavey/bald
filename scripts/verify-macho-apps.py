#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
# /// script
# requires-python = ">=3.13"
# dependencies = ["zstandard==0.23.0"]
# ///
"""Run the programs of scripts/difftest-macho-apps.py on a Mac.

    scripts/verify-macho-apps.py WORK [CASE ...] [--bald PATH] [--variant NAME ...]

Links each program with Apple's ld, the pinned LLD and Bald against the real
SDK and gives it some work. Every linker's program must print the same. The
captures are arm64 and need the Xcode that they name (26.1), Homebrew's zstd
and Rust 1.99.0 and 1.100.0. The programs built from source are x86-64 and
run under Rosetta.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import macho_app_sources
from reference_lld import reference_lld
from script_support import load_script

ROOT = Path(__file__).resolve().parent.parent
CAPTURES = load_script('bench-macho-captures.py', 'bench_macho_captures')
VARIANTS = {'plain': [], 'icf': ['--icf=all'], 'dead': ['-dead_strip'], 'opcodes': ['-no_fixup_chains'],
            'stripped': ['-S', '-x']}
# Apple's ld has no --icf.
NOT_APPLE = {'icf'}
LUA = '''
local t = {}
for i = 1, 2000 do t[i] = (i * 7919) % 2003 end
table.sort(t)
print(t[1], t[2000], #t, string.format("%.6f", math.sin(1)), ("x"):rep(3))
print(pcall(function() error({}) end), select(2, pcall(error, "thrown")))
local co = coroutine.wrap(function(a) local b = coroutine.yield(a + 1); return b * 2 end)
print(co(1), co(21), string.gsub("hello world", "o", "0"))
'''
SQL = '''
CREATE TABLE t(a INTEGER PRIMARY KEY, b TEXT);
WITH RECURSIVE n(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM n WHERE i < 5000)
  INSERT INTO t SELECT i, hex(i * 7919) FROM n;
CREATE INDEX u ON t(b);
SELECT count(*), sum(a), min(b), max(b), round(avg(length(b)), 4) FROM t;
CREATE VIRTUAL TABLE f USING fts5(x);
INSERT INTO f VALUES('proved linkers'), ('fast linkers');
SELECT x FROM f WHERE f MATCH 'proved';
'''
WAT = '''(module (memory 1) (export "f" (func $f)) (func $g (param i32) (result i32) (i32.add (local.get 0) (i32.const 2)))
 (func $f (param i32) (result i32) (i32.mul (call $g (local.get 0)) (i32.const 8))))'''


def exercise(case: str, runner, program: Path) -> bytes:
    """What the program prints when it is given work."""
    if case.startswith('lua-'):
        return runner.run([str(program), '-'], LUA.encode())
    if case.startswith('sqlite-'):
        return runner.run([str(program), ':memory:'], SQL.encode())
    if case.startswith('zstd-'):
        packed = runner.run([str(program), '-19', '-T2', '-c'], (LUA * 400).encode())
        if runner.run([str(program), '-d', '-c'], packed) != (LUA * 400).encode():
            raise RuntimeError('zstd does not restore its input')
        return packed
    if case.startswith('ninja-'):
        (runner.work / 'build.ninja').write_text(
            'rule say\n command = echo $out | tee $out\nbuild a: say\nbuild b: say a\nbuild c: say a b\n')
        for name in 'abc':
            (runner.work / name).unlink(missing_ok=True)
        # It throws no exceptions. An unknown target takes its error path.
        failed = subprocess.run([str(program), 'missing'], cwd=runner.work, capture_output=True)
        return runner.run([str(program), '-j1', 'c']) + failed.stdout + failed.stderr
    if case.startswith('wasm-opt-'):
        module = runner.work / 'module.wat'
        module.write_text(WAT)
        broken = runner.work / 'broken.wat'
        broken.write_text('(module (func (nonsense)))')
        # The parser reports this error with an exception.
        failed = subprocess.run([str(program), str(broken), '-o', '-'], cwd=runner.work, capture_output=True)
        return runner.run([str(program), str(module), '-O3', '-S', '-o', '-']) + failed.stderr
    if case.startswith('fd-'):
        tree = runner.work / 'tree'
        for path in ('a/one.txt', 'a/b/two.txt', 'three.rs'):
            (tree / path).parent.mkdir(parents=True, exist_ok=True)
            (tree / path).touch()
        return b'\n'.join(sorted(runner.run([str(program), 'txt', str(tree)]).splitlines()))
    return runner.smoke(case, program)


def main() -> int:
    cases = [*CAPTURES.SCORECARD, *CAPTURES.EXTRA,
             *(name for name in macho_app_sources.SOURCES if not name.startswith('lib'))]
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('work', type=Path)
    # bald-1.0.0-debug unpacks to 4 GiB, so it runs only when named.
    parser.add_argument('cases', nargs='*', default=[case for case in cases if case != 'bald-1.0.0-debug'])
    parser.add_argument('--bald', type=Path, default=ROOT / 'target/release/bald')
    parser.add_argument('--variant', action='append', choices=VARIANTS, help='default: plain')
    args = parser.parse_args()
    if sys.platform != 'darwin':
        parser.error('runs on macOS only')
    if unknown := set(args.cases) - set(cases):
        parser.error(f'unknown cases: {sorted(unknown)}')
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    channel = re.search(r'channel = "([^"]+)"', (ROOT / 'rust-toolchain.toml').read_text()).group(1)
    sdk = subprocess.check_output(['xcrun', '--show-sdk-path'], text=True).strip()
    linkers = {'apple': subprocess.check_output(['xcrun', '--find', 'ld'], text=True).strip(),
               'lld': reference_lld('ld64.lld'), 'bald': str(args.bald.resolve(strict=True))}
    failures = 0
    for case in args.cases:
        if case in macho_app_sources.SOURCES:
            arguments = ['-syslibroot', sdk, *macho_app_sources.build(case, work, channel)]
        else:
            if not (work / case).is_dir():
                CAPTURES.fetch(case, work, True)
            arguments = CAPTURES.read_args(work / case / 'links/exe.args', case in CAPTURES.LLVM)
        for variant in args.variant or ['plain']:
            answers, problems = {}, []
            with tempfile.TemporaryDirectory(prefix='macho-apps-') as scratch:
                runner = CAPTURES.Runner(Path(scratch).resolve())
                for name, linker in linkers.items():
                    if name == 'apple' and variant in NOT_APPLE:
                        continue
                    directory = runner.work / name
                    directory.mkdir()
                    program = directory / case.removesuffix('-x86_64').split('-')[0]
                    try:
                        runner.run([linker, *arguments, *VARIANTS[variant], '-o', str(program)])
                        # The programs can print their own path.
                        answers[name] = exercise(case, runner, program).replace(str(directory).encode(), b'')
                    except (RuntimeError, OSError, subprocess.TimeoutExpired) as error:
                        problems.append(f'{name}: {str(error)[-1500:]}')
            if len(set(answers.values())) > 1:
                problems.append(f'the programs disagree: {({k: v[-600:] for k, v in answers.items()})}')
            # If only another linker's program fails, the rest still judge Bald.
            bad = bool(problems) and ('bald' not in answers or len(set(answers.values())) > 1)
            failures += bad
            print(f"{'FAIL' if bad else 'ok'} {case} {variant}: {', '.join(answers)} "
                  f"({len(answers.get('bald', b''))} bytes)", *problems, sep='\n  ', flush=True)
    return min(failures, 1)


if __name__ == '__main__':
    sys.exit(main())
