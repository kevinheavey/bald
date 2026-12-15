"""Pinned commit series for the incremental replays.

A series is a range of first-parent commits a replay builds and links one
by one (`bench-incremental-windows.py --series` for the Debug LLVM tree,
`bench-incremental-windows-apps.py --series` for an application, and
`bench-incremental-series.py --series` for a Cargo build on Linux or
macOS). Each names its base and head commits and how many first-parent
commits lie between them, so a later run replays exactly the same steps: `resolve`
fetches what a shallow checkout lacks and refuses a range that does not
match.
"""
from __future__ import annotations

from pathlib import Path
import subprocess

SERIES = {
    # LLVM release/22.x from 22.1.1 to 22.1.8 through the Debug clang.exe
    # replay tree (performance-notes.md, "PE relinks of real commits").
    'llvm-22.1': {
        'script': 'llvm',
        'base': 'fef02d48c08db859ef83f84232ed78bd9d1c323a',
        'head': 'ca7933e47d3a3451d81e72ac174dcb5aa28b59d1',
        'commits': 141,
        'fetch': 'release/22.x',
    },
    # Godot's 4.4 branch after 4.4.1-stable, the editor the corpus captures
    # ("PE commit series (Godot 4.4 ...)").
    'godot-4.4': {
        'script': 'apps', 'app': 'godot',
        'base': '49a5bc7b616bd04689a2c89e89bda41f50241464',
        'head': 'fe314e266d45a3f9495e1fe5278cfe5797141552',
        'commits': 38,
        'fetch': '4.4',
    },
    # Blender's 4.5 release branch after 4.5.3, the captured release.
    'blender-4.5': {
        'script': 'apps', 'app': 'blender',
        'base': '67807e1800cc48cc7bff3c793525e1179a4d64ca',
        'head': 'e74d3bb6406b7c4defc88f4dd82ac65de5fbb295',
        'commits': 60,
        'fetch': 'blender-v4.5-release',
    },
    # CMake's Debug build (/ZI objects, /INCREMENTAL) over the 3.31
    # maintenance releases up to the captured v3.31.12.
    'cmake-debug-3.31': {
        'script': 'apps', 'app': 'cmake-debug',
        'base': 'ca626022f51036b22550bce91b2149547645e101',
        'head': '6acf7153156bb45038be62e79a32ed5a6ea2d00e',
        'commits': 14,
        'fetch': 'v3.31.12',
    },
    # ruff's Cargo dev builds over the 30 commits before the captured
    # 0.14.9 (every step compiles once per arm).
    'ruff-0.14.9': {
        'script': 'apps', 'app': 'ruff',
        'base': '2dd412c89ae59b19708d4f43e879f5c16c50e6b2',
        'head': '3f63ea4b504d50eaf3c479de68e4017d2434a160',
        'commits': 30,
        'fetch': '0.14.9',
    },
    # ruff's main branch over 100 first-parent commits in December 2026, a
    # Cargo dev build of the `ruff` binary on Linux or macOS
    # (bench-incremental-series.py). The check lints ruff's own fixtures
    # with every rule.
    'ruff-2026-12': {
        'script': 'cargo',
        'repository': 'https://github.com/astral-sh/ruff',
        'base': '2a2d684a0a9d719c85b57705c2c3735170e4468d',
        'head': 'd35cb70b5c9371590e9b3ceb19c5b10421ea0464',
        'commits': 100,
        'fetch': 'main',
        'build': ['build', '--bin', 'ruff', '-p', 'ruff'],
        'binary': 'ruff',
        'check': ['check', '--isolated', '--no-cache', '--select', 'ALL', '--preview', '--exit-zero',
                  '--output-format', 'concise', 'crates/ruff_linter/resources/test/fixtures'],
    },
    # rust-analyzer's master over 100 merges in December 2026 (dev profile,
    # `debug = 1`, a binary of about 490 MB). The checks highlight and
    # parse two of its own sources.
    'rust-analyzer-2026-12': {
        'script': 'cargo',
        'repository': 'https://github.com/rust-lang/rust-analyzer',
        'base': '5bb92100eca3380488166e05b1bf4c9d2600cd5f',
        'head': '1954aeb28d461e53475d553cc1a6dd46847be8f8',
        'commits': 100,
        'fetch': 'master',
        'build': ['build', '--bin', 'rust-analyzer', '-p', 'rust-analyzer'],
        'binary': 'rust-analyzer',
        'check': [{'args': ['highlight'], 'stdin': 'crates/syntax/src/ast/make.rs'},
                  {'args': ['parse'], 'stdin': 'crates/hir-ty/src/infer/expr.rs'}],
    },
    # typst's main branch over 100 commits in December 2026 (dev profile
    # with full debug information, a binary of about 1 GB). The check
    # compiles scripts/series-checks/typst.typ to SVG.
    'typst-2026-12': {
        'script': 'cargo',
        'repository': 'https://github.com/typst/typst',
        'base': 'cad66a6c688635bda6f93e8619f166c7700b8fed',
        'head': '1af45c6794f447ea298468aaf4fe651997987d3d',
        'commits': 100,
        'fetch': 'main',
        'build': ['build', '--bin', 'typst', '-p', 'typst-cli'],
        'binary': 'typst',
        'check': [{'args': ['compile', '--format', 'svg', '-', '-'], 'stdin': '@series-checks/typst.typ'}],
    },
    # CMake's master over 100 merges in December 2026: a Debug (-g) build
    # of the `cmake` binary with Clang and Ninja. The checks print the full
    # help and run scripts/series-checks/cmake.cmake.
    'cmake-2026-12': {
        'script': 'cmake',
        'repository': 'https://github.com/Kitware/CMake',
        'base': '61a2bd8a8736861f39379bb2b3cbb7a23454a14b',
        'head': '1223847d21bc06d60e13312dab1ad1f467b9611d',
        'commits': 100,
        'fetch': 'master',
        'configure': ['-DCMAKE_BUILD_TYPE=Debug', '-DBUILD_TESTING=OFF'],
        'target': 'cmake',
        'binary': 'cmake',
        'check': [['--help-full'], ['-P', '@series-checks/cmake.cmake']],
    },
}


def git(source: Path, *arguments: str, check: bool = True) -> subprocess.CompletedProcess:
    return subprocess.run(['git', '-C', str(source), *arguments], capture_output=True, text=True, check=check)


def present(source: Path, commit: str) -> bool:
    return git(source, 'cat-file', '-e', f'{commit}^{{commit}}', check=False).returncode == 0


def resolve(name: str, source: Path, script: str) -> str:
    """The series' `BASE..HEAD`, fetched into `source` if missing and
    checked against its recorded first-parent count."""
    series = SERIES[name]
    if series['script'] != script:
        raise ValueError(f'series {name} is for the {series["script"]} replay')
    if series['head'] is None or series['commits'] is None:
        raise ValueError(f'series {name} is not pinned yet: record its head and commit count')
    base, head = series['base'], series['head']
    if not (present(source, base) and present(source, head)):
        # A shallow clone: deep enough from the head to reach the base.
        depth = str(series['commits'] + 64)
        git(source, 'fetch', '--quiet', '--depth', depth, 'origin', series['fetch'])
        if not present(source, head):
            git(source, 'fetch', '--quiet', '--depth', depth, 'origin', head)
        if not present(source, base):
            git(source, 'fetch', '--quiet', '--deepen', depth, 'origin', series['fetch'])
    count = int(git(source, 'rev-list', '--first-parent', '--count', f'{base}..{head}').stdout)
    if count != series['commits']:
        raise ValueError(f'series {name}: {count} first-parent commits from base to head, not {series["commits"]}')
    return f'{base}..{head}'


# Arms that run Bald, and which Bald: `--baseline` adds `baseline-*` twins
# of the `bald-*` arms, linked by the baseline binary in turn with them.
BALD_ARMS = ('bald-incremental', 'bald-full', 'baseline-incremental', 'baseline-full')


def with_baseline(arms: list[str]) -> list[str]:
    """`arms` and, for each Bald arm, its baseline twin."""
    return arms + [arm.replace('bald-', 'baseline-', 1) for arm in arms if arm.startswith('bald-')]


def mode(arm: str) -> str:
    """The `bald-*` arm whose link options a Bald or baseline arm takes."""
    return arm.replace('baseline-', 'bald-', 1)


def paired(steps: list[dict]) -> list[str]:
    """For each mode with both Bald and the baseline: their totals over the
    steps both linked (step 0, the full link that starts a series, apart),
    and the median of the steps' ratios."""
    lines = []
    for suffix in ('incremental', 'full'):
        pairs = [(step['links'][f'bald-{suffix}']['seconds'], step['links'][f'baseline-{suffix}']['seconds'])
                 for step in steps[1:]
                 if f'bald-{suffix}' in step.get('links', {}) and f'baseline-{suffix}' in step.get('links', {})]
        if not pairs:
            continue
        ratios = sorted(candidate / baseline for candidate, baseline in pairs)
        middle = len(ratios) // 2
        median = ratios[middle] if len(ratios) % 2 else (ratios[middle - 1] + ratios[middle]) / 2
        candidate, baseline = sum(p[0] for p in pairs), sum(p[1] for p in pairs)
        lines.append(f'PAIRED {suffix}: bald {candidate:.3f}s, baseline {baseline:.3f}s over {len(pairs)} links; '
                     f'total ratio {candidate / baseline:.3f}, median step ratio {median:.3f}')
    return lines
