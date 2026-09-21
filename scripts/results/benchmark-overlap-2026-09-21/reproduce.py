"""Reproduce overlap evidence; no linker timings or external captures required."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[3]
RESULTS = ROOT / 'scripts/results'
CANDIDATES = (
    'gp-pairs-4096', 'gp-pairs-512', 'gp-pairs-16384', 'archive-256-25pct',
    'core-archive-25pct', 'core-archive-1pct', 'core-archive-100pct',
    'core-dense', 'dense', 'core-gc-heavy', 'mostly-dead',
    'core-many-small', 'many-small', 'core-shared-memory', 'shared-memory',
)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def historical_evidence():
    reports = []
    for path in sorted(RESULTS.glob('many-core-*/*summary.json')):
        report = json.loads(path.read_text())
        if not isinstance(report, dict) or report.get('backend') not in ('wasm', 'riscv'):
            continue
        rows = [row for row in report.get('comparisons', []) if row['case'] in CANDIDATES]
        if not rows:
            continue
        reports.append({
            'source': str(path.relative_to(ROOT)), 'sha256': digest(path),
            'classifications': {name: dict(Counter(row['classification'] for row in rows
                                                   if row['case'] == name))
                                for name in CANDIDATES if any(row['case'] == name for row in rows)},
            'losses': [row for row in rows if row['classification'] == 'loss'],
            'guard_failures': [failure for failure in report.get('failures', [])
                               if any(name in str(failure) for name in CANDIDATES)],
        })
    return reports


def input_overlap():
    path = RESULTS / 'ext4-qualification-2026-09-20/mold-primary.json.gz'
    rows = json.loads(gzip.decompress(path.read_bytes()))['results']
    siblings = {}
    for row in rows:
        if row['project_id'] == 'ripgrep-all':
            name = row['binary'].rsplit('-', 1)[0]
            siblings[name] = {identity['sha256']: identity['bytes']
                              for filename, identity in row['a_invocation']['input_files'].items()
                              if filename.endswith(('.o', '.a', '.rlib', '.bc'))}
    result = []
    for a, b in (('rga', 'rga_fzf'), ('rga', 'rga_preproc')):
        left, right = siblings[a], siblings[b]
        union = left | right
        result.append({'a': a, 'b': b, 'shared_input_byte_fraction':
                       sum(left[key] for key in left.keys() & right.keys()) / sum(union.values())})
    return {'source': str(path.relative_to(ROOT)), 'sha256': digest(path), 'pairs': result}


def compile_shapes(clang):
    """Default-scale sources from prepare-wasm-benchmarks / wasm-backlog-corpus.

    Recompile both on one recorded compiler to test their parsing regimes,
    not to claim byte identity with externally retained historical captures.
    """
    with tempfile.TemporaryDirectory(prefix='bald-overlap-') as temporary:
        directory = Path(temporary)
        tasks = []
        for i in range(100):
            tasks.append(('core-many-small', str(i), f'int member{i}(void){{return {i+1};}}', '-O2'))
        root = '\n'.join(f'extern int member{i}(void);' for i in range(100))
        root += '\nint result(void){return ' + '+'.join(f'member{i}()' for i in range(100)) + ';}'
        tasks.append(('core-many-small', 'root', root, '-O2'))
        for unit in range(8):
            source = '\n'.join(f'volatile int d{unit}_{i}={i}; __attribute__((noinline)) '
                               f'int f{unit}_{i}(void){{return d{unit}_{i};}}' for i in range(256))
            source += f'\nint unit{unit}(void){{return ' + '+'.join(f'f{unit}_{i}()' for i in range(256)) + ';}'
            tasks.append(('core-dense', str(unit), source, '-O2'))
        root = '\n'.join(f'extern int unit{i}(void);' for i in range(8))
        root += '\nint result(void){return ' + '+'.join(f'unit{i}()' for i in range(8)) + ';}'
        tasks.append(('core-dense', 'root', root, '-O2'))
        for family, units, count in (('many-small', 256, 32), ('dense', 8, 2000)):
            for unit in range(units):
                lines = []
                for i in range(count):
                    previous = f'f{unit}_{i-1}()' if i else '0'
                    lines.append(f'int d{unit}_{i}={i}; __attribute__((noinline)) '
                                 f'int f{unit}_{i}(void){{return d{unit}_{i}+{previous};}}')
                if unit == 0:
                    lines.extend(f'extern int f{other}_{count-1}(void);' for other in range(1, units))
                    lines.append('int result(void){return ' + '+'.join(f'f{other}_{count-1}()' for other in range(units)) + ';}')
                tasks.append((family, str(unit), '\n'.join(lines), '-O1'))

        def compile_one(task):
            family, name, source, optimization = task
            path = directory / f'{family}-{name}.c'
            path.write_text(source + '\n')
            obj = path.with_suffix('.o')
            subprocess.run([clang, '--target=wasm32', optimization, '-ffunction-sections',
                            '-fdata-sections', '-c', str(path), '-o', str(obj)],
                           check=True, capture_output=True)
            return family, obj.stat().st_size

        with ThreadPoolExecutor(max_workers=8) as pool:
            sizes = list(pool.map(compile_one, tasks))
        return {'compiler': clang, 'compiler_sha256': digest(Path(clang)),
                'version': subprocess.check_output([clang, '--version'], text=True).splitlines()[0],
                'parse_threshold_bytes': 256 * 1024,
                'families': {family: {'object_count': sum(f == family for f, _ in sizes),
                                      'input_bytes': sum(n for f, n in sizes if f == family)}
                             for family in ('core-many-small', 'many-small', 'core-dense', 'dense')}}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--clang', default='clang-18')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    clang = shutil.which(args.clang)
    if clang is None:
        parser.error('a Wasm-capable Clang is required')
    evidence = {'scope': 'historical warnings and freshly compiled input shapes; no new timing claims',
                'reports': historical_evidence(), 'application_overlap': input_overlap(),
                'compiled_shapes': compile_shapes(clang)}
    args.output.write_text(json.dumps(evidence, indent=2) + '\n')
    print(json.dumps(evidence['compiled_shapes'], indent=2))
