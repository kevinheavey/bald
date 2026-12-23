#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
# /// script
# requires-python = ">=3.13"
# dependencies = ["pyyaml==6.0.2", "zstandard==0.23.0"]
# ///
"""Check Bald's links of large Mach-O programs with the proved image checkers.

    scripts/difftest-macho-apps.py WORK [CASE ...] [--bald PATH] [--variant NAME ...]

Runs on Linux and needs no Apple file. Each CASE is a captured macOS link (see
scripts/README.md#mach-o-captures), fetched into WORK, or an x86-64 program
that scripts/macho_app_sources.py builds there. Two runs can share WORK if they
check different programs. Rust captures need the aarch64-apple-darwin target of
the toolchain they name: 1.99.0, or 1.100.0 for bald-1.0.0-debug, which is
4 GiB and only checked when named.

The SDK is replaced by stubs (scripts/macho_stubs.py) that export what the
program leaves undefined, and what its C++ objects define weakly and Apple's
libc++ exports as well. The pinned LLD and Bald then link it. MachoLinkImageMain
and MachoLinkRuntimeMain (clanker-docs/macho-image-check.md,
clanker-docs/macho-runtime.md) check both files, and the two reports are
compared: libraries, imports, exports, initializers, thread-locals and the
unwind rows of each named function.

A variant adds options to the link, for example `icf` or `stripped`. The run
fails if a linker refuses the program, if Bald's file is rejected, or if the reports
differ. `ok alone` means that only LLD's file was rejected, so that nothing was
compared.
"""
from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import time

import bench_env
import macho_app_sources
import macho_stubs
from reference_lld import reference_lld

ROOT = Path(__file__).resolve().parent.parent
SCRIPTS = ROOT / 'scripts'
CAPTURES = ('clang-21', 'clang-tblgen', 'llvm-tblgen', 'lld', 'opt', 'libLLVM.dylib', 'swift-format',
            'rg-debug', 'rg-release', 'ruff-debug', 'ruff-release', 'typst-debug', 'typst-release',
            'ra-debug', 'ra-release')
# Published with their stubs, as scripts/bench-linux-cross.py replays them.
WORKLOADS = ('cpp_thread', 'objc', 'objc_cat', 'openssl', 'sqlite', 'swift', 'zstd')
RUST_CHANNEL = re.search(r'channel = "([^"]+)"', (ROOT / 'rust-toolchain.toml').read_text()).group(1)
VARIANTS = {
    'plain': [],
    'icf': ['--icf=all'],
    # With every member loaded, both linkers keep the same copy of a weak function, and so strip the same code.
    'dead': ['-all_load', '-dead_strip'],
    'opcodes': ['-no_fixup_chains'],
    'all-load': ['-all_load'],
    'stripped': ['-S', '-x'],
    'eh-frame': ['-keep_dwarf_unwind'],
}
# Names Apple's libc++ exports weakly, so that a program's own copies are coalesced with them.
LIBCXX_WEAK = re.compile(r'__ZN?K?(?:n[wa]|d[la]|T?[IVS]?N?K?St3__1)')
RUST_NAME = re.compile(r'__R|__ZN.*17h[0-9a-f]{16}E|_anon\.|.*\.llvm\.')
LIBRARY_OF = (
    ('libc++', re.compile(r'__Z|___cxa_|___gxx_|___dynamic_cast')),
    ('CoreFoundation', re.compile(r'_k?CF|___CF')),
    ('Foundation', re.compile(r'_OBJC_(?:META)?CLASS_\$_NS|_NS')),
    ('CoreServices', re.compile(r'_FSEvent|_LS')),
    ('Security', re.compile(r'_k?Sec|_SSL')),
    ('libobjc', re.compile(r'_objc_|__objc_|_OBJC_')),
    ('libswiftCore', re.compile(r'_\$sS|_swift_|__swift')),
    ('libiconv', re.compile(r'_iconv|_libiconv')),
    ('libzstd', re.compile(r'_ZSTD_')),
    ('libxml2', re.compile(r'_xml')),
    ('libedit', re.compile(r'_el_|_history')),
    ('libz', re.compile(r'_(?:deflate|inflate|crc32|compress|uncompress|adler32|zError|zlib)')),
)


def run(argv, **kwargs) -> subprocess.CompletedProcess:
    return subprocess.run(list(map(str, argv)), capture_output=True, text=True, **kwargs)


def fetch(name: str, work: Path) -> Path:
    if not (work / name).is_dir():
        # The host files that differ are the ones replaced here.
        subprocess.run([sys.executable, SCRIPTS / 'artifacts.py', 'fetch', name, '--platform', 'macos-arm64',
                        '--root', work, '--allow-host-differences'], check=True, stdout=subprocess.DEVNULL)
    return work / name


class Sdk:
    """Stub libraries, found by the paths and names the link asks for."""

    def __init__(self, root: Path, target: str):
        self.root, self.target = root, target
        self.symbols: dict[str, set[str]] = {'libSystem': set()}
        self.weak: set[str] = set()
        self.write()

    def path(self, library: str) -> Path:
        if library.startswith('lib'):
            return self.root / f'usr/lib/{library}.tbd'
        return self.root / f'System/Library/Frameworks/{library}.framework/{library}.tbd'

    def require(self, library: str) -> str:
        library = {'libc': 'libSystem', 'libm': 'libSystem'}.get(library, library)
        self.symbols.setdefault(library, set())
        return library

    def add(self, names: set[str]) -> None:
        for name in names:
            library = next((lib for lib, pattern in LIBRARY_OF
                            if lib in self.symbols and pattern.match(name)), 'libSystem')
            self.symbols[library].add(name)

    def write(self) -> None:
        for library, names in self.symbols.items():
            path = self.path(library)
            path.parent.mkdir(parents=True, exist_ok=True)
            install = {'libSystem': '/usr/lib/libSystem.B.dylib', 'libc++': '/usr/lib/libc++.1.dylib'}.get(
                library, '/' + str(path.relative_to(self.root).with_suffix('.dylib' if library.startswith('lib') else '')))
            entry: dict = {'targets': [self.target]}
            weak = {n for n in names if LIBCXX_WEAK.match(n)} | self.weak if library == 'libc++' else set()
            if names - weak:
                entry['symbols'] = sorted(names - weak)
            if weak:
                entry['weak-symbols'] = sorted(weak)
            document = {'tbd-version': '4', 'targets': [self.target], 'install-name': install,
                        'current-version': '1300', 'exports': [entry]}
            path.write_text(macho_stubs.render([document]), encoding='utf-8')
        for alias in ('libc', 'libm'):
            shutil.copyfile(self.path('libSystem'), self.path(alias))


def captured_arguments(case: Path, sdk: Sdk, toolchain: Path) -> list[str]:
    """The captured arguments with every Apple and Mac path replaced."""
    result, words = [], iter((case / 'links/exe.args').read_text().splitlines())
    for word in words:
        if word == '-lto_library':
            next(words)
        elif word == '-demangle':
            pass  # stubs need the names as written
        elif word == '-syslibroot':
            next(words)
            result += [word, str(sdk.root)]
        elif word == '-rpath':
            result += [word, next(words)]
        elif word == '-framework':
            result += [word, sdk.require(next(words))]
        elif word.startswith('-l'):
            sdk.require('lib' + word[2:])
            result.append(word)
        elif word.startswith(('-L/Applications', '-F/Applications', '-L/usr/local')):
            pass
        elif word.endswith(('.tbd', 'libzstd.dylib')):
            result.append(str(sdk.path(sdk.require(Path(word).stem))))
        elif word.startswith('/Applications/'):
            found = toolchain / Path(word).name
            if not found.is_file():
                raise SystemExit(f'{word} is not in the published workloads')
            result.append(str(found))
        elif found := re.search(r'/\.rustup/toolchains/([\d.]+)-aarch64-apple-darwin/(.*)', word):
            sysroot = run(['rustup', 'run', found[1], 'rustc', '--print', 'sysroot'], cwd=ROOT).stdout.strip()
            result.append(('-L' if word.startswith('-L') else '') + f'{sysroot}/{found[2]}')
        else:
            result.append(word)
    return result


def definitions(arguments: list[str]) -> Counter:
    """How many objects of the link define each name."""
    files = {a: None for a in arguments if a.endswith(('.o', '.a', '.rlib'))}
    return Counter(run(['llvm-nm', '--just-symbol-name', '--quiet', '--defined-only', *files]).stdout.split())


def prepare(name: str, work: Path) -> tuple[list[str], Sdk | None]:
    """The arguments of a link that needs only files under `work` and the Rust toolchain."""
    if name in WORKLOADS:
        directory = fetch(f'{name}-macho-arm64', work)
        recorded = json.loads((directory / 'workload.json').read_text())['arguments']
        words = [w for w in recorded if w != '-demangle']
        at = words.index('-o')
        del words[at:at + 2]
        return [str(directory / w) if w.startswith('inputs/') else
                w[:2] + str(directory / w[2:]) if w[2:].startswith('inputs/') else w for w in words], None
    if name in macho_app_sources.SOURCES:
        sdk = Sdk(work / 'objects' / f'{name}-sdk', 'x86_64-macos')
        arguments = macho_app_sources.build(name, work, RUST_CHANNEL)
        for flag, value in zip(arguments, [*arguments[1:], '']):
            if flag == '-framework':
                sdk.require(value)
            elif flag.startswith('-l'):
                sdk.require('lib' + flag[2:])
        # Linkers sign only arm64 images unless asked.
        return ['-syslibroot', str(sdk.root), '-adhoc_codesign', *arguments], sdk
    case = fetch(name, work)
    toolchain = work / 'toolchain'
    toolchain.mkdir(exist_ok=True)
    for archive in fetch('swift-macho-arm64', work).rglob('*.a'):
        shutil.copyfile(archive, toolchain / archive.name)
    sdk = Sdk(case / 'sdk', 'arm64-macos')
    return captured_arguments(case, sdk, toolchain), sdk


def supply(sdk: Sdk, command: list) -> None:
    """Add what the reference finds undefined to the stubs, until its link has everything."""
    while (result := run(command)).returncode:
        libraries = {('lib' + n) for n in re.findall(r'library not found for -l(\S+)', result.stderr)}
        libraries |= set(re.findall(r'framework not found for -framework (\S+)', result.stderr))
        missing = macho_stubs.undefined_symbols(result.stderr) - set().union(*sdk.symbols.values())
        if not missing and not libraries - set(sdk.symbols):
            return
        for library in libraries:
            sdk.require(library)
        sdk.add(missing)
        sdk.write()


def checkers(work: Path) -> Path:
    directory = work / 'lean'
    if not (directory / 'MachoLinkRuntimeMain').is_file():
        directory.mkdir(exist_ok=True)
        subprocess.run([sys.executable, SCRIPTS / 'compile-lean.py', '--deps', '--opt', '3', '--exe', 'MachoLinkImageMain',
                        '--exe', 'MachoLinkRuntimeMain', 'MachoLinkRuntimeMain'], check=True, cwd=ROOT / 'verification',
                       env={**os.environ, 'LEAN_PATH': str(directory)}, stdout=subprocess.DEVNULL)
    return directory


def check(tool: Path, *arguments) -> tuple[list[list[str]], str | None, float]:
    """The checker's report, its complaint, and the seconds it took."""
    begin = time.monotonic()
    result = run([tool, *arguments], preexec_fn=lambda: resource.setrlimit(
        resource.RLIMIT_STACK, (resource.getrlimit(resource.RLIMIT_STACK)[1],) * 2))
    seconds = time.monotonic() - begin
    if result.returncode:
        return [], (result.stderr.strip() or f'exit {result.returncode}')[-600:], seconds
    return [line.split('\t') for line in result.stdout.splitlines()], None, seconds


def summary(image: list[list[str]], runtime: list[list[str]]) -> dict[str, Counter]:
    """What two linkers must agree on, whatever addresses they choose."""
    libraries = [line[2] for line in image if line[0] == 'library']

    def origin(text: str) -> str:
        return libraries[int(text)] if text.isdigit() else text

    names = sorted((int(line[6], 16), line[1]) for line in image if line[0] == 'symbol' and line[4] == 'inside')
    at = 0
    facts: dict[str, Counter] = {key: Counter() for key in (
        'libraries', 'imports', 'exports', 'strong', 'platforms', 'initializers', 'threads', 'unwind', 'symbols')}
    exported = {}
    for line in image:
        match line:
            case ['library', loading, name, *_]:
                facts['libraries'][loading, name] += 1
            case ['pointer', _, stage, auth, 'bind', where, name, addend, optional]:
                if name == 'dyld_stub_binder':
                    continue  # only for lazy binding, which Bald does not use
                facts['imports'][name, origin(where), addend != '0', optional] = 1
            case ['export', name, weak, kind, *rest]:
                exported[name] = kind
                facts['exports'][name, weak, kind] += 1
            case ['strong', name]:
                facts['strong'][name] += 1
            case ['platform', *rest]:
                facts['platforms'][tuple(rest)] += 1
            case ['initializer', address]:
                facts['initializers']['count'] += 1
            case ['symbol', name, flags, desc, kind, *_]:
                if flags.startswith('e') and kind != 'undefined':
                    facts['symbols'][name, flags, kind] += 1
    for line in runtime:
        words = line[0].split()
        if words[0] == 'thread':
            facts['threads']['count'] += 1
        elif words[0] == 'unwind':
            start, stop, encoding = map(int, words[1:4])
            personality, lsda, program = words[4:7]
            program = re.sub('(00)+$', '', program)  # DW_CFA_nop, for alignment
            # The low bits of a frame's row are its offset in this file's __eh_frame.
            kind = encoding & 0x0f000000
            shape = hex(kind) if program != '-' else hex(encoding & 0x0fffffff)
            while at < len(names) and names[at][0] < start:
                at += 1
            # Functions that unwind alike share a row, so look up each name.
            while at < len(names) and names[at][0] < stop:
                facts['unwind'][names[at][1], shape, personality != '-', lsda != '-', program] += 1
                at += 1
    return facts


def differences(reference: dict[str, Counter], candidate: dict[str, Counter], inputs: Counter,
                folded: bool) -> dict[str, dict]:
    # Linkers load archive members in different orders, so another copy of a weak function can win.
    # Clang derives names such as F.cold.1 from it. `-all_load` fixes the order.
    for table in (reference['unwind'], candidate['unwind']):
        for row in [row for row in table if inputs[row[0]] != 1 or inputs[row[0].split('.cold.')[0]] > 1]:
            del table[row]
    # A fold keeps one of two callers whose callees are alike. LLD even folds them if both callees are weak
    # exports, which dyld can replace one by one.
    for table, exports in ((reference['imports'], reference['exports']), (candidate['imports'], candidate['exports'])):
        if folded:
            own = {row[0] for row in exports}
            for row in [row for row in table if row[1] == 'weak' and row[0] in own]:
                del table[row]
    # Bald does not export Rust's mangled names from a program (clanker-docs/macho-image-check.md).
    for table in (reference['exports'], candidate['exports']):
        for row in [row for row in table if RUST_NAME.match(row[0])]:
            del table[row]
    # Like Apple's linker, Bald keeps all code of an object whose sections cannot be divided. LLD strips it.
    kept = {row[0] for row in reference['unwind']}
    for row in [row for row in candidate['unwind'] if row[0] not in kept]:
        del candidate['unwind'][row]
    # LLD can list a function twice, the second time without unwind information. libunwind then
    # finds the empty row. Bald keeps the object's row.
    lost = Counter({row[0]: n for row, n in reference['unwind'].items() if row[1] == '0x0'})
    empty = {row[0] for row in candidate['unwind'] if row[1] == '0x0'}
    for table in (reference['unwind'], candidate['unwind']):
        for row in [row for row in table if row[0] in lost.keys() - empty]:
            del table[row]
    result = {}
    for key in reference:
        less, more = reference[key] - candidate[key], candidate[key] - reference[key]
        if less or more:
            result[key] = {'lld': [sum(less.values()), sorted(map(str, less))[:8]],
                           'bald': [sum(more.values()), sorted(map(str, more))[:8]]}
    return result


def link(linker: Path, arguments: list[str], output: Path) -> tuple[float, str]:
    output.unlink(missing_ok=True)
    begin = time.monotonic()
    result = run([linker, *arguments, '-o', output], env=bench_env.cold_link_environment())
    if result.returncode or not output.is_file():
        errors = [line for line in result.stderr.splitlines() if 'error' in line.lower()]
        raise RuntimeError(f'exit {result.returncode}: ' + ' | '.join(errors[:4] or [result.stderr[-1000:]])[:1000])
    return time.monotonic() - begin, result.stderr


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('work', type=Path)
    parser.add_argument('cases', nargs='*', default=[*WORKLOADS, *CAPTURES, *macho_app_sources.SOURCES])
    parser.add_argument('--bald', type=Path, default=ROOT / 'target/release/bald')
    parser.add_argument('--variant', action='append', choices=VARIANTS, help='default: plain')
    parser.add_argument('--keep', action='store_true', help='keep the linked files and reports')
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    tools = checkers(work)
    # Lean's own Clang has no headers.
    lean = subprocess.check_output(['lean', '--print-prefix'], cwd=ROOT / 'verification', text=True).strip()
    os.environ['PATH'] = os.pathsep.join(d for d in os.environ['PATH'].split(os.pathsep)
                                         if Path(d).resolve() != Path(lean, 'bin').resolve())
    flavor = work / 'bin'
    flavor.mkdir(exist_ok=True)
    bald = flavor / 'ld64.lld'
    if bald.resolve() != (target := args.bald.resolve(strict=True)):
        bald.unlink(missing_ok=True)
        bald.symlink_to(target)
    linkers = {'lld': Path(reference_lld('ld64.lld')), 'bald': bald}
    bad = 0
    for name in args.cases:
        arguments, sdk = prepare(name, work)
        inputs = definitions(arguments)
        if sdk:
            if 'libc++' in sdk.symbols:
                sdk.weak = {n for n in inputs if LIBCXX_WEAK.match(n)}
            sdk.write()
        for variant in args.variant or ['plain']:
            facts, notes, failed = {}, [], False
            options = [*arguments, *VARIANTS[variant]]
            if '-all_load' in options and not sdk:
                # The published stubs hold only what the ordinary link needs.
                options += ['-undefined', 'dynamic_lookup']
            if sdk:
                probe = work / f'{name}.{variant}.probe'
                supply(sdk, [linkers['lld'], *options, '--error-limit=0', '-o', probe])
                probe.unlink(missing_ok=True)
            for linker, program in linkers.items():
                output = work / f'{name}.{variant}.{linker}'
                try:
                    seconds, _ = link(program, options, output)
                except RuntimeError as error:
                    if linker == 'lld':
                        notes.append(f'LLD refuses it: {error}')
                        failed = True
                        break
                    print(f'{name} {variant}: bald fails: {error}', flush=True)
                    failed = True
                    continue
                # A file of 600 MiB takes 7 GiB of memory to check.
                with ThreadPoolExecutor(1 if output.stat().st_size >> 28 else 2) as pool:
                    image = pool.submit(check, tools / 'MachoLinkImageMain', '--dump', output)
                    runtime = pool.submit(check, tools / 'MachoLinkRuntimeMain', output, '--signed')
                    (seen, image_error, image_time), (tables, runtime_error, runtime_time) = image.result(), runtime.result()
                notes.append(f'{linker} {output.stat().st_size >> 20} MiB, link {seconds:.1f} s, '
                             f'checks {image_time:.1f} and {runtime_time:.1f} s')
                for error in (image_error, runtime_error):
                    if error:
                        failed |= linker == 'bald'
                        print(f'{name} {variant}: {linker} rejected: {error}', flush=True)
                if not image_error and not runtime_error:
                    facts[linker] = summary(seen, tables)
                if not args.keep:
                    output.unlink()
            if len(facts) == 2:
                for key, difference in differences(facts['lld'], facts['bald'], inputs, variant == 'icf').items():
                    failed = True
                    print(f'{name} {variant}: {key} differ: {json.dumps(difference)}', flush=True)
            bad += failed
            state = 'FAIL' if failed else 'ok' if len(facts) == 2 else 'ok alone'
            print(f"{state} {name} {variant}: {'; '.join(notes)}", flush=True)
    return min(bad, 1)


if __name__ == '__main__':
    sys.exit(main())
