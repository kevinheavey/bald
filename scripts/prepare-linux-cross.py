#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Prepare the Mach-O/PE workloads that scripts/bench-linux-cross.py replays.

    scripts/prepare-linux-cross.py WORK [--only NAME ...] [--objects 500]

A workload is a directory: `workload.json` (the linker flavor and its
arguments, with `{output}` for the output path) and `inputs/`, every file the
link reads. Paths in the arguments are relative to the directory, so a
workload can move between hosts.

Synthetic workloads are SDK-free dylibs/DLLs with a reachable chain of
functions and data. Application workloads cross-compile a pinned ripgrep with
the pinned Rust toolchain and record its final link through a shim: Mach-O
links ld64.lld against generated libSystem/libiconv stubs that export exactly
the symbols the program imports (no Apple SDK file is used); PE links
x86_64-w64-mingw32's GNU ld and records its arguments for ld.lld's MinGW driver.
The shim traces the files the link opens and mirrors them under `inputs/`.
On macOS, ripgrep links against the real SDK, and ld64's -dependency_info
lists the files in place of strace.
Real macOS links (C, C++, Objective-C, Swift) cannot be built here without
Apple's SDK; scripts/capture-macos-cross.py captures them on a Mac against
SDK stubs, and they are fetched from the captures-macos-arm64 release.
MSVC-target SQLite and zstd (lld-link flavor) are built from source here:
Microsoft's CRT and SDK cannot be redistributed, so it compiles against
Wine's MSVC-compatible headers and links Wine's import libraries (LGPL), from
a pinned libwine-dev package, plus a few-line stand-in for the static
`atexit` and `_fltused` of MSVC's runtime. The result runs under Wine.
The workloads built here are published in the captures-any release (see
scripts/publish-linux-cross.py) under a key of everything that builds them:
they are fetched when published for this key, and built otherwise (or with
--build).
Each prepared workload is replayed with its reference LLD, which must read
nothing outside the directory but the linker's own files. `workload.json`
also records the architecture and the symbol names the output of the linker
the build ran exports and imports, which bald's output must match: for MinGW
that is GNU ld, whose archive search order LLD's differs from.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import io
import json
import os
from pathlib import Path
import platform
import re
import shlex
import shutil
import subprocess
import sys
import tarfile
import tempfile
import urllib.request
import zipfile

import bench_manifest
import macho_stubs
from reference_lld import reference_lld
from script_support import load_script

ROOT = Path(__file__).resolve().parent.parent
BENCH = load_script('bench-linux-cross.py', 'linux_cross_bench')
RIPGREP = ('14.1.1', 'f77b8032dc584527975f34aa5a897d0ef5a785573fda778771a614ff9da501d9')  # crates.io cksum
# Reference linker per flavor; bald takes the same arguments.
REFERENCE = {'darwin': 'ld64.lld', 'link': 'lld-link', 'mingw': 'ld.lld'}
# Rust targets: the flavor of their recorded link and the workload's name.
RUST_TARGETS = {
    'aarch64-apple-darwin': ('darwin', 'ripgrep-macho-arm64'),
    'x86_64-pc-windows-gnu': ('mingw', 'ripgrep-mingw-x86_64'),
}
# Real macOS links captured on a Mac by scripts/capture-macos-cross.py, against SDK
# stubs; fetched from the captures-macos-arm64 release.
MACOS_CAPTURES = tuple(f'{name}-macho-arm64' for name in
                       ('objc', 'objc_cat', 'swift', 'cpp_thread', 'openssl', 'sqlite', 'zstd'))
SYNTHETIC = [('macho', 'x86_64', 'x86_64-apple-macos11'), ('macho', 'arm64', 'arm64-apple-macos11'),
             ('pe', 'x86_64', 'x86_64-pc-windows-msvc'), ('pe', 'arm64', 'aarch64-pc-windows-msvc')]
# Opened files a replay may read outside its directory: the process's own.
SYSTEM_PREFIXES = ('/etc/', '/proc/', '/sys/', '/dev/')


def run(argv, **kwargs):
    return subprocess.run(list(map(str, argv)), check=True, capture_output=True, text=True, **kwargs).stdout


def write_workload(directory: Path, flavor: str, arguments: list[str], output: str):
    record = {'flavor': flavor, 'arguments': arguments, 'output': output}
    (directory / 'workload.json').write_text(json.dumps(record, indent=1) + '\n')


# Synthetic workloads.

def synthetic(work: Path, objects: int, clang: str):
    for fmt, arch, target in SYNTHETIC:
        d = work / f'synthetic-{fmt}-{arch}'
        shutil.rmtree(d, ignore_errors=True)
        (d / 'inputs').mkdir(parents=True)
        export = '__declspec(dllexport) ' if fmt == 'pe' else ''
        sources = []
        for i in range(objects):
            src = d / 'inputs' / f's{i}.c'
            decl = f'extern int step{i+1}(int);' if i + 1 < objects else ''
            expr = f'step{i+1}(x + val{i})' if decl else f'x + val{i}'
            src.write_text(f'{decl}\nvolatile int val{i} = 1;\n{export}int step{i}(int x) {{ return {expr}; }}\n')
            sources.append(src)
        with ThreadPoolExecutor(max_workers=os.cpu_count() or 1) as pool:
            list(pool.map(lambda s: run([clang, '-target', target, '-O1', '-ffreestanding', '-c', s,
                                         '-o', s.with_suffix('.o')]), sources))
        for s in sources:
            s.unlink()
        objs = [f'inputs/s{i}.o' for i in range(objects)]
        if fmt == 'macho':
            arguments = ['-dylib', '-arch', arch, '-platform_version', 'macos', '11.0', '11.0',
                         '-o', '{output}', *objs]
            write_workload(d, 'darwin', arguments, 'out.dylib')
        else:
            arguments = ['/dll', '/noentry', '/nodefaultlib', '/machine:' + ('x64' if arch == 'x86_64' else 'arm64'),
                         '/out:{output}', *objs]
            write_workload(d, 'link', arguments, 'out.dll')
        check_self_contained(d, reference_lld(REFERENCE['darwin' if fmt == 'macho' else 'link']))
        print(f'prepared {d.name}', flush=True)


# The link shim: rustc runs it as its linker; for MinGW it runs the `ld` command GCC would.

STUBS = {'libSystem': '/usr/lib/libSystem.B.dylib', 'libiconv': '/usr/lib/libiconv.2.dylib'}


def write_stubs(root: Path, symbols: dict[str, set[str]]):
    lib = root / 'usr/lib'
    lib.mkdir(parents=True, exist_ok=True)
    for stem, install in STUBS.items():
        text = macho_stubs.synthetic(install, sorted(symbols.get(stem, ())), ['arm64-macos', 'x86_64-macos'])
        names_for = [stem] + (['libSystem.B', 'libc', 'libm', 'libpthread'] if stem == 'libSystem' else [])
        for name in names_for:
            (lib / f'{name}.tbd').write_text(text)


def shim():
    """Record one link: `argv` without the output, the files it opened, then succeed."""
    real, log = os.environ['SHIM_REAL'], Path(os.environ['SHIM_LOG'])
    argv = sys.argv[1:]
    if argv[:2] == ['-flavor', 'darwin']:
        argv = argv[2:]
    driver = os.environ.get('SHIM_DRIVER')
    if driver:
        # GCC: link with the `ld` command line it would run (minus its LTO plugin).
        lines = subprocess.run([driver, '-###', *argv], capture_output=True, text=True,
                               check=True).stderr.splitlines()
        collect = shlex.split(next(line for line in lines if line.split()[:1] and line.split()[0].endswith('/collect2')))
        argv, rest = [], iter(collect[1:])
        for arg in rest:
            if arg == '-plugin':
                next(rest)
            elif not arg.startswith('-plugin-opt='):
                argv.append(arg)
    stubs = os.environ.get('SHIM_STUBS')
    if stubs:
        # Mach-O: link against stubs that export exactly what the program imports.
        argv = ['-syslibroot', stubs, *argv]
        symbols: dict[str, set[str]] = {}
        write_stubs(Path(stubs), symbols)

        def add(missing: set[str]) -> bool:
            for name in missing:
                symbols.setdefault('libiconv' if name.startswith(('_iconv', '_libiconv')) else 'libSystem',
                                   set()).add(name)
            write_stubs(Path(stubs), symbols)
            return True
        macho_stubs.link_until_defined([real, *argv, '--error-limit=0'], add)
    trace = log.with_suffix(f'.{os.getpid()}.strace')
    code, stderr, inputs = traced_inputs([real, *argv], Path.cwd(), dict(os.environ), trace)
    trace.unlink(missing_ok=True)
    sys.stderr.write(stderr)
    if code == 0:
        # Copy the inputs now: rustc deletes its temporary objects after the link.
        snapshot = log.with_suffix(f'.{os.getpid()}')
        for path in filter(lambda p: not is_linker_own(p, real), inputs):
            target = snapshot / path.relative_to('/')
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(path, target)
        named = [m.group(2) if (m := PATH_OPTION.match(arg)) else arg for arg in argv]
        directories = [arg for arg in named if arg.startswith('/') and Path(arg).is_dir()]
        with log.open('a') as stream:
            stream.write(json.dumps({'cwd': os.getcwd(), 'argv': argv, 'snapshot': str(snapshot),
                                     'directories': directories}) + '\n')
    sys.exit(code)


def traced_inputs(command: list[str], cwd: Path, environment: dict, trace: Path) -> tuple[int, str, list[Path]]:
    """Run a Mach-O or PE link: its exit code, its stderr and the files it opened.

    On macOS, which has no strace, a Mach-O link lists what it read with
    ld64's -dependency_info."""
    if shutil.which('strace') or platform.system() != 'Darwin':
        return bench_manifest.trace_command_inputs(command, cwd=cwd, environment=environment, trace=trace)
    completed = subprocess.run([*command, '-dependency_info', str(trace)], cwd=cwd, env=environment,
                               stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
    inputs = []
    if completed.returncode == 0:
        # Records: an opcode byte, then a NUL-terminated path; 0x10 is an input file.
        for record in trace.read_bytes().split(b'\0'):
            if record[:1] == b'\x10':
                path = Path(os.path.normpath(cwd / os.fsdecode(record[1:])))
                if path.is_file():
                    inputs.append(path)
    trace.unlink(missing_ok=True)
    # The list names a library once, by one path; -lc and -lm find
    # libSystem's .tbd through symlinks beside it, which a replay needs too.
    resolved = {path.resolve() for path in inputs}
    for directory in {path.parent for path in inputs}:
        inputs += [entry for entry in directory.iterdir() if entry.is_symlink() and entry.resolve() in resolved]
    return completed.returncode, completed.stderr, sorted(set(inputs))


# Packaging a recorded link into a workload.

def is_linker_own(path: Path, linker: str) -> bool:
    """Whether the linker process reads `path` for itself, not as a link input."""
    return (path.is_relative_to(Path(shutil.which(linker) or linker).resolve().parent)
            or str(path).startswith(SYSTEM_PREFIXES) or '.so' in path.name)


PATH_OPTION = re.compile(r'^(-{1,2}[A-Za-z][A-Za-z0-9_-]*=?|/[a-z]+:)(/.+)$')


def relocate(argv: list[str], cwd: Path, directory: Path) -> tuple[list[str], Path]:
    """`argv` reading the copies under `directory/inputs` and writing `{output}`,
    and the path the recorded link wrote."""
    argv = list(argv)
    at = argv.index('-o') + 1
    built, argv[at] = Path(os.path.normpath(cwd / argv[at])), '{output}'

    def mirror(path: str) -> str | None:
        """The path inside the workload, if the link read it or it names a directory."""
        target = directory / 'inputs' / Path(os.path.normpath(cwd / path)).relative_to('/')
        return str(target.relative_to(directory)) if target.exists() else None

    arguments = []
    for arg in argv:
        match = PATH_OPTION.match(arg)
        if match and (inside := mirror(match.group(2))):
            arguments.append(match.group(1) + inside)
        elif not arg.startswith('-') and arg != '{output}' and (inside := mirror(arg)):
            arguments.append(inside)
        else:
            arguments.append(arg)
    return arguments, built


def package(record: dict, flavor: str, directory: Path, output_name: str, linker: str):
    shutil.rmtree(directory, ignore_errors=True)
    inputs = directory / 'inputs'
    shutil.move(record['snapshot'], inputs)
    for path in record['directories']:
        (inputs / Path(path).relative_to('/')).mkdir(parents=True, exist_ok=True)
    arguments, built = relocate(record['argv'], Path(record['cwd']), directory)
    write_workload(directory, flavor, arguments, output_name)
    check_self_contained(directory, linker, built)


def check_self_contained(directory: Path, linker: str, built: Path | None = None):
    """Replay with the reference linker; it must read only the workload and its own files.

    Records the interface bald must match: that of `built`, the output of the
    linker the build ran, else that of the replay."""
    record = json.loads((directory / 'workload.json').read_text())
    output = directory / record['output']
    command = [linker, *(a.replace('{output}', record['output']) for a in record['arguments'])]
    with tempfile.TemporaryDirectory() as tmp:
        code, stderr, opened = traced_inputs(command, directory, {'PATH': os.environ['PATH']}, Path(tmp) / 'trace')
    if code:
        raise SystemExit(f'{directory.name}: the reference replay failed:\n{stderr}')
    tools = (BENCH.llvm_tool('llvm-readobj'), BENCH.llvm_tool('llvm-nm'))
    arch, exports, imports = BENCH.interface(*tools, record['flavor'], built or output)
    output.unlink()
    record['interface'] = {'arch': arch, 'exports': exports, 'imports': imports}
    (directory / 'workload.json').write_text(json.dumps(record, indent=1) + '\n')
    outside = [p for p in opened if not p.is_relative_to(directory.resolve()) and not is_linker_own(p, linker)]
    if outside:
        raise SystemExit(f'{directory.name}: the replay reads outside the workload: {outside[:5]}')


def ripgrep(work: Path, targets: list[str]):
    version, checksum = RIPGREP
    source = work / 'sources' / f'ripgrep-{version}'
    if not source.is_dir():
        source.parent.mkdir(parents=True, exist_ok=True)
        with urllib.request.urlopen(f'https://static.crates.io/crates/ripgrep/ripgrep-{version}.crate') as reply:
            data = reply.read()
        if hashlib.sha256(data).hexdigest() != checksum:
            raise SystemExit(f'ripgrep-{version}.crate does not match its crates.io checksum')
        with tarfile.open(fileobj=io.BytesIO(data), mode='r:gz') as archive:
            archive.extractall(source.parent, filter='data')
    toolchain = (ROOT / 'rust-toolchain.toml').read_text()
    channel = re.search(r'channel = "([^"]+)"', toolchain).group(1)
    run(['rustup', 'target', 'add', '--toolchain', channel, *targets])
    shim_dir = work / 'shim'
    shim_dir.mkdir(parents=True, exist_ok=True)
    wrapper = shim_dir / 'link-shim'  # not 'ld': rustc infers the flavor from the name
    wrapper.write_text(f'#!/bin/sh\nexec {sys.executable} {Path(__file__).resolve()} --link-shim "$@"\n')
    wrapper.chmod(0o755)
    for target in targets:
        flavor, name = RUST_TARGETS[target]
        log = work / 'shim' / f'{target}.jsonl'
        log.unlink(missing_ok=True)
        env = dict(os.environ, RUSTUP_TOOLCHAIN=channel, CARGO_TARGET_DIR=str(work / 'target'),
                   SHIM_LOG=str(log), PYTHONPATH=str(ROOT / 'scripts'))
        if flavor == 'darwin':
            env['SHIM_REAL'] = reference_lld('ld64.lld')
            if platform.system() == 'Linux':
                env['SHIM_STUBS'] = str(work / 'shim' / 'macos-stubs')
            env['RUSTFLAGS'] = f'-C linker={wrapper} -C linker-flavor=ld64.lld'
        else:
            env['SHIM_REAL'] = shutil.which('x86_64-w64-mingw32-ld') or sys.exit('needs x86_64-w64-mingw32-ld')
            env['SHIM_DRIVER'] = 'x86_64-w64-mingw32-gcc'
            env['RUSTFLAGS'] = f'-C linker={wrapper}'
        # Force the final link even when the binary is up to date.
        subprocess.run(['cargo', 'clean', '--release', '--target', target, '-p', 'ripgrep'],
                       cwd=source, env=env, check=True, capture_output=True)
        subprocess.run(['cargo', 'build', '--release', '--locked', '--target', target],
                       cwd=source, env=env, check=True)
        records = [json.loads(line) for line in log.read_text().splitlines()]
        final = [r for r in records if Path(r['argv'][r['argv'].index('-o') + 1]).stem == 'rg']
        if len(final) != 1:
            raise SystemExit(f'{target}: expected one recorded rg link, found {len(final)}')
        package(final[0], flavor, work / name, 'rg' if flavor == 'darwin' else 'rg.exe',
                reference_lld(REFERENCE[flavor]))
        print(f'prepared {name}', flush=True)


# MSVC-target links from Wine's runtime (see the module docstring).
MSVC_WORKLOADS = ('sqlite-msvc-x86_64', 'zstd-msvc-x86_64')
WINE_DEV = ('http://archive.ubuntu.com/ubuntu/pool/universe/w/wine/libwine-dev_9.0~repack-4build3_amd64.deb',
            'b9599eb86a630087248394795cb09abe023745f1230057f9762e152f83101f0a')
SQLITE = ('https://www.sqlite.org/2025/sqlite-amalgamation-3500400.zip',
          '1d3049dd0f830a025a53105fc79fd2ab9431aea99e137809d064d8ee8356b032')
ZSTD = ('https://github.com/facebook/zstd/releases/download/v1.5.7/zstd-1.5.7.tar.gz',
        'eb33e51f49a15e023950cd7825ca74a4a2b43db8354825ac24fc1b7ee09e6fa3')
# Force-included where Wine's headers differ from MSVC's: MSVC defines no
# mode_t (zstd defines its own), Wine's <stdlib.h> lacks qsort_s, and Wine's
# <intrin.h> lacks the bit-scan intrinsics (Clang's, which declares them,
# clashes with Wine's <winnt.h>).
MSVC_COMPAT_HEADER = '''#include <sys/types.h>
#undef mode_t
#include <stddef.h>
__declspec(dllimport) void __cdecl qsort_s(void *, size_t, size_t,
                                           int (__cdecl *)(void *, const void *, const void *), void *);
unsigned char _BitScanForward(unsigned long *, unsigned long);
unsigned char _BitScanReverse(unsigned long *, unsigned long);
unsigned char _BitScanForward64(unsigned long *, unsigned long long);
unsigned char _BitScanReverse64(unsigned long *, unsigned long long);
'''
# What a real MSVC link gets from the static vcruntime/ucrt libraries and
# Wine's import libraries do not provide.
VCRUNTIME_STAND_IN = '''typedef void (__cdecl *_PVFV)(void);
int __cdecl _crt_atexit(_PVFV);
int __cdecl atexit(_PVFV function) { return _crt_atexit(function); }
int (__cdecl *__imp_atexit)(_PVFV) = atexit;
int _fltused = 0x9875;
'''
WINE_LIBRARIES = ('libucrtbase.a', 'libkernel32.a', 'libadvapi32.a', 'libuser32.a')


def download(url: str, checksum: str, path: Path) -> Path:
    """`url` at `path`, fetched once and checked against its pinned SHA-256."""
    if not path.is_file():
        path.parent.mkdir(parents=True, exist_ok=True)
        with urllib.request.urlopen(url) as reply:
            path.write_bytes(reply.read())
    if hashlib.sha256(path.read_bytes()).hexdigest() != checksum:
        path.unlink()
        raise SystemExit(f'{url} does not match its pinned checksum')
    return path


def msvc_toolchain(work: Path, clang: str) -> tuple[Path, list]:
    """Wine's import library directory, and the compiler options that build
    against Wine's MSVC-compatible headers as if they were MSVC's."""
    sources = work / 'sources'
    wine = sources / 'libwine-dev'
    if not (wine / 'usr').is_dir():
        deb = download(*WINE_DEV, sources / 'libwine-dev.deb')
        shutil.which('dpkg-deb') or sys.exit('needs dpkg-deb to unpack libwine-dev')
        run(['dpkg-deb', '-x', deb, wine])
    headers = wine / 'usr/include/wine/wine'
    compat = sources / 'msvc-compat'
    compat.mkdir(exist_ok=True)
    # Sources include <Windows.h>; Wine's headers are lower case.
    (compat / 'Windows.h').unlink(missing_ok=True)
    (compat / 'Windows.h').symlink_to(headers / 'windows/windows.h')
    (compat / 'msvc-compat.h').write_text(MSVC_COMPAT_HEADER)
    options = ['--target=x86_64-pc-windows-msvc', '-O2', '-g', '-nostdinc', '-isystem', compat,
               '-isystem', headers / 'msvcrt', '-isystem', headers / 'windows',
               '-isystem', Path(run([clang, '-print-resource-dir']).strip()) / 'include', '-include', 'msvc-compat.h']
    return wine / 'usr/lib/x86_64-linux-gnu/wine/x86_64-windows', options


def msvc_workload(work: Path, clang: str, name: str):
    """An MSVC-target program's /debug link against Wine's runtime."""
    sources = work / 'sources'
    if name == 'sqlite-msvc-x86_64':
        root = sources / 'sqlite-amalgamation-3500400'
        if not root.is_dir():
            with zipfile.ZipFile(download(*SQLITE, sources / 'sqlite.zip')) as archive:
                archive.extractall(sources)
        # SQLITE_OMIT_SEH: its structured exception handling needs MSVC
        # intrinsics Wine's headers do not declare.
        files, defines, entry, output = [root / 'shell.c', root / 'sqlite3.c'], ['-DSQLITE_OMIT_SEH'], 'wmain', 'sqlite3.exe'
    else:
        root = sources / 'zstd-1.5.7'
        if not root.is_dir():
            with tarfile.open(download(*ZSTD, sources / 'zstd.tar.gz')) as archive:
                archive.extractall(sources, filter='data')
        files = sorted([*root.glob('lib/*/*.c'), *root.glob('programs/*.c')])
        defines = ['-DZSTD_DISABLE_ASM', '-DXXH_NAMESPACE=ZSTD_', f'-I{root}/lib', f'-I{root}/lib/common']
        entry, output = 'main', 'zstd.exe'
    libraries, options = msvc_toolchain(work, clang)
    d = work / name
    shutil.rmtree(d, ignore_errors=True)
    (d / 'inputs').mkdir(parents=True)
    (d / 'inputs/vcruntime.c').write_text(VCRUNTIME_STAND_IN)
    units = [(path, '_'.join(path.relative_to(root).with_suffix('.obj').parts)) for path in files]
    units.append((d / 'inputs/vcruntime.c', 'vcruntime.obj'))
    with ThreadPoolExecutor() as pool:
        list(pool.map(lambda unit: run([clang, *options, *defines, '-c', unit[0], '-o', d / 'inputs' / unit[1]]),
                      units))
    (d / 'inputs/vcruntime.c').unlink()
    for library in WINE_LIBRARIES:
        shutil.copy2(libraries / library, d / 'inputs' / library)
    # /debug writes a PDB; /incremental:no because /debug otherwise implies
    # an incremental image, which lld-link does not build.
    arguments = ['/nologo', '/debug', '/incremental:no', '/subsystem:console', f'/entry:{entry}CRTStartup',
                 '/nodefaultlib', '/out:{output}', *(f'inputs/{obj}' for _, obj in units),
                 *(f'inputs/{library}' for library in WINE_LIBRARIES)]
    write_workload(d, 'link', arguments, output)
    check_self_contained(d, reference_lld('lld-link'))
    for pdb in d.glob('*.pdb'):
        pdb.unlink()
    print(f'prepared {d.name}', flush=True)


# Built here, and published under recipe_key() in the captures-any release.
PUBLISHED = (*(f'synthetic-{fmt}-{arch}' for fmt, arch, _ in SYNTHETIC),
             *(name for _, name in RUST_TARGETS.values()), 'sqlite-msvc-x86_64', 'zstd-msvc-x86_64')


def recipe_key(objects: int) -> str:
    """What the published workloads depend on: the scripts that build and
    record them, the pinned Rust toolchain and the synthetic object count."""
    digest = hashlib.sha256(f'objects={objects}'.encode())
    for path in (Path(__file__), ROOT / 'scripts/macho_stubs.py', ROOT / 'scripts/bench-linux-cross.py',
                 ROOT / 'rust-toolchain.toml'):
        digest.update(path.read_bytes())
    return digest.hexdigest()[:16]


def fetch_published(work: Path, name: str, key: str) -> bool:
    """Fetch `name` as published for `key`; False when it is not."""
    shutil.rmtree(work / name, ignore_errors=True)
    result = subprocess.run(['uv', 'run', '--script', ROOT / 'scripts/artifacts.py', 'fetch', name, '--kind', 'captures',
                             '--platform', 'any', '--root', work / name, '--key', key])
    if result.returncode == 3:  # artifacts.UNAVAILABLE
        return False
    result.check_returncode()
    print(f'fetched {name}', flush=True)
    return True


def fetch_macos_captures(work: Path, names: list[str]):
    for name in names:
        shutil.rmtree(work / name, ignore_errors=True)
        subprocess.run(['uv', 'run', '--script', ROOT / 'scripts/artifacts.py', 'fetch', name,
                        '--platform', 'macos-arm64', '--root', work], check=True)
        print(f'fetched {name}', flush=True)


def main():
    if sys.argv[1:2] == ['--link-shim']:
        del sys.argv[1]
        return shim()
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('work', type=Path)
    p.add_argument('--only', nargs='+', choices=['synthetic', *RUST_TARGETS, *MACOS_CAPTURES, *MSVC_WORKLOADS])
    p.add_argument('--objects', type=int, default=500)
    p.add_argument('--clang', default='clang')
    p.add_argument('--build', action='store_true', help='build every workload, even one published for this recipe')
    p.add_argument('--fetch-only', action='store_true',
                   help='build nothing: exit 3 if a workload is not published for this recipe (CI then installs '
                        'the build tools and runs again)')
    args = p.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    only = set(args.only or ['synthetic', *RUST_TARGETS, *MACOS_CAPTURES, *MSVC_WORKLOADS])
    key = recipe_key(args.objects)
    # A request names a group (synthetic) or a Rust target; each yields workloads.
    names = {'synthetic': [f'synthetic-{fmt}-{arch}' for fmt, arch, _ in SYNTHETIC],
             **{target: [name] for target, (_, name) in RUST_TARGETS.items()},
             **{name: [name] for name in MSVC_WORKLOADS}}
    built = {request for request in only if request in names
             and (args.build or not all([fetch_published(work, name, key) for name in names[request]]))}
    fetch_macos_captures(work, [name for name in MACOS_CAPTURES if name in only])
    if built and args.fetch_only:
        print(f'not published for recipe {key}: {", ".join(sorted(built))}', flush=True)
        raise SystemExit(3)
    if 'synthetic' in built:
        synthetic(work, args.objects, args.clang)
    targets = [t for t in RUST_TARGETS if t in built]
    if targets:
        ripgrep(work, targets)
    for name in MSVC_WORKLOADS:
        if name in built:
            msvc_workload(work, args.clang, name)


if __name__ == '__main__':
    main()
