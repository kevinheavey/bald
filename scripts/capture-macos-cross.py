#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
# /// script
# requires-python = ">=3.13"
# dependencies = ["pyyaml==6.0.2"]
# ///
"""Capture real macOS links as SDK-free workloads for scripts/bench-linux-cross.py.

    scripts/capture-macos-cross.py WORK [--only NAME ...] [--bald PATH] [--pack OUT]

Runs on a Mac. Builds the programs of scripts/real-macho.py (objc, objc_cat,
swift, cpp_thread, openssl, sqlite, zstd) for arm64-apple-macos11 with Apple's
compiler drivers, whose final link goes through a shim: it runs Apple ld with
`-t`, records the arguments, and copies every file the link loads except the
SDK's while the link runs (swiftc deletes its objects afterwards). Each link
becomes WORK/<name>-macho-arm64/, a workload directory as
scripts/prepare-linux-cross.py writes them:

  - Every SDK .tbd the link loads is replaced by a stub at the same path under
    the recorded -syslibroot (scripts/macho_stubs.py). A stub keeps the
    library's install names, versions, re-exports, umbrella and clients, and
    exports only what the program imports, plus what the reference replays
    need. Libraries a stub re-exports from other files are stubbed as well.
  - Toolchain archives are kept only when redistributable: libclang_rt.osx.a
    (LLVM, Apache-2.0 with LLVM exception) and libswiftCompatibility*.a (Swift,
    Apache-2.0 with runtime library exception). Any other Xcode file fails the
    capture. `-lto_library` and `-mllvm` options are dropped: they configure
    LTO, which these links do not use, and name Xcode files.
  - Absolute search directories outside the inputs become empty directories
    under the stub root, where both linkers look first, so a replay never
    searches the host.
  - workload.json records the interface of Apple ld's real, SDK-linked output
    (architecture, exports, imports) and the exit code and stdout of running
    it, for a later Mac-side check of bald's output.
  - licenses/ holds the notices of the published objects and archives, and
    source/ the program.

Each workload is then re-linked against its stubs by the reference ld64.lld
and by Apple ld under sandbox-exec, which denies reading user, Homebrew, Xcode
SDK and toolchain-library files outside the workload; both must succeed, and
every file their `-t` traces must be inside the workload. With --bald, bald's
output must have the recorded interface. Finally every file is audited: none
may come from the SDK or Xcode but the stubs and the archives above.

--pack OUT packs each workload with scripts/artifacts.py pack-tree for the
captures-macos-arm64 release; publish with `scripts/artifacts.py publish`.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import urllib.request

import macho_stubs
from reference_lld import reference_lld
from script_support import load_script

ROOT = Path(__file__).resolve().parent.parent
PREPARE = load_script('prepare-linux-cross.py', 'prepare_linux_cross')
REAL = load_script('real-macho.py', 'real_macho')
PROGRAMS = ('objc', 'objc_cat', 'swift', 'cpp_thread', 'openssl', 'sqlite', 'zstd')
ARCH, TARGET, TBD_TARGET = 'arm64', 'arm64-apple-macos11', 'arm64-macos'
XCODE = ('/Applications/Xcode', '/Library/Developer/')
REDISTRIBUTABLE = re.compile(r'libclang_rt\.osx\.a|libswiftCompatibility\w*\.a')
# Notices for the toolchain archives, pinned by SHA-256.
NOTICES = {
    'libclang_rt': ('compiler-rt-LICENSE.TXT',
                    'https://raw.githubusercontent.com/llvm/llvm-project/llvmorg-21.1.0/compiler-rt/LICENSE.TXT',
                    '1a8f1058753f1ba890de984e48f0242a3a5c29a6a8f2ed9fd813f36985387e8d'),
    'libswiftCompatibility': ('swift-LICENSE.txt',
                              'https://raw.githubusercontent.com/swiftlang/swift/swift-6.2-RELEASE/LICENSE.txt',
                              '770af8291f708538d8ff885a0bbc4e045cd700531741c4f99528d435c14d7f55'),
}
# Each library's Homebrew formula and its license files.
LIBRARIES = {'openssl': ('openssl@3', ['LICENSE.txt']), 'zstd': ('zstd', ['LICENSE', 'COPYING']),
             'sqlite': ('sqlite', [])}
SQLITE_NOTICE = ('SQLite is in the public domain: https://www.sqlite.org/copyright.html\n'
                 'libsqlite3.a here is from Homebrew\'s sqlite {version} bottle.\n')
# Reads a replay must not make: user and build files, Homebrew, and the Xcode SDKs and toolchain libraries.
DENIED = ('/Users', '/private/tmp', '/private/var/folders', '/opt', '/usr/local', '/Applications',
          '/Library/Developer')


def run(argv, **kwargs) -> str:
    return subprocess.run(list(map(str, argv)), check=True, capture_output=True, text=True, **kwargs).stdout


def traced_files(trace: str, cwd: Path) -> list[Path]:
    """The existing files in a linker's `-t` output; an archive member names its archive."""
    files = []
    for line in trace.splitlines():
        line = line.strip()
        if match := re.fullmatch(r'(.+)\(([^()]*)\)', line):
            line = match.group(1)
        path = Path(os.path.normpath(cwd / line))
        if line and path.is_file() and path not in files:
            files.append(path)
    return files


# The link shim: Apple's compiler drivers run it as their linker.

def shim():
    real, log, sdk = os.environ['SHIM_REAL'], Path(os.environ['SHIM_LOG']), os.environ['SHIM_SDK']
    argv = sys.argv[1:]
    result = subprocess.run([real, *argv, '-t'], capture_output=True, text=True)
    sys.stderr.write(result.stderr)
    if result.returncode == 0:
        snapshot = log.with_name(f'snapshot.{os.getpid()}')
        loaded, from_sdk = [], []
        for path in traced_files(result.stdout, Path.cwd()):
            if os.path.realpath(path).startswith(sdk + '/'):
                from_sdk.append(str(path))
                continue
            loaded.append(str(path))
            target = snapshot / path.relative_to('/')
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(path, target)
        with log.open('a') as stream:
            stream.write(json.dumps({'cwd': os.getcwd(), 'argv': argv, 'snapshot': str(snapshot),
                                     'loaded': loaded, 'sdk': from_sdk}) + '\n')
    sys.exit(result.returncode)


# SDK stubs.

class Stubs:
    """Stubs for the SDK files a link loads, under `root` (the workload's -syslibroot)."""

    def __init__(self, sdk: Path, root: Path):
        self.sdk, self.root = sdk, root
        self.documents: dict[str, list[dict]] = {}
        self.wanted: set[str] = set()

    def place(self, relative: str) -> str:
        """Recreate the SDK's symlinks along `relative`; return the file it resolves to."""
        parts, done = list(Path(relative).parts), Path()
        while parts:
            here = done / parts.pop(0)
            source = self.sdk / here
            if source.is_symlink():
                target = os.readlink(source)
                if os.path.isabs(target):
                    raise SystemExit(f'{source} is an absolute symlink')
                link = self.root / here
                if not link.is_symlink():
                    link.parent.mkdir(parents=True, exist_ok=True)
                    link.symlink_to(target)
                parts = list(Path(os.path.normpath(done / target)).parts) + parts
                done = Path()
            else:
                done = here
        return str(done)

    def add(self, relative: str):
        real = self.place(relative)
        if real in self.documents:
            return
        if not real.endswith('.tbd'):
            raise SystemExit(f'{self.sdk / real}: an SDK file the link loads is not a .tbd stub')
        documents = macho_stubs.parse((self.sdk / real).read_text())
        self.documents[real] = documents
        inlined = {document['install-name'] for document in documents}
        for document in documents:
            for entry in document.get('reexported-libraries', []):
                for library in entry['libraries'] if TBD_TARGET in entry['targets'] else []:
                    candidate = str(Path(library.lstrip('/')).with_suffix('.tbd'))
                    if library not in inlined and (self.sdk / candidate).exists():
                        self.add(candidate)

    def universe(self) -> set[str]:
        return set().union(*(macho_stubs.exported(d, TBD_TARGET) for ds in self.documents.values() for d in ds))

    def write(self):
        for relative, documents in self.documents.items():
            path = self.root / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(macho_stubs.render([macho_stubs.cut(d, self.wanted, TBD_TARGET) for d in documents]))


def sdk_relative(path: str, roots: list[str]) -> str:
    for root in roots:
        if path.startswith(root.rstrip('/') + '/'):
            return path[len(root.rstrip('/')) + 1:]
    raise SystemExit(f'{path} is not under the SDK ({roots})')


def without_lto_options(argv: list[str]) -> list[str]:
    out, items = [], iter(argv)
    for arg in items:
        if arg in ('-lto_library', '-mllvm'):
            next(items)
        else:
            out.append(arg)
    return out


def search_directories(argv: list[str]) -> list[str]:
    """The absolute -L and -F directories of `argv`."""
    found = []
    for index, arg in enumerate(argv):
        if arg in ('-L', '-F') and index + 1 < len(argv):
            found.append(argv[index + 1])
        elif arg[:2] in ('-L', '-F') and len(arg) > 2:
            found.append(arg[2:])
    return [path for path in found if path.startswith('/')]


# Checking a workload.

def sandbox_profile(directory: Path, linker: str) -> str:
    """Deny the reads of DENIED but the workload's, the linker's directory and the
    dylibs it loads (from a `lib` directory beside one of its ancestors)."""
    real = Path(linker).resolve()
    allow = [f'(subpath "{path}")' for path in (directory.resolve(), Path(linker).parent, real.parent)]
    allow += [f'(regex #"^{re.escape(str(ancestor / "lib"))}/[^/]+\\.dylib$")' for ancestor in real.parents[:5]]
    deny = ' '.join(f'(subpath "{path}")' for path in DENIED)
    return f'(version 1)(allow default)(deny file-read* {deny})(allow file-read* {" ".join(allow)})'


def replay(directory: Path, linker: str, label: str, stubs: Stubs) -> list[Path]:
    """Re-link the workload with `linker`, sandboxed, growing the stubs until it links;
    return the files it traced."""
    record = json.loads((directory / 'workload.json').read_text())
    output = f'{label}.{record["output"]}'
    command = ['sandbox-exec', '-p', sandbox_profile(directory, linker), linker,
               *(a.replace('{output}', output) for a in record['arguments']), '-t']
    universe = stubs.universe()

    def add(missing: set[str]) -> bool:
        new = (missing & universe) - stubs.wanted
        stubs.wanted |= new
        stubs.write()
        return bool(new)

    cwd = Path.cwd()
    os.chdir(directory)
    try:
        result = macho_stubs.link_until_defined(command, add)
    finally:
        os.chdir(cwd)
    if result.returncode:
        raise SystemExit(f'{directory.name}: the {label} replay failed:\n{result.stderr}')
    (directory / output).unlink()
    traced = traced_files(result.stdout, directory)
    outside = [p for p in traced if not p.resolve().is_relative_to(directory.resolve())]
    if outside:
        raise SystemExit(f'{directory.name}: the {label} replay loads files outside the workload: {outside[:5]}')
    return traced


def check_bald(directory: Path, bald: Path, tools):
    record = json.loads((directory / 'workload.json').read_text())
    output = f'bald.{record["output"]}'
    environment = dict(os.environ, BALD_CACHE='0')
    subprocess.run([bald, *(a.replace('{output}', output) for a in record['arguments'])], cwd=directory,
                   env=environment, check=True, capture_output=True)
    arch, exports, imports = PREPARE.BENCH.interface(*tools, 'darwin', directory / output)
    (directory / output).unlink()
    if {'arch': arch, 'exports': exports, 'imports': imports} != record['interface']:
        expected = record['interface']
        raise SystemExit(f'{directory.name}: bald output differs from the recorded interface: '
                         f'arch {arch} vs {expected["arch"]}, '
                         f'exports +{sorted(set(exports) - set(expected["exports"]))[:5]} '
                         f'-{sorted(set(expected["exports"]) - set(exports))[:5]}, '
                         f'imports +{sorted(set(imports) - set(expected["imports"]))[:5]} '
                         f'-{sorted(set(expected["imports"]) - set(imports))[:5]}')


def audit(directory: Path, stubs: Stubs):
    """Fail unless every Xcode-derived file is a generated stub or a redistributable archive."""
    inputs = directory / 'inputs'
    stub_files = {(stubs.root / relative).resolve() for relative in stubs.documents}
    for path in inputs.rglob('*'):
        if path.is_symlink() or not path.is_file():
            continue
        original = '/' + path.relative_to(inputs).as_posix()
        if not original.startswith(XCODE):
            continue
        if path.resolve() in stub_files:
            source = stubs.sdk / path.resolve().relative_to(stubs.root.resolve())
            if source.read_bytes() == path.read_bytes():
                raise SystemExit(f'{path} is a verbatim SDK file')
        elif not REDISTRIBUTABLE.fullmatch(path.name):
            raise SystemExit(f'{original} is an Xcode file that may not be redistributed')


# Building and packaging.

def notice(work: Path, key: str) -> Path:
    name, url, digest = NOTICES[key]
    path = work / 'notices' / name
    if not path.is_file():
        path.parent.mkdir(parents=True, exist_ok=True)
        with urllib.request.urlopen(url, timeout=60) as reply:
            data = reply.read()
        if hashlib.sha256(data).hexdigest() != digest:
            raise SystemExit(f'{url} does not match its pinned SHA-256')
        path.write_bytes(data)
    return path


def brew_version(formula: str) -> str:
    receipt = json.loads(Path(f'/opt/homebrew/opt/{formula}/INSTALL_RECEIPT.json').read_text())
    return receipt['source']['versions']['stable']


def write_licenses(work: Path, directory: Path, name: str, source: Path):
    licenses = directory / 'licenses'
    licenses.mkdir()
    # The program is Bald's (scripts/real-macho.py).
    shutil.copy2(ROOT / 'LICENSE', licenses / 'bald-LICENSE')
    (directory / 'source').mkdir()
    shutil.copy2(source, directory / 'source' / source.name)
    names = {p.name for p in (directory / 'inputs').rglob('*') if p.is_file()}
    for key in NOTICES:
        if any(n.startswith(key) for n in names):
            shutil.copy2(notice(work, key), licenses / NOTICES[key][0])
    if name in LIBRARIES:
        formula, files = LIBRARIES[name]
        for file in files:
            shutil.copy2(Path('/opt/homebrew/opt', formula, file), licenses / f'{name}-{file}')
        if name == 'sqlite':
            (licenses / 'sqlite-NOTICE').write_text(SQLITE_NOTICE.format(version=brew_version(formula)))


def build(name: str, spec: dict, work: Path, tools: dict, wrapper: Path) -> tuple[dict, Path, Path]:
    """Compile and link `name` through the shim; return the recorded link, its output and the source."""
    directory = work / 'build' / name
    shutil.rmtree(directory, ignore_errors=True)
    (directory / 'tmp').mkdir(parents=True)
    source = directory / f'p.{spec["ext"]}'
    source.write_text(spec['src'])
    log = directory / 'links.jsonl'
    environment = dict(os.environ, SHIM_REAL=tools['ld'], SHIM_LOG=str(log), SHIM_SDK=str(tools['sdk_real']),
                       TMPDIR=str(directory / 'tmp'), PYTHONPATH=str(ROOT / 'scripts'))
    out = directory / name
    sdk = ['-isysroot', tools['sdk']]
    if spec['ext'] == 'swift':
        # Autolinking names the Swift libraries; real-macho.py's -L/usr/lib/swift is for a direct ld call.
        libs = [arg for arg in spec['libs'] if not arg.startswith(('-L', '-lswift'))]
        commands = [[tools['swiftc'], '-target', TARGET, '-sdk', tools['sdk'], '-O', source.name, '-o', name,
                     f'-ld-path={wrapper}', *libs]]
    else:
        driver = tools['clang++' if spec['ext'] == 'cpp' else 'clang']
        commands = [[driver, '-target', TARGET, *sdk, '-O1', *spec['cflags'], '-c', source.name, '-o', 'p.o'],
                    [driver, '-target', TARGET, *sdk, f'-fuse-ld={wrapper}', 'p.o', *spec['libs'], '-o', name]]
    for command in commands:
        result = subprocess.run(command, cwd=directory, env=environment, capture_output=True, text=True)
        if result.returncode:
            raise SystemExit(f'{name}: {os.path.basename(command[0])} failed:\n{result.stderr}')
    records = [json.loads(line) for line in log.read_text().splitlines()]
    final = [r for r in records if Path(r['cwd'], r['argv'][r['argv'].index('-o') + 1]) == out]
    if len(final) != 1:
        raise SystemExit(f'{name}: expected one recorded link of {out}, found {len(final)}')
    return final[0], out, source


def package(name: str, record: dict, built: Path, source: Path, work: Path, tools: dict, bald: Path | None):
    directory = work / f'{name}-macho-arm64'
    shutil.rmtree(directory, ignore_errors=True)
    inputs = directory / 'inputs'
    shutil.move(record['snapshot'], inputs)
    argv = without_lto_options(record['argv'])
    syslibroot = argv[argv.index('-syslibroot') + 1]
    sdk_spellings = [syslibroot, str(tools['sdk_real'])]
    stubs = Stubs(tools['sdk_real'], inputs / syslibroot.lstrip('/'))
    for path in record['sdk']:
        stubs.add(sdk_relative(path, sdk_spellings))
    for path in search_directories(argv):
        inside = (path.startswith(XCODE) or any(path.startswith(s + '/') for s in sdk_spellings))
        # Others are re-rooted under -syslibroot by both linkers when they exist there.
        (inputs / path.lstrip('/') if inside else stubs.root / path.lstrip('/')).mkdir(parents=True, exist_ok=True)
    arguments, _ = PREPARE.relocate(argv, Path(record['cwd']), directory)
    arch, exports, imports = PREPARE.BENCH.interface(*tools['interface'], 'darwin', built)
    stubs.wanted = set(imports)
    stubs.write()
    result = subprocess.run([built], capture_output=True, text=True, timeout=120)
    workload = {
        'flavor': 'darwin', 'arguments': arguments, 'output': name,
        'interface': {'arch': arch, 'exports': exports, 'imports': imports},
        # The SDK-linked program's behaviour, for a Mac-side check of bald's output; never run on Linux.
        'run': {'exit_code': result.returncode, 'stdout': result.stdout},
        'captured': {'ld': tools['ld_version'], 'sdk': tools['sdk_version'], 'target': TARGET,
                     'dropped': 'the LTO options -lto_library and -mllvm'},
    }
    if name in LIBRARIES:
        workload['captured']['homebrew'] = f'{LIBRARIES[name][0]} {brew_version(LIBRARIES[name][0])}'
    (directory / 'workload.json').write_text(json.dumps(workload, indent=1) + '\n')
    for linker, label in ((tools['lld'], 'lld'), (tools['ld'], 'ld')):
        replay(directory, linker, label, stubs)
    # A symbol a later replay added changes the stubs an earlier one read: check them again.
    for linker, label in ((tools['lld'], 'lld'), (tools['ld'], 'ld')):
        replay(directory, linker, label, stubs)
    if bald:
        check_bald(directory, bald, tools['interface'])
    write_licenses(work, directory, name, source)
    audit(directory, stubs)
    return directory


def content_key(directory: Path) -> str:
    digest = hashlib.sha256()
    for path in sorted(directory.rglob('*')):
        relative = path.relative_to(directory).as_posix()
        if path.is_symlink():
            digest.update(f'{relative}\0->{os.readlink(path)}\n'.encode())
        elif path.is_file():
            digest.update(f'{relative}\0{hashlib.sha256(path.read_bytes()).hexdigest()}\n'.encode())
        elif not any(path.iterdir()):
            digest.update(f'{relative}\0/\n'.encode())
    return digest.hexdigest()[:16]


def pack(directory: Path, out: Path):
    subprocess.run(['uv', 'run', '--script', ROOT / 'scripts/artifacts.py', 'pack-tree', directory.name,
                    directory.parent, '--only', directory.name, '--kind', 'captures', '--platform', 'macos-arm64',
                    '--key', content_key(directory), '--out', out], check=True)


def main():
    if sys.argv[1:2] == ['--link-shim']:
        del sys.argv[1]
        return shim()
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('work', type=Path)
    p.add_argument('--only', nargs='+', choices=PROGRAMS)
    p.add_argument('--bald', type=Path, help="also check bald's output against each recorded interface")
    p.add_argument('--pack', type=Path, metavar='OUT', help='pack each workload for the captures-macos-arm64 release')
    args = p.parse_args()
    if sys.platform != 'darwin':
        p.error('runs on macOS: the links need Apple ld and the SDK')
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    sdk = run(['xcrun', '--show-sdk-path']).strip()
    tools = {
        'sdk': sdk, 'sdk_real': Path(sdk).resolve(), 'sdk_version': run(['xcrun', '--show-sdk-version']).strip(),
        'ld': REAL.apple_tool('ld'), 'clang': REAL.apple_tool('clang'), 'clang++': REAL.apple_tool('clang++'),
        'swiftc': REAL.apple_tool('swiftc'), 'lld': str(reference_lld('ld64.lld')),
        'interface': (PREPARE.BENCH.llvm_tool('llvm-readobj'), PREPARE.BENCH.llvm_tool('llvm-nm')),
    }
    tools['ld_version'] = subprocess.run([tools['ld'], '-v'], capture_output=True, text=True).stderr.splitlines()[0]
    wrapper = work / 'shim' / 'link-shim'
    wrapper.parent.mkdir(parents=True, exist_ok=True)
    wrapper.write_text(f'#!/bin/sh\nexec {sys.executable} {Path(__file__).resolve()} --link-shim "$@"\n')
    wrapper.chmod(0o755)
    specs = REAL.targets(sdk)
    for name in args.only or PROGRAMS:
        if name not in specs:
            raise SystemExit(f'{name}: not buildable here (see scripts/real-macho.py: Homebrew library or swiftc)')
        record, built, source = build(name, specs[name], work, tools, wrapper)
        directory = package(name, record, built, source, work, tools, args.bald and args.bald.resolve())
        print(f'prepared {directory.name}', flush=True)
        if args.pack:
            pack(directory, args.pack.resolve())


if __name__ == '__main__':
    main()
