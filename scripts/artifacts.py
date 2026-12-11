#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
# /// script
# requires-python = ">=3.13"
# dependencies = ["zstandard==0.23.0"]
# ///
"""Pack, publish and fetch prebuilt benchmark inputs from bald-artifacts.

Preparing a host compiles workloads and toolchains for hours; their results do
not depend on the host. An artifact is one prepared workload or tree, packed as
`.tar.zst` parts (files grouped, never split, below GitHub's 2 GiB asset limit)
plus a JSON manifest. Releases are per kind and platform (`captures-windows-x64`,
`captures-macos-arm64`, `captures-linux-x64`, `tools-windows-x64`). An artifact
can also be stored under the kind and platform directory at a pinned Git commit.
`scripts/artifacts.json` pins each manifest by SHA-256. Fetching needs no
credentials. Publishing to a release needs `gh` logged in.

Vendor SDK and runtime libraries are never published: Microsoft's and Apple's
licenses do not permit redistributing them. Linux captures likewise leave out
the distribution's own files (glibc, libgcc, libstdc++, X11 and the like), which
would need their sources published beside them. A capture records each such input's original path and
SHA-256, and fetching restores it from the host's own toolchain, failing if the
installed version differs.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import urllib.request
from pathlib import Path

# Not published for the requested recipe or key: the caller builds it instead.
UNAVAILABLE = 3

REPOSITORY = 'kevinheavey/bald-artifacts'

def host_platform() -> str:
    if sys.platform == 'darwin':
        return 'macos-arm64'
    if sys.platform.startswith('linux'):
        machine = os.uname().machine
        return 'linux-' + {'x86_64': 'x64', 'aarch64': 'arm64'}.get(machine, machine)
    return 'windows-x64'


HOST_PLATFORM = host_platform()
# Where the Linux benchmark scripts look for their corpora (bench-scorecard.py's BENCH).
LINUX_ROOT = Path(os.environ.get('BALD_BENCH_ROOT', '/home/user/reference/bench'))
INDEX = Path(__file__).with_name('artifacts.json')
PART_LIMIT = 1_800 * 2**20  # uncompressed bytes per part, below the 2 GiB asset limit
# Inputs from these locations are host toolchain files, restored rather than published.
VENDOR_MARKERS = ('\\buildtools\\', '\\microsoft visual studio\\', '\\windows kits\\')


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open('rb') as stream:
        while chunk := stream.read(1 << 22):
            digest.update(chunk)
    return digest.hexdigest()


VENDOR_RUNTIME_FILES = {'ucrtbase.dll', 'vcruntime140.dll', 'vcruntime140_1.dll', 'msvcp140.dll', 'concrt140.dll',
                        'msvcp140_atomic_wait.dll', 'vccorlib140.dll', 'dbghelp.dll', 'dbgcore.dll', 'symsrv.dll',
                        'msdia140.dll', 'd3dcompiler_47.dll', 'dxil.dll'}
# lld-link options whose value is an input file the link reads.
FILE_OPTIONS = {'manifestinput', 'natvis', 'def', 'order', 'stub'}
# What scripts/windows-probes/chromium-runtime-probe.ps1 copies to run chrome.exe.
CHROMIUM_RUNTIME = ('.dll', '.pak', '.bin', '.dat', '.manifest', '.xml')


def thin_members(archive: Path) -> list[Path]:
    """The member files of a GNU/LLVM thin archive, which stores only their names."""
    data = archive.read_bytes()
    if not data.startswith(b'!<thin>\n'):
        return []
    members, names, at = [], b'', 8
    while at + 60 <= len(data):
        name, size = data[at:at + 16].decode('ascii').rstrip(), int(data[at + 48:at + 58])
        at += 60
        if name in ('/', '/SYM64/', '//'):
            if name == '//':
                names = data[at:at + size]
            at += size + (size & 1)
            continue
        if name.startswith('/'):
            start = int(name[1:])
            name = names[start:names.index(b'\n', start)].decode()
        members.append(archive.parent / name.rstrip('/'))
    return members


def pack_chromium(args: argparse.Namespace) -> None:
    """Pack what replaying and validating the captured chrome.dll link reads
    (scripts/bench-chromium-windows.py), relative to the checkout root."""
    sys.path.insert(0, str(Path(__file__).parent))
    from script_support import load_script
    bench = load_script('bench-chromium-windows.py', 'chromium_bench')
    build = args.build.resolve()
    root = build.parent.parent
    _, arguments, _, response_text, paths = bench.capture_inputs(build, args.evidence)
    # Options name inputs too: manifests, debugger visualizers, definitions.
    for token in bench.windows_arguments(arguments) + bench.windows_arguments(response_text):
        option, _, value = token.partition(':')
        if option.lower().lstrip('/-') in FILE_OPTIONS and value:
            path = build / value.lstrip('@')
            if path.is_file():
                paths.append(path)
    files: dict[str, Path] = {}
    required = []

    def add(path: Path) -> None:
        path = path.resolve()
        if path.is_relative_to(root):
            files[path.relative_to(root).as_posix()] = path
        elif path != (args.evidence / 'chrome-link-command.txt').resolve():
            required.append({'path': str(path), 'sha256': sha256(path)})

    for path in paths:
        add(path)
        if path.suffix.lower() == '.lib' and path.resolve().is_relative_to(root):
            for member in thin_members(path):
                add(member)
    for path in build.iterdir():
        name = path.name.lower()
        runtime = path.suffix.lower() in CHROMIUM_RUNTIME or (name.startswith('chrome') and name.endswith('.exe'))
        if (path.is_file() and runtime and name not in VENDOR_RUNTIME_FILES and name != 'chrome.dll'
                and 'check' not in name and not name.startswith('chrome-lld-repro')):
            add(path)
    # The debug probe checks the frames above ChromeMain resolve to chrome.exe's symbols.
    add(build / 'chrome.exe.pdb')
    for directory in ('locales', 'resources', 'swiftshader'):
        for path in (build / directory).rglob('*'):
            if path.is_file():
                add(path)
    # Chromium's own lld-link is the benchmark's LLD arm.
    add(root / 'third_party/llvm-build/Release+Asserts/bin/lld-link.exe')
    # The captured command line, where the benchmark's --evidence expects it,
    # and the revision a restored copy (without Git) reports.
    files['bald-chromium/chrome-link-command.txt'] = args.evidence / 'chrome-link-command.txt'
    args.out.mkdir(parents=True, exist_ok=True)
    revision = args.out / 'chromium-revision.txt'
    revision.write_text(subprocess.check_output(['git', '-C', str(root), 'rev-parse', 'HEAD'], text=True),
                        encoding='utf-8', newline='\n')
    files['bald-chromium/revision.txt'] = revision
    for source in args.license:
        source = source.resolve()
        files[f'bald-chromium/licenses/{source.name}'] = source
    identity = hashlib.sha256()
    for name in sorted(files):
        identity.update(f'{name}\0{files[name].stat().st_size}\n'.encode())
    key = identity.hexdigest()[:16]
    args.out.mkdir(parents=True, exist_ok=True)
    parts = write_parts([(path, name) for name, path in files.items()], args.out, f'chromium-{key}')
    finish_manifest(args.out, {
        'schema': 'bald.artifact', 'kind': 'captures', 'platform': args.platform, 'name': 'chromium', 'key': key,
        'root': str(root), 'parts': parts, 'host_inputs': [], 'host_required': required, 'directories': [],
        'replay': {'build': build.relative_to(root).as_posix(), 'evidence': 'bald-chromium'},
    })
LICENSE_PREFIXES = ('license', 'licence', 'copying', 'unlicense', 'notice', 'copyright', 'authors')


def cargo_licenses(lock: Path) -> list[tuple[str, Path]]:
    """Every crates.io package's license files in a Cargo.lock, from the local registry."""
    import tomllib
    packages = tomllib.loads(lock.read_text(encoding='utf-8')).get('package', [])
    registries = list((Path(os.environ.get('CARGO_HOME', Path.home() / '.cargo')) / 'registry' / 'src').glob('*'))
    found = []
    for package in packages:
        if 'registry' not in package.get('source', ''):
            continue
        directory = next((registry / f"{package['name']}-{package['version']}" for registry in registries
                          if (registry / f"{package['name']}-{package['version']}").is_dir()), None)
        if directory is None:
            # Cargo extracts only what a build compiles: this one is not in the object code.
            print(f"{package['name']} {package['version']} was not built; no notice needed", flush=True)
            continue
        notices = [path for path in directory.iterdir()
                   if path.is_file() and path.name.lower().startswith(LICENSE_PREFIXES)]
        if not notices:
            # Some crates ship no license file; their manifest states the license and authors.
            print(f"{package['name']} {package['version']} has no license file; publishing its Cargo.toml",
                  flush=True)
            notices = [directory / 'Cargo.toml']
        found += [(f"{package['name']}-{package['version']}/{path.name}", path) for path in notices]
    return found


def is_vendor(path: str) -> bool:
    lowered = path.lower().replace('/', '\\')
    return any(marker in lowered for marker in VENDOR_MARKERS)


def release_tag(kind: str, platform: str) -> str:
    return f'{kind}-{platform}'


def asset_url(kind: str, platform: str, asset: str, git_commit: str | None = None) -> str:
    tag = release_tag(kind, platform)
    if git_commit is not None:
        if not re.fullmatch(r'[0-9a-f]{40}', git_commit):
            raise ValueError(f'invalid artifact commit: {git_commit!r}')
        return f'https://raw.githubusercontent.com/{REPOSITORY}/{git_commit}/{tag}/{asset}'
    return f'https://github.com/{REPOSITORY}/releases/download/{tag}/{asset}'


def write_parts(files: list[tuple[Path, str]], out: Path, stem: str) -> list[dict]:
    """Pack (source, archive name) pairs into zstd-compressed tar parts."""
    groups: list[list[tuple[Path, str]]] = [[]]
    size = 0
    for source, name in sorted(files, key=lambda item: item[1]):
        length = source.stat().st_size
        if length > PART_LIMIT:
            raise SystemExit(f'{source} exceeds the part limit; it cannot be published as a release asset')
        if groups[-1] and size + length > PART_LIMIT:
            groups.append([])
            size = 0
        groups[-1].append((source, name))
        size += length
    import zstandard
    parts = []
    compressor = zstandard.ZstdCompressor(level=10, threads=-1)
    for index, group in enumerate(groups):
        part = out / f'{stem}.part{index}.tar.zst'
        with part.open('wb') as raw, compressor.stream_writer(raw) as stream:
            with tarfile.open(fileobj=stream, mode='w|', format=tarfile.PAX_FORMAT) as tar:
                for source, name in group:
                    info = tar.gettarinfo(str(source), arcname=name)
                    info.uid = info.gid = 0
                    info.uname = info.gname = ''
                    info.mtime = 0
                    with source.open('rb') as data:
                        tar.addfile(info, data)
        parts.append({'asset': part.name, 'sha256': sha256(part), 'bytes': part.stat().st_size, 'files': len(group)})
        print(f'packed {part.name}: {len(group)} files, {part.stat().st_size / 2**20:.0f} MiB', flush=True)
    return parts


def finish_manifest(out: Path, manifest: dict) -> Path:
    path = out / f"{manifest['name']}-{manifest['key']}.json"
    path.write_text(json.dumps(manifest, indent=1) + '\n', encoding='utf-8', newline='\n')
    print(f'manifest {path}')
    return path


def pack_windows_app(args: argparse.Namespace) -> None:
    root = args.root.resolve()
    capture_dir = root / f'{args.name}-capture'
    capture = json.loads((capture_dir / 'capture.json').read_text(encoding='utf-8'))
    files: dict[str, Path] = {}
    restored = []

    def under_root(path: Path) -> bool:
        return path.resolve().is_relative_to(root)

    def relative(path: Path) -> str:
        return path.resolve().relative_to(root).as_posix()

    # Inputs outside the root are host toolchain files (vendor SDKs, the pinned
    # LLVM runtime): fetching requires them, by hash, rather than publishing them.
    required = [{'path': entry['path'], 'sha256': entry['sha256']} for entry in capture['inputs']
                if not under_root(Path(entry['path']))]
    vendor_hashes = {entry['sha256']: entry['path'] for entry in capture['inputs'] if is_vendor(entry['path'])}
    for path in capture_dir.rglob('*'):
        if not path.is_file():
            continue
        # The capture's own copy of a vendor library is restored from the host's original.
        if path.parent.parent == capture_dir / 'inputs' and path.parent.name in vendor_hashes:
            restored.append({'path': relative(path), 'original': vendor_hashes[path.parent.name],
                             'sha256': path.parent.name})
            continue
        files[relative(path)] = path
    for entry in capture['inputs']:
        path = Path(entry['path'])
        if under_root(path):
            files[relative(path)] = path
    for key in ('fixture_directory', 'runtime_directory'):
        if capture.get(key):
            for path in Path(capture[key]).rglob('*'):
                if path.is_file() and path.name.lower() not in VENDOR_RUNTIME_FILES:
                    files[relative(path)] = path
    # The notices for the object code published, beside the capture.
    notices = f'{args.name}-capture/licenses'
    for source in args.license:
        source = source.resolve()
        found = [source] if source.is_file() else [path for path in source.rglob('*') if path.is_file()]
        for path in found:
            inner = path.name if source.is_file() else f'{source.name}/{path.relative_to(source).as_posix()}'
            files[f'{notices}/{inner}'] = path
    for name, path in cargo_licenses(args.cargo_lock) if args.cargo_lock else []:
        files[f'{notices}/crates/{name}'] = path
    # The capture and the set of packed files name the artifact, so repacking
    # differently (another notice, say) publishes new assets.
    identity = hashlib.sha256((capture_dir / 'capture.json').read_bytes())
    for name in sorted(files):
        identity.update(f'{name}\0{files[name].stat().st_size}\n'.encode())
    key = identity.hexdigest()[:16]
    stem = f'{args.name}-{key}'
    args.out.mkdir(parents=True, exist_ok=True)
    # Identical recorded inputs (a compiler PDB and its copy beside the archive
    # naming it) are packed once; fetching copies the rest from it.
    recorded = {Path(entry['path']).resolve(): entry['sha256'] for entry in capture['inputs']}
    first: dict[str, str] = {}
    copies = []
    for name in sorted(files):
        digest = recorded.get(files[name].resolve())
        if digest in first:
            copies.append({'path': name, 'from': first[digest]})
        elif digest:
            first[digest] = name
    packed = {item['path'] for item in copies}
    parts = write_parts([(path, name) for name, path in files.items() if name not in packed], args.out, stem)
    finish_manifest(args.out, {
        'schema': 'bald.artifact', 'kind': 'captures', 'platform': args.platform, 'name': args.name, 'key': key,
        'root': str(root), 'parts': parts, 'copies': copies, 'host_inputs': restored, 'host_required': required,
        'directories': sorted({relative(Path(capture['cwd'])), relative(Path(capture['source']['directory']))}),
        'capture': relative(capture_dir / 'capture.json'),
    })


# Trees a capture-ld link reads in place rather than copying: Xcode, the SDK,
# Homebrew and rustup toolchains. They come from the host, checked by hash.
MACHO_STABLE = ('/Applications/', '/Library/', '/usr/', '/System/', '/opt/homebrew/',
                str(Path.home() / '.rustup') + '/')


def home_relative(path: str) -> str:
    """Spell a path under the home directory as ~/..., so another user's host matches it."""
    home = str(Path.home())
    return '~' + path[len(home):] if path == home or path.startswith(home + '/') else path


def pack_macho_capture(args: argparse.Namespace) -> None:
    """Pack a capture-ld link (links/exe.args, its copied inputs, corpus.json) under NAME/."""
    capture = args.capture.resolve()
    arguments = (capture / 'links/exe.args').read_text(encoding='utf-8').splitlines()
    # The capture's directory as the arguments spell it (~/bald-bench may be a symlink).
    original = next((argument.rsplit('/inputs/', 1)[0] for argument in arguments
                     if '/inputs/' in argument and Path(argument).resolve().is_relative_to(capture)), None)
    if original is None:
        raise SystemExit(f'{capture}/links/exe.args names none of its copied inputs')
    files: dict[str, Path] = {}
    required: dict[str, str] = {}
    rewritten, searches = [], []
    for argument in arguments:
        flag = argument[:2] if argument[:2] in ('-L', '-F') else ''
        value = argument[len(flag):]
        path = Path(value)
        if not value.startswith('/') or value.startswith(original + '/'):
            rewritten.append(argument)
        elif flag and not value.startswith(MACHO_STABLE):
            # A search path into the build tree: no -l resolved there (they all come
            # from the SDK), so an empty directory keeps the same search order.
            searches.append(f'{args.name}/search/{len(searches)}')
            rewritten.append(f'{flag}{original}/search/{len(searches) - 1}')
        else:
            if path.is_file():
                required[home_relative(value)] = sha256(path)
            elif path.is_dir() and (path / 'SDKSettings.json').is_file():
                # Libraries found by -l come from the SDK: pin its exact version.
                required[home_relative(str(path / 'SDKSettings.json'))] = sha256(path / 'SDKSettings.json')
            elif not flag and not path.is_dir() and not (rewritten and rewritten[-1].startswith('-')):
                # A directory, or an option's value (-rpath, -install_name), is not an input.
                raise SystemExit(f'{value} is outside the capture and missing; it cannot be required by hash')
            rewritten.append(argument)
    for path in capture.rglob('*'):
        relative = path.relative_to(capture)
        # Only the link: Bald's caches (*.macho-*) from replays beside it stay out.
        if path.is_file() and relative.parts[0] in ('inputs', 'links', 'corpus.json'):
            files[f'{args.name}/{relative.as_posix()}'] = path
    args.out.mkdir(parents=True, exist_ok=True)
    packed_args = args.out / f'{args.name}-exe.args'
    packed_args.write_text('\n'.join(rewritten) + '\n', encoding='utf-8', newline='\n')
    files[f'{args.name}/links/exe.args'] = packed_args
    notices = f'{args.name}/licenses'
    for source in args.license:
        source = source.resolve()
        found = [source] if source.is_file() else [path for path in source.rglob('*') if path.is_file()]
        for path in found:
            inner = path.name if source.is_file() else f'{source.name}/{path.relative_to(source).as_posix()}'
            files[f'{notices}/{inner}'] = path
    for name, path in cargo_licenses(args.cargo_lock) if args.cargo_lock else []:
        files[f'{notices}/crates/{name}'] = path
    identity = hashlib.sha256(json.dumps(sorted(required.items())).encode())
    for name in sorted(files):
        identity.update(f'{name}\0{files[name].stat().st_size}\n'.encode())
    key = identity.hexdigest()[:16]
    parts = write_parts([(path, name) for name, path in files.items()], args.out, f'{args.name}-{key}')
    packed_args.unlink()
    finish_manifest(args.out, {
        'schema': 'bald.artifact', 'kind': 'captures', 'platform': args.platform, 'name': args.name, 'key': key,
        'root': str(Path(original).parent), 'parts': parts, 'host_inputs': [],
        'host_required': [{'path': path, 'sha256': digest} for path, digest in sorted(required.items())],
        'directories': searches,
        'macho': {'capture': original, 'home': str(Path.home())},
    })


# A Wild WILD_SAVE_BASE tree mirrors each input's absolute path below it; these
# top-level directories hold the distribution's files rather than the build's.
LINUX_SYSTEM_TOPS = ('usr', 'lib', 'lib64', 'etc')
LINUX_SYSTEM_DIRS = ('/usr/lib/x86_64-linux-gnu', '/usr/lib/aarch64-linux-gnu', '/usr/lib', '/usr/lib64',
                     '/lib/x86_64-linux-gnu', '/lib/aarch64-linux-gnu')
CAPTURE_COPY_PREFIX = re.compile(r'^[0-9]+-')


def linux_system_index() -> dict[str, list[Path]]:
    """The host's system libraries and start files by name, including GCC's per-version directories."""
    index: dict[str, list[Path]] = {}
    directories = [Path(path) for path in LINUX_SYSTEM_DIRS]
    directories += [version for triple in Path('/usr/lib/gcc').glob('*') for version in triple.glob('*')]
    for directory in directories:
        if directory.is_dir():
            for path in directory.iterdir():
                if path.is_file():
                    index.setdefault(path.name, []).append(path)
    return index


def system_original(name: str, path: Path, index: dict[str, list[Path]], digest: str) -> str | None:
    """The host file a capture copied (`inputs/00721-libz.so`), if it is a distribution file."""
    base = CAPTURE_COPY_PREFIX.sub('', name)
    if not ('.so' in base or base.endswith(('.a', '.o'))):
        return None
    for candidate in index.get(base, []):
        if candidate.stat().st_size == path.stat().st_size and sha256(candidate) == digest:
            return str(candidate)
    return None


# Debug information names each crate's source directory in Cargo's home.
EMBEDDED_CRATE = re.compile(rb'(registry/src/[^/\x00]+/[A-Za-z0-9_.+-]+-[0-9]+\.[0-9]+\.[0-9]+[A-Za-z0-9_.+-]*'
                            rb'|git/checkouts/[^/\x00]+/[0-9a-f]+)/')
RUSTUP_TOOLCHAIN = re.compile(r'^(.*/\.rustup/toolchains/[^/]+)/')


def license_files(directory: Path) -> list[Path]:
    return sorted(path for path in directory.iterdir()
                  if path.is_file() and path.name.lower().startswith(LICENSE_PREFIXES)) if directory.is_dir() else []


def embedded_crate_licenses(paths: list[Path]) -> list[tuple[str, Path]]:
    """The license files of every crate whose source the objects' debug
    information names: exactly the crates compiled into them."""
    names: set[bytes] = set()
    for path in paths:
        if path.suffix in ('.rlib', '.o', '.a') or '.so' in path.name:
            names.update(EMBEDDED_CRATE.findall(path.read_bytes()))
    cargo_home = Path(os.environ.get('CARGO_HOME', Path.home() / '.cargo'))
    found = []
    for name in sorted(name.decode() for name in names):
        directory = cargo_home / name
        notices = license_files(directory)
        if not notices and (directory / 'Cargo.toml').is_file():
            notices = [directory / 'Cargo.toml']
        if not notices:
            print(f'warning: no license file for {name} in {cargo_home}', flush=True)
        label = directory.name if name.startswith('registry/') else '/'.join(Path(name).parts[-2:])
        found += [(f'{label}/{path.name}', path) for path in notices]
    print(f'{len(names)} crates named by the objects\' debug information', flush=True)
    return found


def is_linker_script(path: Path) -> bool:
    if path.stat().st_size > 4096:
        return False
    head = path.read_bytes()
    return head.isascii() and (b'GROUP' in head or b'INPUT' in head or head.startswith(b'/*'))


def pack_linux_capture(args: argparse.Namespace) -> None:
    """Pack a Linux link corpus directory (a Wild save with its run-with script, a
    bench-build.py corpus) under NAME/, leaving the distribution's files to the host."""
    capture = args.capture.resolve()
    index = linux_system_index()
    files: dict[str, Path] = {}
    restored, symlinks, differing, directories = [], [], [], []
    for path in sorted(capture.rglob('*')):
        relative = path.relative_to(capture)
        name = f'{args.name}/{relative.as_posix()}'
        if path.is_symlink():
            symlinks.append({'path': name, 'target': os.readlink(path)})
            continue
        if path.is_dir():
            if not any(path.iterdir()):
                # Search directories (-L.../raw-dylibs) that found nothing still exist.
                directories.append(name)
            continue
        if not path.is_file():
            continue
        digest = None
        if relative.parts[0] in LINUX_SYSTEM_TOPS and is_linker_script(path):
            # Wild rewrites the paths in glibc's libc.so and libm.so scripts; keep its copy.
            original = None
        elif relative.parts[0] in LINUX_SYSTEM_TOPS:
            original = '/' + relative.as_posix()
            digest = sha256(path)
            if not Path(original).is_file() or sha256(Path(original)) != digest:
                differing.append(original)
        elif '.so' in path.name or path.name.endswith(('.a', '.o')):
            digest = sha256(path)
            original = system_original(path.name, path, index, digest)
        else:
            original = None
        if original:
            restored.append({'path': name, 'original': original, 'sha256': digest})
        else:
            files[name] = path
    if differing:
        # The capture keeps its own hashes; fetching needs --allow-host-differences on such hosts.
        print('warning: the capture read other versions of these distribution files than the host has; '
              'fetching will need --allow-host-differences:\n  ' + '\n  '.join(differing[:20]), flush=True)
    # Inputs a corpus reads in place on the host (bench-build.py records their hashes).
    required = {}
    links = capture / 'links.json'
    if links.is_file():
        required = json.loads(links.read_text(encoding='utf-8')).get('system_inputs', {})
    notices = f'{args.name}/licenses'
    for source in args.license:
        source = source.resolve()
        found = [source] if source.is_file() else [path for path in source.rglob('*') if path.is_file()]
        for path in found:
            inner = path.name if source.is_file() else f'{source.name}/{path.relative_to(source).as_posix()}'
            files[f'{notices}/{inner}'] = path
    for lock in args.cargo_lock:
        for name, path in cargo_licenses(lock):
            files[f'{notices}/crates/{name}'] = path
    if args.crates_from_objects:
        for name, path in embedded_crate_licenses(list(files.values())):
            files[f'{notices}/crates/{name}'] = path
        # The Rust standard library a mirrored rustup toolchain supplied.
        for toolchain in sorted({match.group(1) for name in files if (match := RUSTUP_TOOLCHAIN.match(name))}):
            original = Path('/' + toolchain.split('/', 1)[1]) / 'share/doc/rust'
            for path in license_files(original):
                files[f'{notices}/rust-{original.parent.parent.name}/{path.name}'] = path
            if not license_files(original):
                print(f'warning: {original} has no Rust license files to publish', flush=True)
    identity = hashlib.sha256(json.dumps([sorted(required.items()), restored, symlinks, directories]).encode())
    for name in sorted(files):
        identity.update(f'{name}\0{files[name].stat().st_size}\n'.encode())
    key = identity.hexdigest()[:16]
    args.out.mkdir(parents=True, exist_ok=True)
    parts = write_parts([(path, name) for name, path in files.items()], args.out, f'{args.name}-{key}')
    print(f'{len(restored)} distribution files restored from the host, {len(required)} read in place', flush=True)
    finish_manifest(args.out, {
        'schema': 'bald.artifact', 'kind': 'captures', 'platform': args.platform, 'name': args.name, 'key': key,
        'root': str(capture.parent), 'parts': parts, 'host_inputs': restored,
        'host_required': [{'path': path, 'sha256': digest} for path, digest in sorted(required.items())],
        'directories': directories, 'symlinks': symlinks,
    })


def relocate_run_with(capture: Path) -> None:
    """Point a Wild save's leftover absolute paths into the capture. The save rewrites
    every argument it saved files for, but a search directory that held nothing it read
    (rustc's raw-dylibs, deleted after the link) keeps its absolute path on the capture
    host, under /root there: unreadable elsewhere, where Mold then fails to search it.
    Inside the capture it is missing, as it was on that host, so nothing is found."""
    script = capture / 'run-with'
    tops = sorted(path.name for path in capture.iterdir()
                  if path.is_dir() and not path.is_symlink() and path.name not in LINUX_SYSTEM_TOPS + ('licenses',))
    if not script.is_file() or not tops:
        return
    # An argument's opening quote follows whitespace; a relocated one's inner quote follows "$D".
    pattern = re.compile("(?<=\\s)'(-L)?/(" + '|'.join(map(re.escape, tops)) + ")/")
    text = script.read_text(encoding='utf-8')
    relocated = pattern.sub(lambda match: f"'{match.group(1) or ''}'\"$D\"'/{match.group(2)}/", text)
    if relocated != text:
        script.write_text(relocated, encoding='utf-8', newline='\n')


def relocate_macho(root: Path, manifest: dict) -> None:
    """Point a fetched capture's arguments at where it now lives and at this host's home."""
    arguments = root / manifest['name'] / 'links/exe.args'
    text = arguments.read_text(encoding='utf-8')
    for old, new in ((manifest['macho']['capture'], str(root / manifest['name'])),
                     (manifest['macho']['home'], str(Path.home()))):
        text = re.sub(re.escape(old) + r'(?=/|$)', lambda _: new, text, flags=re.MULTILINE)
    arguments.write_text(text, encoding='utf-8', newline='\n')


def pack_tree(args: argparse.Namespace) -> None:
    root = args.directory.resolve()
    # --only packs some entries of a shared prefix (/opt/bald-test/binutils-2.44*).
    tops = [root / name for name in getattr(args, 'only', None) or []] or [root]
    files, symlinks, empty = [], [], []
    for top in tops:
        for path in sorted([top, *top.rglob('*')] if top.is_dir() and not top.is_symlink() else [top]):
            name = path.relative_to(root).as_posix()
            if path.is_symlink():
                symlinks.append({'path': name, 'target': os.readlink(path)})
            elif path.is_file() and path.name.lower() not in VENDOR_RUNTIME_FILES:
                files.append((path, name))
            elif path.is_dir() and not any(path.iterdir()):
                # An empty search directory can matter: a Mach-O workload's -L under its -syslibroot.
                empty.append(name)
    notices = getattr(args, 'license_prefix', None) or 'licenses'
    for source in getattr(args, 'license', []):
        source = source.resolve()
        found = [source] if source.is_file() else [path for path in source.rglob('*') if path.is_file()]
        files += [(path, f'{notices}/{path.name if source.is_file() else source.name + "/" + path.relative_to(source).as_posix()}')
                  for path in found]
    stem = f'{args.name}-{args.key}'
    args.out.mkdir(parents=True, exist_ok=True)
    parts = write_parts(files, args.out, stem)
    finish_manifest(args.out, {'schema': 'bald.artifact', 'kind': args.kind, 'platform': args.platform,
                               'name': args.name, 'key': args.key, 'root': str(root), 'parts': parts,
                               'host_inputs': [], 'directories': empty, 'symlinks': symlinks})


def gh(*arguments: str, check: bool = True) -> subprocess.CompletedProcess:
    return subprocess.run([os.environ.get('BALD_GH', 'gh'), *arguments], check=check, capture_output=True, text=True)


def publish(args: argparse.Namespace) -> None:
    manifest_path = args.manifest.resolve()
    manifest = json.loads(manifest_path.read_text(encoding='utf-8'))
    tag = release_tag(manifest['kind'], manifest['platform'])
    if gh('release', 'view', tag, '--repo', REPOSITORY, check=False).returncode:
        gh('release', 'create', tag, '--repo', REPOSITORY, '--title', tag,
           '--notes', f"Prebuilt {manifest['kind']} for {manifest['platform']}; see Bald's scripts/artifacts.py.")
    assets = json.loads(gh('release', 'view', tag, '--repo', REPOSITORY, '--json', 'assets').stdout)['assets']
    existing = {asset['name'] for asset in assets}
    for part in manifest['parts']:
        if part['asset'] in existing:
            print(f"{part['asset']} already published")
            continue
        print(f"uploading {part['asset']}", flush=True)
        gh('release', 'upload', tag, str(manifest_path.parent / part['asset']), '--repo', REPOSITORY)
    if manifest_path.name not in existing:
        gh('release', 'upload', tag, str(manifest_path), '--repo', REPOSITORY)
    index = json.loads(INDEX.read_text(encoding='utf-8')) if INDEX.exists() else {}
    pin = {'manifest': manifest_path.name, 'sha256': sha256(manifest_path)}
    if manifest.get('capture'):
        # Preparation fetches a capture only when its own recipe is the same.
        capture = json.loads((Path(manifest['root']) / manifest['capture']).read_text(encoding='utf-8'))
        pin['recipe'] = recipe_key(capture['preparation'], manifest['root'])
    index.setdefault(tag, {})[manifest['name']] = pin
    INDEX.write_text(json.dumps(index, indent=1, sort_keys=True) + '\n', encoding='utf-8', newline='\n')
    print(f'pinned {manifest_path.name} in {INDEX.name}; commit it')


def download(url: str, destination: Path, expected: str, attempts: int = 4) -> None:
    # A transfer can end early or arrive damaged; the pinned hash decides, so retry.
    for attempt in range(1, attempts + 1):
        try:
            with urllib.request.urlopen(url, timeout=300) as response, destination.open('wb') as out:
                shutil.copyfileobj(response, out, 1 << 22)
            if sha256(destination) == expected:
                return
            problem = 'SHA-256 does not match the pinned value'
        except OSError as error:
            problem = str(error)
        destination.unlink(missing_ok=True)
        print(f'{url}: {problem} (attempt {attempt} of {attempts})', flush=True)
    raise SystemExit(f'{url}: {problem}')


def rewrite_root(value, old: str, new: str):
    """Move every path under `old` to `new`, wherever it appears in a string
    (`-DCMAKE_LINKER=<root>\\...`, `/OUT:<root>\\...`), as whole path components."""
    if isinstance(value, str):
        pattern = re.compile(re.escape(old.rstrip('\\/')) + r'(?=[\\/"\';]|$)', re.IGNORECASE)
        return pattern.sub(lambda _: new, value)
    if isinstance(value, list):
        return [rewrite_root(item, old, new) for item in value]
    if isinstance(value, dict):
        return {key: rewrite_root(item, old, new) for key, item in value.items()}
    return value


def recipe_key(recipe: dict, root: str) -> str:
    """A preparation recipe's identity, independent of the workload root."""
    normalized = json.dumps(rewrite_root(recipe, str(root), '<root>'), sort_keys=True, separators=(',', ':'))
    return hashlib.sha256(normalized.encode()).hexdigest()[:16]


def files_key(paths: list[Path], extra: str = '') -> str:
    """A build recipe's identity: its scripts' contents and any pinned versions."""
    digest = hashlib.sha256(extra.encode())
    for path in paths:
        digest.update(path.read_bytes())
    return digest.hexdigest()[:16]


def print_key(args: argparse.Namespace) -> None:
    print(files_key(args.files, args.extra))


def fetch(args: argparse.Namespace) -> None:
    if args.platform.startswith('macos'):
        default = Path.home() / 'bald-workloads'
    elif args.platform.startswith('linux'):
        default = LINUX_ROOT
    else:
        default = Path(r'D:\bald-workloads')
    root = (args.root or default).resolve()
    git_commit = None
    if not args.source:
        index = json.loads(INDEX.read_text(encoding='utf-8'))
        tag = release_tag(args.kind, args.platform)
        pin = index.get(tag, {}).get(args.name)
        wanted = (args.recipe and (pin or {}).get('recipe') != args.recipe
                  or args.key and (pin or {}).get('manifest') != f'{args.name}-{args.key}.json')
        if pin is None or wanted:
            print(f'{args.name} is not published in {tag} for this recipe; build it instead', flush=True)
            raise SystemExit(UNAVAILABLE)
        git_commit = pin.get('git_commit')
    root.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=root) as scratch:
        scratch = Path(scratch)
        if args.source:
            # A packed artifact copied from another host: its manifest names its parts' hashes.
            manifest = json.loads(args.source.read_text(encoding='utf-8'))
        else:
            manifest_path = scratch / pin['manifest']
            download(asset_url(args.kind, args.platform, pin['manifest'], git_commit),
                     manifest_path, pin['sha256'])
            manifest = json.loads(manifest_path.read_text(encoding='utf-8'))
        # Check host inputs before downloading gigabytes.
        required = {entry['original']: entry['sha256'] for entry in manifest['host_inputs']}
        required.update({entry['path']: entry['sha256'] for entry in manifest.get('host_required', [])})
        missing = [path for path, digest in sorted(required.items())
                   if not Path(path).expanduser().is_file() or sha256(Path(path).expanduser()) != digest]
        if missing:
            message = ('the host toolchain differs from the capture\'s; missing or different:\n  '
                       + '\n  '.join(missing[:20]))
            if not getattr(args, 'allow_host_differences', False):
                raise SystemExit(message)
            # Another Xcode or SDK: the link still replays, but it is not the captured link.
            print(f'warning: {message}', flush=True)
        for part in manifest['parts']:
            archive = scratch / part['asset']
            if args.source:
                shutil.copyfile(args.source.parent / part['asset'], archive)
                if sha256(archive) != part['sha256']:
                    raise SystemExit(f"{part['asset']}: SHA-256 does not match its manifest")
            else:
                print(f"downloading {part['asset']} ({part['bytes'] / 2**20:.0f} MiB)", flush=True)
                download(asset_url(args.kind, args.platform, part['asset'], git_commit),
                         archive, part['sha256'])
            import zstandard
            with archive.open('rb') as raw, zstandard.ZstdDecompressor().stream_reader(raw) as stream:
                with tarfile.open(fileobj=stream, mode='r|') as tar:
                    tar.extractall(root, filter='data')
            archive.unlink()
        for entry in manifest.get('copies', []):
            target = root / entry['path']
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(root / entry['from'], target)
        for entry in manifest['host_inputs']:
            target = root / entry['path']
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(entry['original'], target)
        for directory in manifest['directories']:
            (root / directory).mkdir(parents=True, exist_ok=True)
        for entry in manifest.get('symlinks', []):
            link = root / entry['path']
            link.parent.mkdir(parents=True, exist_ok=True)
            if link.is_symlink() or link.is_file():
                link.unlink()
            link.symlink_to(entry['target'])
        if 'macho' in manifest:
            relocate_macho(root, manifest)
        if (root / manifest['name'] / 'run-with').is_file():
            relocate_run_with(root / manifest['name'])
        if 'replay' in manifest and os.name == 'nt':
            # As Chromium's gn gen does (build/win/set_appcontainer_acls.py): its sandboxed
            # processes must read the build directory as ALL RESTRICTED APPLICATION PACKAGES.
            subprocess.run(['icacls', str(root / manifest['replay']['build']), '/grant', '*S-1-15-2-2:(OI)(CI)(RX)'],
                           check=True, stdout=subprocess.DEVNULL)
        if manifest.get('capture') and Path(manifest['root']) != root:
            capture = root / manifest['capture']
            data = rewrite_root(json.loads(capture.read_text(encoding='utf-8')), manifest['root'], str(root))
            # The input identity covers paths; every file's own hash is unchanged.
            sys.path.insert(0, str(Path(__file__).parent))
            import windows_app_common
            data['input_content_sha256'] = windows_app_common.content_identity(data['inputs'])
            # Debug information keeps compile-time paths; probes map back to them.
            data['relocated'] = {'from': manifest['root'], 'to': str(root)}
            capture.write_text(json.dumps(data, indent=1) + '\n', encoding='utf-8', newline='\n')
    print(f'fetched {args.name} into {root}')


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest='command', required=True)
    app = commands.add_parser('pack-windows-app', help='pack a prepared Windows application capture')
    app.add_argument('name')
    app.add_argument('--root', type=Path, default=Path(r'D:\bald-workloads'))
    app.add_argument('--platform', default='windows-x64')
    app.add_argument('--out', type=Path, required=True)
    app.add_argument('--license', type=Path, action='append', default=[],
                     help='a license file or directory to publish with the object code (repeatable)')
    app.add_argument('--cargo-lock', type=Path, help="also publish every registry crate's license files")
    app.set_defaults(run=pack_windows_app)
    chromium = commands.add_parser('pack-chromium', help="pack the captured chrome.dll link and its validation files")
    chromium.add_argument('--build', type=Path, default=Path(r'D:\chromium\src\out\BaldPerf'))
    chromium.add_argument('--evidence', type=Path, required=True, help='holds chrome-link-command.txt')
    chromium.add_argument('--platform', default='windows-x64')
    chromium.add_argument('--out', type=Path, required=True)
    chromium.add_argument('--license', type=Path, action='append', default=[],
                          help='a notice file to publish with the object code (repeatable)')
    chromium.set_defaults(run=pack_chromium)
    macho = commands.add_parser('pack-macho-capture', help='pack a capture-ld link (links/exe.args and its inputs)')
    macho.add_argument('name')
    macho.add_argument('capture', type=Path, help='the directory holding links/exe.args, inputs/ and corpus.json')
    macho.add_argument('--platform', default='macos-arm64')
    macho.add_argument('--out', type=Path, required=True)
    macho.add_argument('--license', type=Path, action='append', default=[],
                       help='a license file or directory to publish with the object code (repeatable)')
    macho.add_argument('--cargo-lock', type=Path, help="also publish every registry crate's license files")
    macho.set_defaults(run=pack_macho_capture)
    linux = commands.add_parser('pack-linux-capture',
                                help='pack a Linux link corpus: a Wild save (run-with) or a bench-build.py corpus')
    linux.add_argument('name')
    linux.add_argument('capture', type=Path, help='the corpus directory, e.g. /home/user/reference/bench/NAME')
    linux.add_argument('--platform', default=HOST_PLATFORM)
    linux.add_argument('--out', type=Path, required=True)
    linux.add_argument('--license', type=Path, action='append', default=[],
                       help='a license file or directory to publish with the object code (repeatable)')
    linux.add_argument('--cargo-lock', type=Path, action='append', default=[],
                       help="also publish every registry crate's license files (repeatable)")
    linux.add_argument('--crates-from-objects', action='store_true',
                       help="publish the license files of every crate the objects' debug information names")
    linux.set_defaults(run=pack_linux_capture)
    tree = commands.add_parser('pack-tree', help='pack a directory, such as a toolchain build')
    tree.add_argument('name')
    tree.add_argument('directory', type=Path)
    tree.add_argument('--key', required=True, help='recipe hash, so a changed recipe publishes a new artifact')
    tree.add_argument('--kind', default='tools')
    tree.add_argument('--platform', required=True)
    tree.add_argument('--out', type=Path, required=True)
    tree.add_argument('--license', type=Path, action='append', default=[],
                      help='a license file or directory to publish under licenses/ (repeatable)')
    tree.add_argument('--only', action='append', default=[],
                      help='pack only this entry of the directory (repeatable), as from a shared install prefix')
    tree.add_argument('--license-prefix', default='licenses', help='where the notices go in the tree')
    tree.set_defaults(run=pack_tree)
    pub = commands.add_parser('publish', help='upload a packed artifact and pin it in artifacts.json')
    pub.add_argument('manifest', type=Path)
    pub.set_defaults(run=publish)
    get = commands.add_parser('fetch', help='download a pinned artifact (no credentials needed)')
    get.add_argument('name')
    get.add_argument('--kind', default='captures')
    get.add_argument('--platform', default=HOST_PLATFORM)
    get.add_argument('--root', type=Path, help=r'default D:\bald-workloads, ~/bald-workloads on macOS, '
                     'or $BALD_BENCH_ROOT (/home/user/reference/bench) on Linux')
    get.add_argument('--from', dest='source', type=Path, help='a local packed manifest instead of the release')
    get.add_argument('--recipe', help=f'fetch only a capture prepared by this recipe_key, else exit {UNAVAILABLE}')
    get.add_argument('--key', help=f'fetch only the artifact with this key, else exit {UNAVAILABLE}')
    get.add_argument('--allow-host-differences', action='store_true',
                     help="warn, rather than fail, when the host's toolchain files differ (another Xcode, say)")
    get.set_defaults(run=fetch)
    key = commands.add_parser('key', help="print a build recipe's key: its scripts' contents and pinned versions")
    key.add_argument('files', type=Path, nargs='+')
    key.add_argument('--extra', default='', help='pinned versions and other recipe inputs')
    key.set_defaults(run=print_key)
    args = parser.parse_args()
    args.run(args)


if __name__ == '__main__':
    main()
