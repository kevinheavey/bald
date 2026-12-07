#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
# /// script
# requires-python = ">=3.13"
# dependencies = ["zstandard==0.23.0"]
# ///
"""Pack, publish and fetch prebuilt benchmark inputs in public GitHub releases.

Preparing a host compiles workloads and toolchains for hours; their results do
not depend on the host. An artifact is one prepared workload or tree, packed as
`.tar.zst` parts (files grouped, never split, below GitHub's 2 GiB asset limit)
plus a JSON manifest. Releases are per kind and platform (`captures-windows-x64`,
`tools-windows-x64`). `scripts/artifacts.json` pins each artifact's manifest by
SHA-256; fetching needs no credentials, publishing needs `gh` logged in.

Vendor SDK and runtime libraries are never published: Microsoft's licenses do not
permit redistributing them. A capture records each such input's original path and
SHA-256, and fetching restores it from the host's own toolchain, failing if the
installed version differs.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile
import urllib.request
from pathlib import Path

import zstandard

REPOSITORY = 'kevinheavey/bald-artifacts'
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


VENDOR_RUNTIME_FILES = {'ucrtbase.dll', 'vcruntime140.dll', 'vcruntime140_1.dll', 'msvcp140.dll', 'concrt140.dll'}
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
            raise SystemExit(f'{directory} has no license file to publish with its object code')
        found += [(f"{package['name']}-{package['version']}/{path.name}", path) for path in notices]
    return found


def is_vendor(path: str) -> bool:
    lowered = path.lower().replace('/', '\\')
    return any(marker in lowered for marker in VENDOR_MARKERS)


def release_tag(kind: str, platform: str) -> str:
    return f'{kind}-{platform}'


def asset_url(kind: str, platform: str, asset: str) -> str:
    return f'https://github.com/{REPOSITORY}/releases/download/{release_tag(kind, platform)}/{asset}'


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
    parts = write_parts([(path, name) for name, path in files.items()], args.out, stem)
    finish_manifest(args.out, {
        'schema': 'bald.artifact', 'kind': 'captures', 'platform': args.platform, 'name': args.name, 'key': key,
        'root': str(root), 'parts': parts, 'host_inputs': restored, 'host_required': required,
        'directories': sorted({relative(Path(capture['cwd'])), relative(Path(capture['source']['directory']))}),
        'capture': relative(capture_dir / 'capture.json'),
    })


def pack_tree(args: argparse.Namespace) -> None:
    root = args.directory.resolve()
    files = [(path, path.relative_to(root).as_posix()) for path in root.rglob('*') if path.is_file()]
    stem = f'{args.name}-{args.key}'
    args.out.mkdir(parents=True, exist_ok=True)
    parts = write_parts(files, args.out, stem)
    finish_manifest(args.out, {'schema': 'bald.artifact', 'kind': args.kind, 'platform': args.platform,
                               'name': args.name, 'key': args.key, 'root': str(root), 'parts': parts,
                               'host_inputs': [], 'directories': []})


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
    index.setdefault(tag, {})[manifest['name']] = {'manifest': manifest_path.name, 'sha256': sha256(manifest_path)}
    INDEX.write_text(json.dumps(index, indent=1, sort_keys=True) + '\n', encoding='utf-8', newline='\n')
    print(f'pinned {manifest_path.name} in {INDEX.name}; commit it')


def download(url: str, destination: Path, expected: str) -> None:
    with urllib.request.urlopen(url) as response, destination.open('wb') as out:
        shutil.copyfileobj(response, out, 1 << 22)
    if sha256(destination) != expected:
        destination.unlink()
        raise SystemExit(f'{url}: SHA-256 does not match the pinned value')


def rewrite_root(value, old: str, new: str):
    if isinstance(value, str):
        return new + value[len(old):] if value.lower().startswith(old.lower()) else value
    if isinstance(value, list):
        return [rewrite_root(item, old, new) for item in value]
    if isinstance(value, dict):
        return {key: rewrite_root(item, old, new) for key, item in value.items()}
    return value


def fetch(args: argparse.Namespace) -> None:
    root = args.root.resolve()
    root.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=root) as scratch:
        scratch = Path(scratch)
        if args.source:
            # A packed artifact copied from another host: its manifest names its parts' hashes.
            manifest = json.loads(args.source.read_text(encoding='utf-8'))
        else:
            index = json.loads(INDEX.read_text(encoding='utf-8'))
            tag = release_tag(args.kind, args.platform)
            pin = index.get(tag, {}).get(args.name)
            if pin is None:
                raise SystemExit(f'{args.name} is not published in {tag}')
            manifest_path = scratch / pin['manifest']
            download(asset_url(args.kind, args.platform, pin['manifest']), manifest_path, pin['sha256'])
            manifest = json.loads(manifest_path.read_text(encoding='utf-8'))
        # Check host inputs before downloading gigabytes.
        required = {entry['original']: entry['sha256'] for entry in manifest['host_inputs']}
        required.update({entry['path']: entry['sha256'] for entry in manifest.get('host_required', [])})
        missing = [path for path, digest in sorted(required.items())
                   if not Path(path).is_file() or sha256(Path(path)) != digest]
        if missing:
            raise SystemExit('the host toolchain differs from the capture\'s; missing or different:\n  '
                             + '\n  '.join(missing[:20]))
        for part in manifest['parts']:
            archive = scratch / part['asset']
            if args.source:
                shutil.copyfile(args.source.parent / part['asset'], archive)
                if sha256(archive) != part['sha256']:
                    raise SystemExit(f"{part['asset']}: SHA-256 does not match its manifest")
            else:
                print(f"downloading {part['asset']} ({part['bytes'] / 2**20:.0f} MiB)", flush=True)
                download(asset_url(args.kind, args.platform, part['asset']), archive, part['sha256'])
            with archive.open('rb') as raw, zstandard.ZstdDecompressor().stream_reader(raw) as stream:
                with tarfile.open(fileobj=stream, mode='r|') as tar:
                    tar.extractall(root, filter='data')
            archive.unlink()
        for entry in manifest['host_inputs']:
            target = root / entry['path']
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(entry['original'], target)
        for directory in manifest['directories']:
            (root / directory).mkdir(parents=True, exist_ok=True)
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
    tree = commands.add_parser('pack-tree', help='pack a directory, such as a toolchain build')
    tree.add_argument('name')
    tree.add_argument('directory', type=Path)
    tree.add_argument('--key', required=True, help='recipe hash, so a changed recipe publishes a new artifact')
    tree.add_argument('--kind', default='tools')
    tree.add_argument('--platform', required=True)
    tree.add_argument('--out', type=Path, required=True)
    tree.set_defaults(run=pack_tree)
    pub = commands.add_parser('publish', help='upload a packed artifact and pin it in artifacts.json')
    pub.add_argument('manifest', type=Path)
    pub.set_defaults(run=publish)
    get = commands.add_parser('fetch', help='download a pinned artifact (no credentials needed)')
    get.add_argument('name')
    get.add_argument('--kind', default='captures')
    get.add_argument('--platform', default='windows-x64')
    get.add_argument('--root', type=Path, default=Path(r'D:\bald-workloads'))
    get.add_argument('--from', dest='source', type=Path, help='a local packed manifest instead of the release')
    get.set_defaults(run=fetch)
    args = parser.parse_args()
    args.run(args)


if __name__ == '__main__':
    main()
