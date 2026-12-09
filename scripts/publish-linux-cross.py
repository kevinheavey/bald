#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Publish the Linux-built cross workloads and the sources their object code needs.

    scripts/prepare-linux-cross.py WORK --build
    scripts/publish-linux-cross.py WORK --out DIR [--publish]

Packs every workload prepare-linux-cross.py builds (not the Mac captures it
fetches) into the captures-any release, under that script's recipe_key, with
the license notices of what its inputs hold: Rust's standard library and the
crates the program uses, the MinGW runtime and libgcc, Wine's import
libraries, SQLite and zstd. libgcc (GPLv3 with the GCC Runtime Library
Exception) and Wine's import libraries (LGPL) are published as object code
here, so their exact sources go to the sources-any release beside them: the
Ubuntu source packages the host's own packages were built from, from
Launchpad, which keeps every upload. Without --publish this only packs into
DIR; with it, it also uploads and pins each artifact in scripts/artifacts.json.
Publishing needs `gh` logged in with write access to the artifacts repository.
"""
import argparse
import http.client
import hashlib
import importlib.util
import json
import shutil
import subprocess
import sys
import tempfile
import time
import urllib.parse
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ARTIFACTS = ROOT / 'scripts/artifacts.py'
# Ubuntu packages whose files a workload's inputs/ holds, and the source
# uploads their object code is built from: gcc-mingw-w64 builds libgcc from
# gcc-13's sources (its binary version says which), mingw-w64 the MinGW
# runtime and import libraries, wine the import libraries of libwine-dev.
PACKAGES = {
    'gcc-mingw-w64-x86-64-win32': [('gcc-mingw-w64', None), ('gcc-13', 'gcc')],
    'mingw-w64-x86-64-dev': [('mingw-w64', None)],
}
WINE_SOURCE = ('wine', '9.0~repack-4build3')  # prepare-linux-cross.py's WINE_DEV
# Where each package's copyright file is (a package's doc directory may be its -base's).
COPYRIGHT = {'gcc-mingw-w64-x86-64-win32': 'gcc-mingw-w64-base', 'mingw-w64-x86-64-dev': 'mingw-w64-common'}


def load(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.path.insert(0, str(path.parent))
    spec.loader.exec_module(module)
    return module


def installed(package: str) -> str:
    return subprocess.run(['dpkg-query', '-W', '-f', '${Version}', package], check=True, capture_output=True,
                          text=True).stdout


def source_versions() -> dict[str, str]:
    """Each source package's version for the host's installed binaries."""
    versions = {}
    for package, sources in PACKAGES.items():
        version = installed(package)
        for source, prefix in sources:
            if prefix is None:
                # The source's version, without a binary-only suffix such as gcc-mingw-w64's `13.2.0-6ubuntu1+`.
                versions[source] = version.split('+')[-1]
            else:
                versions[source] = version.split('+')[0]
    versions[WINE_SOURCE[0]] = WINE_SOURCE[1]
    return versions


def fetch(url: str) -> bytes:
    """`url`'s body; Launchpad answers 503 now and then."""
    for attempt in range(10):
        try:
            with urllib.request.urlopen(url, timeout=300) as reply:
                return reply.read()
        except (OSError, http.client.HTTPException) as error:
            print(f'{url}: {error} (attempt {attempt + 1} of 10)', flush=True)
            time.sleep(min(2 ** attempt, 60))
    raise SystemExit(f'cannot download {url}')


def source_files(name: str, version: str) -> list[str]:
    query = urllib.parse.urlencode({'ws.op': 'getPublishedSources', 'source_name': name, 'version': version,
                                    'exact_match': 'true'})
    entries = json.loads(fetch(f'https://api.launchpad.net/1.0/ubuntu/+archive/primary?{query}'))['entries']
    if not entries:
        raise SystemExit(f'{name} {version} is not on Launchpad')
    return json.loads(fetch(entries[0]['self_link'] + '?ws.op=sourceFileUrls'))


def from_archive(source: str, file: str) -> bytes | None:
    """`file` from the Ubuntu archive's pool, which keeps a release's own
    uploads and is steadier than Launchpad's librarian; the .dsc checks it."""
    prefix = source[:4] if source.startswith('lib') else source[0]
    for component in ('main', 'universe'):
        url = f'http://archive.ubuntu.com/ubuntu/pool/{component}/{prefix}/{source}/{urllib.parse.quote(file)}'
        try:
            with urllib.request.urlopen(url, timeout=300) as reply:
                print(f'downloading {url}', flush=True)
                return reply.read()
        except (OSError, http.client.HTTPException):
            continue
    return None


def check_dsc(directory: Path):
    """Every file the source package's .dsc lists, with the SHA-256 it states."""
    dsc = next(directory.glob('*.dsc')).read_text()
    listed = dsc.split('Checksums-Sha256:')[1].split('\n\n')[0]
    for line in listed.strip().splitlines():
        if not line.startswith(' '):
            break
        digest, _, name = line.split()
        if hashlib.sha256((directory / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f'{name} does not match its .dsc')


def artifact_name(name: str, version: str) -> str:
    return f"{name}-{version.replace('~', '-')}"


def artifacts(*arguments) -> None:
    subprocess.run(['uv', 'run', '--script', ARTIFACTS, *map(str, arguments)], check=True)


def pack_sources(out: Path, versions: dict[str, str]) -> list[Path]:
    manifests = []
    for name, version in sorted(versions.items()):
        # Kept beside the packed artifacts, so that a second run downloads only what is missing.
        directory = out / 'downloads' / artifact_name(name, version)
        directory.mkdir(parents=True, exist_ok=True)
        for url in source_files(name, version):
            path = directory / Path(urllib.parse.unquote(url)).name
            if not path.is_file():
                partial = path.with_name(path.name + '.partial')
                # The .dsc, which checks every other file, only over HTTPS from Launchpad.
                mirrored = None if path.suffix == '.dsc' else from_archive(name, path.name)
                partial.write_bytes(mirrored or fetch(url))
                partial.rename(path)
        check_dsc(directory)
        artifacts('pack-tree', artifact_name(name, version), directory, '--key', 'ubuntu', '--kind', 'sources',
                  '--platform', 'any', '--out', out)
        manifests.append(out / f'{artifact_name(name, version)}-ubuntu.json')
    return manifests


def notices(workload: Path, scratch: Path, versions: dict[str, str], artifacts_module) -> Path:
    """The license notices of what `workload`'s inputs hold, as one directory."""
    directory = scratch / 'notices' / workload.name / 'notices'
    directory.mkdir(parents=True)
    work = workload.parent
    files = list((workload / 'inputs').rglob('*'))

    def copy(source: Path, target: str):
        (directory / target).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, directory / target)

    sources = []
    if any('/rustlib/' in path.as_posix() for path in files):
        channel = next(path for path in files if '/rustlib/' in path.as_posix()).as_posix().split('/toolchains/')[1]
        doc = Path.home() / '.rustup/toolchains' / channel.split('/')[0] / 'share/doc/rust'
        for path in [doc / 'COPYRIGHT.html', doc / 'COPYRIGHT-library.html', *(doc / 'licenses').glob('*')]:
            copy(path, f'rust/{path.name}')
    if workload.name.startswith('ripgrep-'):
        ripgrep = next((work / 'sources').glob('ripgrep-*'))
        for path in ripgrep.iterdir():
            if path.name.startswith(('LICENSE', 'UNLICENSE', 'COPYING')):
                copy(path, f'ripgrep/{path.name}')
        for target, path in artifacts_module.cargo_licenses(ripgrep / 'Cargo.lock'):
            copy(path, f'crates/{target}')
    system = {owners(path.relative_to(workload / 'inputs')) for path in files
              if path.is_file() and workload / 'inputs/usr' in path.parents}
    for package, built_from in PACKAGES.items():
        if package in system:
            copy(Path(f'/usr/share/doc/{COPYRIGHT[package]}/copyright'), f'{package}/copyright')
            sources += [(package, installed(package), name) for name, _ in built_from]
    if workload.name.endswith('-msvc-x86_64'):
        copy(work / 'sources/libwine-dev/usr/share/doc/libwine-dev/copyright', 'wine/copyright')
        sources.append(('libwine-dev', WINE_SOURCE[1], WINE_SOURCE[0]))
        if workload.name.startswith('zstd'):
            copy(next((work / 'sources').glob('zstd-*')) / 'LICENSE', 'zstd/LICENSE')
        else:
            (directory / 'sqlite').mkdir()
            (directory / 'sqlite/NOTICE').write_text('SQLite is in the public domain: https://sqlite.org/copyright.html\n')
    if sources:
        lines = ['Object code in inputs/ from these Ubuntu packages is built from the sources published',
                 'beside this workload in the sources-any release of the same repository:', '']
        lines += [f'  {package} {version}: {artifact_name(name, versions[name])}' for package, version, name in sources]
        (directory / 'SOURCES.txt').write_text('\n'.join(lines) + '\n')
    return directory


OWNERS: dict[str, str] = {}


def owners(relative: Path) -> str:
    """The Debian package owning /`relative`, or ''."""
    path = '/' + relative.as_posix()
    if path not in OWNERS:
        result = subprocess.run(['dpkg', '-S', path], capture_output=True, text=True)
        OWNERS[path] = result.stdout.split(':')[0] if result.returncode == 0 else ''
    return OWNERS[path]


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('work', type=Path, help='prepared by prepare-linux-cross.py WORK --build')
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--objects', type=int, default=500, help='as passed to prepare-linux-cross.py')
    p.add_argument('--publish', action='store_true')
    args = p.parse_args()
    prepare = load('prepare_linux_cross', ROOT / 'scripts/prepare-linux-cross.py')
    artifacts_module = load('artifacts_module', ARTIFACTS)
    key = prepare.recipe_key(args.objects)
    work = args.work.resolve()
    args.out.mkdir(parents=True, exist_ok=True)
    versions = source_versions()
    manifests = []
    with tempfile.TemporaryDirectory() as scratch:
        scratch = Path(scratch)
        for name in prepare.PUBLISHED:
            workload = work / name
            if not (workload / 'workload.json').is_file():
                raise SystemExit(f'{workload} is not prepared')
            artifacts('pack-tree', name, workload, '--key', key, '--kind', 'captures', '--platform', 'any',
                      '--out', args.out, '--license', notices(workload, scratch, versions, artifacts_module))
            manifests.append(args.out / f'{name}-{key}.json')
        manifests += pack_sources(args.out, versions)
    if args.publish:
        for manifest in manifests:
            artifacts('publish', manifest)
    print(f'{len(manifests)} artifacts packed in {args.out}' + ('' if args.publish else '; --publish uploads them'))


if __name__ == '__main__':
    main()
