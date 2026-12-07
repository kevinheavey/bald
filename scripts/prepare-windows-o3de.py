#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Build and capture O3DE's MultiplayerSample monolithic game launcher with MSVC.

The closest open-source stand-in for a large shipping game: one executable
linking O3DE's renderer, physics, animation, networking, scripting and UI
gems. MSVC compiles it (O3DE's primary Windows compiler) with O3DE's own
profile configuration, /Zi included: the objects name per-target compiler
PDBs, whose types the link merges. O3DE's gem registry and third-party
packages live under the corpus root, not in the user's profile.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess

import windows_app_common as common
from script_support import load_script

PINS = {
    'o3de': ('https://github.com/o3de/o3de.git', 'b6122815be0e5cd2a76d91d58773e744229f1e81'),
    'o3de-extras': ('https://github.com/o3de/o3de-extras.git', 'dc00f04f45b8d0c5a8ac1ee9188429697220e348'),
    'o3de-multiplayersample': ('https://github.com/o3de/o3de-multiplayersample.git',
                               'd260c8032459799d6557320105fb92ad5e5cc7e6'),
    'o3de-multiplayersample-assets': ('https://github.com/o3de/o3de-multiplayersample-assets.git',
                                      '244226e43ae1c957783fc7cc5ee4146bd41d6675'),
}
TAG = '2610.0'
# The launcher's resource script embeds these Git LFS files; the art assets stay unfetched.
LFS_FILES = ['Gem/Resources/GameSDK.ico', 'Resources/LegacyLogoLauncher.bmp']
TARGET = 'MultiplayerSample.GameLauncher'
# Registering the project pins it to the engine it builds with.
REGISTERED_PROJECT = ('-    "engine_version": "4.2.0"', '+    "engine_version": "2.7.0"')


def checkout(prepare, root: Path, name: str, env: dict) -> Path:
    url, revision = PINS[name]
    source = root / name
    if not source.exists():
        prepare.run(['git', 'clone', '--depth', '1', '--branch', TAG, url, str(source)], root, root / f'{name}-fetch.log', env)
    if subprocess.check_output(['git', '-C', str(source), 'rev-parse', 'HEAD'], text=True).strip() != revision:
        raise ValueError(f'{source} is not at {revision}; use a separate corpus root')
    return source


def check_clean(source: Path, allowed: tuple[str, ...] = ()) -> None:
    changed = subprocess.check_output(['git', '-C', str(source), 'diff', '--unified=0', 'HEAD'], text=True)
    edits = tuple(line for line in changed.splitlines() if line[:1] in '+-' and line[:3] not in ('+++', '---'))
    untracked = subprocess.check_output(['git', '-C', str(source), 'ls-files', '--others', '--exclude-standard'], text=True)
    if edits not in ((), allowed) or untracked.strip():
        raise ValueError(f'Dirty source checkout: {source}')


def write_notices(root: Path, manifest: dict) -> Path:
    """Collect the notices of the object code the capture links, for publishing it
    (artifacts.py pack-windows-app --license): O3DE's repositories', and each
    third-party package's whose libraries the link names or that has none (its
    headers compile into O3DE's objects). A linked copyleft package is refused."""
    notices = root / 'o3de-notices'
    shutil.rmtree(notices, ignore_errors=True)
    named = '\n'.join(manifest['original_arguments']).replace('/', '\\').lower()
    cwd = Path(manifest['cwd'])
    linked = {str((cwd / value).resolve()).lower() for value in manifest['original_arguments'] if not common.option(value)}
    for name in ('o3de', 'o3de-extras', 'o3de-multiplayersample'):
        for path in (root / name).glob('LICENSE*'):
            (notices / name).mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, notices / name / path.name)
    if 'o3de-multiplayersample-assets' in named:
        raise ValueError('The link names a library from the separately licensed assets repository')
    for package in sorted((root / 'o3de-packages/packages').iterdir()):
        if not package.is_dir():
            continue
        info = json.loads((package / 'PackageInfo.json').read_text())
        libraries = [str(path).lower() for path in package.rglob('*.lib')]
        if libraries and not any(path in linked for path in libraries):
            continue
        if 'GPL' in info['License'].upper():
            raise ValueError(f"{package.name} is {info['License']}; publishing it needs its source")
        license_file = package / info['LicenseFile']
        (notices / package.name).mkdir(parents=True)
        shutil.copyfile(license_file, notices / package.name / license_file.name)
    return notices


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=Path(r'D:\bald-workloads'))
    parser.add_argument('--llvm', type=Path, default=Path(r'C:\bald-tools\llvm-22.1.8'))
    parser.add_argument('--jobs', type=int, default=16)
    parser.add_argument('--no-fetch', action='store_true', help='Build even when the same capture is published')
    args = parser.parse_args()
    if os.name != 'nt' or 'VCToolsInstallDir' not in os.environ:
        parser.error('Prepare on native Windows after loading windows-env.ps1')
    prepare = load_script('prepare-windows-apps.py', 'prepare_apps')
    root = args.root.resolve()
    python = prepare.cmake_python(root, 'o3de')
    cmake = python.parent / 'cmake.exe'
    cl = Path(os.environ['VCToolsInstallDir']) / 'bin/Hostx64/x64/cl.exe'
    engine, extras, project, assets = (root / name for name in PINS)
    build = root / 'o3de-build'
    packages = root / 'o3de-packages'
    configure = [str(cmake), '-G', 'Ninja', '-S', str(project), '-B', str(build), '-DCMAKE_BUILD_TYPE=profile',
                 '-DLY_MONOLITHIC_GAME=1', '-DLY_DISABLE_TEST_MODULES=ON', '-DLY_3RDPARTY_PATH=' + str(packages),
                 '-DCMAKE_C_COMPILER=' + str(cl), '-DCMAKE_CXX_COMPILER=' + str(cl),
                 '-DCMAKE_LINKER=' + str(root / 'capture-bin/lld-link.exe')]
    recipe = {'source': {'tag': TAG, **{name: {'url': url, 'revision': revision} for name, (url, revision) in PINS.items()},
                         'lfs_files': LFS_FILES},
              'configure': configure, 'target': TARGET, 'compiler': common.record(cl),
              'reference_linker': common.record(args.llvm / 'bin/lld-link.exe'), 'cmake': '3.31.6', 'ninja': '1.11.1.4'}
    path = root / 'o3de-capture/capture.json'
    if not args.no_fetch:
        prepare.fetch_published(root, 'o3de', recipe)
    if path.exists():
        previous = json.loads(path.read_text())
        if previous.get('preparation') != recipe:
            raise ValueError('O3DE recipe differs; use a separate corpus root')
        if previous.get('prepared'):
            common.verify_inputs(previous)
            return
    env = dict(os.environ)
    # O3DE keeps its manifest and default package cache in the user profile.
    home = root / 'o3de-home'
    home.mkdir(exist_ok=True)
    env.update(USERPROFILE=str(home), HOME=str(home), LY_3RDPARTY_PATH=str(packages), GIT_LFS_SKIP_SMUDGE='1')
    env['PATH'] = str(python.parent) + os.pathsep + env['PATH']
    for name in PINS:
        checkout(prepare, root, name, env)
    prepare.run(['git', '-C', str(project), 'lfs', 'pull', '--include', ','.join(LFS_FILES)], root, root / 'o3de-lfs.log', env)
    prepare.run(['cmd', '/c', str(engine / 'python/get_python.bat')], root, root / 'o3de-python.log', env)
    o3de = ['cmd', '/c', str(engine / 'scripts/o3de.bat'), 'register']
    for arguments in (['--this-engine'], ['--all-gems-path', str(extras / 'Gems')],
                      ['--all-gems-path', str(assets / 'Gems')], ['--project-path', str(project)]):
        prepare.run([*o3de, *arguments], root, root / 'o3de-register.log', env)
    for source in (engine, extras, assets):
        check_clean(source)
    check_clean(project, REGISTERED_PROJECT)
    prepare.shim(root)
    # The shim records lld-link as the reference; MSVC's own LIB stays unchanged.
    env.update({key: value for key, value in prepare.capture_environment(root, 'o3de', args.llvm, python).items()
                if key.startswith('BALD_CAPTURE_')})
    env.update(BALD_CAPTURE_MATCH=TARGET + '.exe', BALD_CAPTURE_PREPARATION=json.dumps(recipe))
    env['PATH'] = str(root / 'capture-bin') + os.pathsep + env['PATH']
    prepare.run(configure, root, root / 'o3de-configure.log', env)
    command = [str(cmake), '--build', str(build), '--target', TARGET, '-j', str(args.jobs), '--', '-d', 'keeprsp']
    prepare.run(command, root, root / 'o3de-build.log', env)
    manifest = json.loads(path.read_text())
    if manifest.get('reference_exit_code') != 0:
        raise ValueError('O3DE reference link failed')
    # The probe starts the launcher with no assets; it needs no fixture files.
    fixture = root / 'o3de-fixtures'
    fixture.mkdir(exist_ok=True)
    prepare.prepared_manifest(manifest, recipe, engine, command, fixture, __file__, debug='full PDB, /Zi type servers')
    prepare.save_capture(path, manifest, [engine / 'Code/LauncherUnified/Launcher.cpp'])
    print('NOTICES', write_notices(root, manifest), flush=True)


if __name__ == '__main__':
    main()
