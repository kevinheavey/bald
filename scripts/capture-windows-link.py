#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Linker shim used only while preparing the native application corpus.

Flatten temporary response files and copy explicit link inputs before the
compiler can delete them. Forward the original invocation to the reference
linker. Only the selected final executable becomes a corpus workload, or,
with BALD_CAPTURE_MATCH=*, every link of the build becomes one link of a
set (links/<sequence>-<output>/capture.json) for concurrent replay.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

import windows_app_common as common
from script_support import save_json


def preserve(path: Path, destination: Path, digest: str) -> None:
    """Copy `path` to `destination` once and check it. Concurrent links of a
    set may preserve one input at once, and Windows refuses to replace or
    open a file another process is replacing or reading: retry those."""
    destination.parent.mkdir(parents=True, exist_ok=True)
    for _ in range(600):
        try:
            if not destination.exists():
                with tempfile.NamedTemporaryFile(dir=destination.parent, delete=False) as part:
                    pass
                shutil.copyfile(path, part.name)
                try:
                    os.replace(part.name, destination)
                except PermissionError:
                    os.unlink(part.name)
                    raise
            if common.sha256(destination) != digest:
                raise ValueError(f'Corrupt input copy: {destination}')
            return
        except PermissionError:
            time.sleep(0.05)
    raise PermissionError(f'Input copy stayed in use: {destination}')


def capture(values: list[str], cwd: Path, directory: Path, name: str, inputs: Path | None = None) -> None:
    inputs = inputs or directory / 'inputs'
    inputs.mkdir(parents=True, exist_ok=True)
    rewritten = []
    paths = set()
    lib_dirs = [Path(p).resolve() for p in os.environ.get('LIB', '').split(';') if p]
    for value in values:
        item = common.option(value)
        if item and item[0] == 'libpath':
            lib_dirs.append((cwd / item[1]).resolve())
    for value in values:
        item = common.option(value)
        prefix = ''
        path = None
        if item and item[0] in ('natvis', 'def', 'manifestinput'):
            prefix = '/' + item[0] + ':'
            path = (cwd / item[1]).resolve()
        elif not item:
            path = (cwd / value).resolve()
            if not path.is_file() and path.suffix.lower() == '.lib':
                path = next((d / value for d in lib_dirs if (d / value).is_file()), path)
        if path is not None:
            if not path.is_file():
                raise ValueError(f'Missing captured input: {value}')
            digest = common.sha256(path)
            # Preserve archive basenames: embedded /DEFAULTLIB:name.lib must
            # recognize an explicitly supplied library after capture too.
            destination = inputs / digest / path.name
            preserve(path, destination, digest)
            rewritten.append(prefix + str(destination))
            paths.add(destination)
            # /Zi objects name their compiler PDB by absolute path, where RAD
            # alone looks. LLD, link.exe and Bald also look beside the object or
            # archive, so a copy there keeps the debug types wherever the
            # capture is restored. Packing stores the identical files once.
            if destination.suffix.lower() in ('.lib', '.obj'):
                for server in sorted(common.type_servers(destination)):
                    source = Path(server)
                    if source.is_file():
                        preserve(source, destination.parent / source.name, common.sha256(source))
                        paths.update((source, destination.parent / source.name))
        else:
            rewritten.append(value)
    # Resolve embedded /DEFAULTLIB directives in an explicit, recorded search
    # path. Include compiler type-server PDBs beside the import/static libraries.
    # A link of a set leaves them to its preparation, which records each once.
    for directory_path in dict.fromkeys(lib_dirs):
        rewritten.append('/LIBPATH:' + str(directory_path))
        if inputs == directory / 'inputs':
            paths.update(directory_path.glob('*.lib'))
            paths.update(directory_path.glob('*.pdb'))
    save_json(directory / 'capture.json', {
        'schema': common.SCHEMA, 'name': name, 'prepared': False,
        'cwd': str(cwd), 'original_arguments': values, 'arguments': rewritten,
        'library_directories': [str(p) for p in dict.fromkeys(lib_dirs)],
        'inputs': [common.record(p) for p in sorted(paths)],
        'lib_environment': os.environ.get('LIB', ''),
        'preparation': json.loads(os.environ.get('BALD_CAPTURE_PREPARATION', '{}')),
    })


def main() -> None:
    values = sys.argv[1:]
    if values[:1] == ['--']:
        values = values[1:]
    cwd = Path.cwd()
    flat = common.expand(values, cwd)
    output = common.output_path(flat, cwd)
    name = os.environ.get('BALD_CAPTURE_NAME', '')
    match = os.environ.get('BALD_CAPTURE_MATCH', '')
    directory = Path(os.environ.get('BALD_CAPTURE_DIRECTORY', '.'))
    selected = output is not None and match and (match == '*' or output.name == match)
    if selected and match == '*':
        # Name each link by its start, so a replay can follow build order.
        links = directory / 'links'
        links.mkdir(parents=True, exist_ok=True)
        started = time.time_ns()
        link_directory = links / f'{started}-{os.getpid()}-{output.name}'
        link_directory.mkdir()
        capture(flat, cwd, link_directory, f'{name}:{output.name}', inputs=directory / 'inputs')
        directory = link_directory
    elif selected:
        capture(flat, cwd, directory, name)
    started = time.time_ns()
    result = subprocess.run([os.environ['BALD_CAPTURE_REAL_LINKER'], *values], check=False)
    if selected:
        path = directory / 'capture.json'
        report = json.loads(path.read_text())
        report['reference_exit_code'] = result.returncode
        if match == '*':
            report.update(output_name=output.name, reference_seconds=(time.time_ns() - started) / 1e9)
        save_json(path, report)
    sys.exit(result.returncode)


if __name__ == '__main__':
    main()
