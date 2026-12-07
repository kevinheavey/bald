#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
# /// script
# requires-python = ">=3.13"
# dependencies = ["zstandard==0.23.0"]
# ///
"""Check artifact packing and restoring without the network."""
import argparse
import os
import tempfile
import unittest
from pathlib import Path

from script_support import load_script

artifacts = load_script('artifacts.py', 'artifacts')


def tree(root: Path) -> dict[str, bytes]:
    return {path.relative_to(root).as_posix(): path.read_bytes() for path in root.rglob('*') if path.is_file()}


class ArtifactTests(unittest.TestCase):
    def pack(self, scratch: Path, limit: int) -> Path:
        source = scratch / 'source'
        for name, data in {'a.lib': b'a' * 700, 'nested/b.obj': b'b' * 600, 'nested/c.txt': b'c'}.items():
            (source / name).parent.mkdir(parents=True, exist_ok=True)
            (source / name).write_bytes(data)
        original, artifacts.PART_LIMIT = artifacts.PART_LIMIT, limit
        try:
            artifacts.pack_tree(argparse.Namespace(directory=source, name='tool', key='k1', kind='tools',
                                                   platform='test', out=scratch / 'out'))
        finally:
            artifacts.PART_LIMIT = original
        return scratch / 'out' / 'tool-k1.json'

    def fetch(self, manifest: Path, root: Path) -> None:
        artifacts.fetch(argparse.Namespace(source=manifest, root=root, name='tool', kind='tools', platform='test'))

    def test_files_group_into_parts_and_restore_exactly(self):
        with tempfile.TemporaryDirectory() as directory:
            scratch = Path(directory)
            manifest = self.pack(scratch, limit=1000)
            parts = artifacts.json.loads(manifest.read_text())['parts']
            # Whole files are grouped, never split, under the part limit.
            self.assertEqual(len(parts), 2)
            self.assertEqual(sum(part['files'] for part in parts), 3)
            self.fetch(manifest, scratch / 'restored')
            self.assertEqual(tree(scratch / 'restored'), tree(scratch / 'source'))

    def test_a_prefix_entry_packs_with_its_symlinks(self):
        with tempfile.TemporaryDirectory() as directory:
            scratch = Path(directory)
            prefix = scratch / 'prefix'
            (prefix / 'tool' / 'bin').mkdir(parents=True)
            (prefix / 'tool' / 'bin' / 'multi').write_text('#!/bin/sh\n')
            (prefix / 'tool' / 'bin' / 'alias').symlink_to('multi')
            (prefix / 'tool-arm' / 'bin').mkdir(parents=True)
            (prefix / 'tool-arm' / 'bin' / 'ld').symlink_to(prefix / 'tool' / 'bin' / 'multi')
            (prefix / 'other').mkdir()
            (prefix / 'other' / 'unrelated').write_text('not packed')
            notice = scratch / 'COPYING'
            notice.write_text('license')
            artifacts.pack_tree(argparse.Namespace(directory=prefix, name='tool', key='k', kind='tools', platform='test',
                                                   out=scratch / 'out', license=[notice], only=['tool', 'tool-arm'],
                                                   license_prefix='tool/licenses'))
            root = scratch / 'restored'
            self.fetch(scratch / 'out' / 'tool-k.json', root)
            self.assertEqual(sorted(tree(root)), ['tool-arm/bin/ld', 'tool/bin/alias', 'tool/bin/multi',
                                              'tool/licenses/COPYING'])
            self.assertEqual((root / 'tool' / 'bin' / 'alias').readlink(), Path('multi'))
            # Windows reads an absolute link target back in its verbatim form.
            target = str((root / 'tool-arm' / 'bin' / 'ld').readlink()).removeprefix(r'\\?' + '\\')
            self.assertEqual(Path(target), prefix / 'tool' / 'bin' / 'multi')

    def test_a_changed_part_is_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            scratch = Path(directory)
            manifest = self.pack(scratch, limit=1 << 20)
            part = scratch / 'out' / artifacts.json.loads(manifest.read_text())['parts'][0]['asset']
            part.write_bytes(part.read_bytes() + b'\0')
            with self.assertRaises(SystemExit):
                self.fetch(manifest, scratch / 'restored')

    # Mach-O captures, and the POSIX paths their arguments record, are made
    # and packed on macOS; the packer reads only `/`-rooted paths as absolute.
    @unittest.skipIf(os.name == 'nt', 'Mach-O captures are packed on macOS')
    def test_a_macho_capture_replays_where_it_is_fetched(self):
        with tempfile.TemporaryDirectory() as directory:
            scratch = Path(directory).resolve()
            capture = scratch / 'caps' / 'tool'
            (capture / 'inputs').mkdir(parents=True)
            (capture / 'links').mkdir()
            (capture / 'inputs' / '0-main.o').write_bytes(b'object')
            (capture / '1.macho-reuse').write_bytes(b'cache')
            (capture / 'corpus.json').write_text('{}')
            toolchain = scratch / 'toolchain.a'
            toolchain.write_bytes(b'host')
            (capture / 'links' / 'exe.args').write_text('\n'.join([
                '-arch', 'arm64', f'{capture}/inputs/0-main.o', str(toolchain),
                f'-L{scratch}/build/out', '-lSystem']) + '\n')
            artifacts.pack_macho_capture(argparse.Namespace(
                name='tool', capture=capture, platform='test', out=scratch / 'out', license=[], cargo_lock=None))
            manifest, = (scratch / 'out').glob('tool-*.json')
            data = artifacts.json.loads(manifest.read_text())
            self.assertEqual([entry['path'] for entry in data['host_required']], [str(toolchain)])
            root = scratch / 'restored'
            artifacts.fetch(argparse.Namespace(source=manifest, root=root, name='tool', kind='captures',
                                               platform='test'))
            self.assertEqual(sorted(tree(root / 'tool')), ['corpus.json', 'inputs/0-main.o', 'links/exe.args'])
            self.assertEqual((root / 'tool' / 'links' / 'exe.args').read_text().splitlines(), [
                '-arch', 'arm64', f'{root}/tool/inputs/0-main.o', str(toolchain),
                f'-L{root}/tool/search/0', '-lSystem'])
            self.assertTrue((root / 'tool' / 'search' / '0').is_dir())
            # A different toolchain file stops the fetch unless the caller accepts it.
            toolchain.write_bytes(b'other')
            with self.assertRaises(SystemExit):
                artifacts.fetch(argparse.Namespace(source=manifest, root=root, name='tool', kind='captures',
                                                   platform='test'))
            artifacts.fetch(argparse.Namespace(source=manifest, root=root, name='tool', kind='captures',
                                               platform='test', allow_host_differences=True))

    def test_identical_capture_inputs_are_packed_once_and_restored_twice(self):
        with tempfile.TemporaryDirectory() as directory:
            scratch = Path(directory)
            root = scratch / 'root'
            files = {'build/Game.pdb': b'compiler pdb', 'app-capture/inputs/d1/Game.pdb': b'compiler pdb',
                     'app-capture/inputs/d1/game.lib': b'archive', 'src/main.cpp': b'int main() {}'}
            for name, data in files.items():
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                (root / name).write_bytes(data)
            inputs = [{'path': str(root / name), 'bytes': len(data), 'sha256': artifacts.hashlib.sha256(data).hexdigest()}
                      for name, data in files.items()]
            (root / 'app-capture/capture.json').write_text(artifacts.json.dumps(
                {'inputs': inputs, 'cwd': str(root / 'build'), 'source': {'directory': str(root / 'src')}}))
            artifacts.pack_windows_app(argparse.Namespace(name='app', root=root, platform='test', out=scratch / 'out',
                                                          license=[], cargo_lock=None))
            manifest_path = next((scratch / 'out').glob('app-*.json'))
            manifest = artifacts.json.loads(manifest_path.read_text())
            self.assertEqual(sum(part['files'] for part in manifest['parts']) + len(manifest['copies']), 5)
            self.assertEqual(len(manifest['copies']), 1)
            manifest['capture'] = None  # Restore in place: no capture paths to rewrite.
            manifest_path.write_text(artifacts.json.dumps(manifest))
            artifacts.fetch(argparse.Namespace(source=manifest_path, root=scratch / 'restored', name='app',
                                               kind='captures', platform='test'))
            for name, data in files.items():
                self.assertEqual((scratch / 'restored' / name).read_bytes(), data)

    @unittest.skipUnless(Path('/usr/lib/x86_64-linux-gnu/crti.o').is_file() or Path('/usr/lib/aarch64-linux-gnu/crti.o').is_file(),
                         'needs a Linux host with glibc start files')
    def test_a_linux_capture_leaves_distribution_files_to_the_host(self):
        with tempfile.TemporaryDirectory() as directory:
            scratch = Path(directory).resolve()
            host = next(Path(f'/usr/lib/{triple}-linux-gnu/crti.o') for triple in ('x86_64', 'aarch64')
                        if Path(f'/usr/lib/{triple}-linux-gnu/crti.o').is_file())
            save = scratch / 'bench' / 'app'
            mirrored = save / host.relative_to('/')
            mirrored.parent.mkdir(parents=True)
            mirrored.write_bytes(host.read_bytes())
            # Wild rewrites glibc's linker scripts, so its copy is published.
            (mirrored.parent / 'libc.so').write_text('/* GNU ld script */\nGROUP ( libc.so.6 )\n')
            (save / 'lib').symlink_to('usr/lib')
            build = save / 'var' / 'build'
            (build / 'raw-dylibs').mkdir(parents=True)
            (build / 'main.o').write_bytes(b'object')
            (build / '00007-crti.o').write_bytes(host.read_bytes())
            (save / 'run-with').write_text('#!/bin/sh\n')
            artifacts.pack_linux_capture(argparse.Namespace(
                name='app', capture=save, platform='test', out=scratch / 'out', license=[], cargo_lock=[],
                crates_from_objects=False))
            manifest, = (scratch / 'out').glob('app-*.json')
            data = artifacts.json.loads(manifest.read_text())
            self.assertEqual(sorted(entry['path'] for entry in data['host_inputs']),
                             sorted(['app/var/build/00007-crti.o', f'app/{host.relative_to("/")}']))
            self.assertEqual(sum(part['files'] for part in data['parts']), 3)
            root = scratch / 'restored'
            artifacts.fetch(argparse.Namespace(source=manifest, root=root, name='app', kind='captures',
                                               platform='test'))
            self.assertEqual(tree(root / 'app'), tree(save))
            self.assertEqual((root / 'app' / 'lib').readlink(), Path('usr/lib'))
            self.assertTrue((root / 'app' / 'var' / 'build' / 'raw-dylibs').is_dir())

    def test_only_paths_under_the_old_root_move(self):
        moved = artifacts.rewrite_root(
            {'a': [r'D:\Work\x.obj', r'C:\tools\y.lib', r'-DCMAKE_LINKER=D:\work\bin\link.exe',
                   r'D:\work-other\z.obj', r'D:\work'], 'n': 3},
            r'D:\work', r'E:\new')
        self.assertEqual(moved, {'a': [r'E:\new\x.obj', r'C:\tools\y.lib', r'-DCMAKE_LINKER=E:\new\bin\link.exe',
                                       r'D:\work-other\z.obj', r'E:\new'], 'n': 3})

    def test_recipes_under_different_roots_share_a_key(self):
        recipe = lambda root: {'configure': [f'{root}\\python\\cmake.exe', f'-DCMAKE_LINKER={root}\\bin\\lld.exe'],
                               'compiler': {'path': r'C:\tools\clang-cl.exe'}}
        self.assertEqual(artifacts.recipe_key(recipe(r'D:\one'), r'D:\one'),
                         artifacts.recipe_key(recipe(r'E:\two'), r'E:\two'))
        self.assertNotEqual(artifacts.recipe_key(recipe(r'D:\one'), r'D:\one'),
                            artifacts.recipe_key(recipe(r'D:\one'), r'D:\other'))


if __name__ == '__main__':
    unittest.main()
