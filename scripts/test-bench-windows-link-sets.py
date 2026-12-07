#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Regression checks for link-set capture and concurrent replay summaries."""
import argparse
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from script_support import load_script

bench = load_script('bench-windows-link-sets.py', 'bench_link_sets')
capture = load_script('capture-windows-link.py', 'capture_link_sets')


# Captures resolve libraries through LIB too, which a Windows build shell sets.
@patch.dict('os.environ', {'LIB': ''})
class LinkSetTests(unittest.TestCase):
    def test_set_links_share_inputs_and_leave_libraries_to_preparation(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'lib').mkdir()
            (root / 'lib/kernel32.lib').write_bytes(b'!<arch>\n')
            (root / 'main.obj').write_bytes(b'object')
            links = root / 'set/links'
            for name in ('a', 'b'):
                capture.capture(['main.obj', f'/LIBPATH:{root / "lib"}', f'/OUT:{name}.exe'], root, links / name,
                                name, inputs=root / 'set/inputs')
            first, second = (json.loads((links / name / 'capture.json').read_text()) for name in ('a', 'b'))
            # One preserved copy serves both links; neither records the library directory's files.
            self.assertEqual(first['arguments'][0], second['arguments'][0])
            self.assertEqual(len(list((root / 'set/inputs').iterdir())), 1)
            self.assertEqual([Path(item['path']).name for item in first['inputs']], ['main.obj'])
            self.assertEqual(first['library_directories'], [str((root / 'lib').resolve())])

    def test_single_capture_still_records_library_directories(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'lib').mkdir()
            (root / 'lib/kernel32.lib').write_bytes(b'!<arch>\n')
            (root / 'main.obj').write_bytes(b'object')
            capture.capture(['main.obj', f'/LIBPATH:{root / "lib"}'], root, root / 'capture', 'fixture')
            manifest = json.loads((root / 'capture/capture.json').read_text())
            self.assertIn('kernel32.lib', {Path(item['path']).name for item in manifest['inputs']})

    def test_arguments(self):
        self.assertEqual(bench.parse_arm(r'base=C:\x\bald.exe')[0], 'base')
        self.assertEqual(bench.parse_pile(r'D:\w\curl-capture:12'), (Path(r'D:\w\curl-capture').resolve(), 12))
        for bad in ('missing', r'D:\w:0', r'D:\w:x'):
            with self.assertRaises(argparse.ArgumentTypeError):
                bench.parse_pile(bad)
        self.assertEqual(bench.replay_kind('rad-large-pages'), 'rad-large-pages')
        self.assertEqual(bench.replay_kind('main'), 'bald')

    def test_ratios_pair_trials_with_the_first_arm(self):
        row = lambda makespan, cpu: {'makespan_seconds': makespan, 'cpu_seconds': cpu, 'median_link_seconds': 0.1,
                                     'peak_commit_bytes': 2**30}
        trials = {'base': [row(1.0, 10.0), row(2.0, 20.0)], 'candidate': [row(0.5, 5.0), row(1.0, 10.0)]}
        summary = bench.summarize(trials, 'base')
        self.assertEqual(summary['candidate']['makespan_seconds_over_base'], 0.5)
        self.assertEqual(summary['candidate']['cpu_seconds_over_base'], 0.5)
        self.assertEqual(summary['base']['peak_commit_gib'], 1.0)
        self.assertNotIn('makespan_seconds_over_base', summary['base'])


if __name__ == '__main__':
    unittest.main()
