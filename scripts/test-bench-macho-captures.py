#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Check the Mach-O capture scorecard and capture wrapper without linking."""
import tempfile
import unittest
from pathlib import Path

from script_support import load_script

scorecard = load_script('bench-macho-captures.py', 'bench_macho_captures')
wrapper = load_script('capture-macho-link.py', 'capture_macho_link')


class ScorecardTests(unittest.TestCase):
    def test_llvm_links_replay_at_o2(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'exe.args'
            path.write_text('-O3\n-arch\narm64\n')
            self.assertEqual(scorecard.read_args(path, llvm=True), ['-O2', '-arch', 'arm64'])
            self.assertEqual(scorecard.read_args(path, llvm=False), ['-O3', '-arch', 'arm64'])

    def test_ratio_brackets_its_point_estimate(self):
        bald = [10.0, 11.0, 10.5, 10.2, 10.8]
        other = [15.0, 16.5, 15.2, 15.9, 15.4]
        point, low, high = scorecard.ratio(other, bald)
        self.assertAlmostEqual(point, 15.4 / 10.5)
        self.assertLessEqual(low, point)
        self.assertGreaterEqual(high, point)
        self.assertEqual(scorecard.ratio(other, bald), (point, low, high))

    def test_scorecard_rows_are_published_captures(self):
        published = scorecard.json.loads((Path(scorecard.SCRIPTS) / 'artifacts.json').read_text())
        names = set(published['captures-macos-arm64'])
        self.assertLessEqual(set(scorecard.SCORECARD) | set(scorecard.EXTRA), names)


class WrapperTests(unittest.TestCase):
    def test_response_files_and_filelists_expand(self):
        with tempfile.TemporaryDirectory() as directory:
            scratch = Path(directory)
            (scratch / 'list').write_text('a.o\nb.o\n')
            (scratch / 'args.rsp').write_text(f"-arch arm64 '{scratch}/with space.o'\n")
            expanded = wrapper.expand([f'@{scratch}/args.rsp', '-filelist', f'{scratch}/list,/objects',
                                       '-filelist', f'{scratch}/list', '-o', 'out'])
            self.assertEqual(expanded, ['-arch', 'arm64', f'{scratch}/with space.o', '/objects/a.o',
                                        '/objects/b.o', 'a.o', 'b.o', '-o', 'out'])


if __name__ == '__main__':
    unittest.main()
