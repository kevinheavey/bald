#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Guard the cross-target corpus generator and link harness without toolchains."""
from pathlib import Path
import tempfile
import unittest

from script_support import load_script


GEN = load_script('generate-cross-elf-corpus.py', 'cross_corpus')
BENCH = load_script('bench-cross-elf.py', 'cross_bench')
LINUX_CROSS = load_script('bench-linux-cross.py', 'linux_cross_bench')
PREPARE = load_script('prepare-linux-cross.py', 'linux_cross_prepare')


class GeneratorTests(unittest.TestCase):
    def test_sources_are_deterministic_and_cover_the_features(self):
        first = GEN.tu_source(3, 50, 40, ifunc=True, pad=4096)
        self.assertEqual(first, GEN.tu_source(3, 50, 40, ifunc=True, pad=4096))
        for feature in ('aligned(64)', 'tls_model("local-dynamic")', 'tls_model("initial-exec")',
                        '__attribute__((common))', '__attribute__((weak))', 'ifunc("resolve_3")',
                        '.space 4096', 'int (*const tab_3'):
            self.assertIn(feature, first)
        plain = GEN.tu_source(3, 50, 40, ifunc=False, pad=0)
        self.assertNotIn('ifunc', plain)
        self.assertNotIn('.space', plain)

    def test_every_called_function_is_defined(self):
        tus, funcs = 7, 20
        sources = [GEN.tu_source(i, tus, funcs, ifunc=False, pad=0) for i in range(tus)]
        defined = {f'f_{i}_{j}' for i in range(tus) for j in range(funcs)}
        for source in sources:
            for line in source.splitlines():
                if line.startswith('int f_') and line.endswith('(int);'):
                    self.assertIn(line[4:-6], defined)

    def test_freestanding_main_carries_an_entry_and_tls_stubs(self):
        hosted = GEN.main_source(10, 1, True)
        self.assertIn('printf', hosted)
        self.assertNotIn('_start', hosted)
        free = GEN.main_source(10, 0, False)
        self.assertIn('void _start(void)', free)
        self.assertIn('__tls_get_addr', free)

    def test_driver_arguments_drop_the_plugin_and_output(self):
        text = ('gcc version 13\n'
                ' "/usr/libexec/gcc/cc1" "-quiet" "x.c"\n'
                ' /usr/libexec/gcc/x86_64-linux-gnu/13/collect2 -plugin /p/liblto.so '
                '-plugin-opt=/p/lto-wrapper --sysroot=/ --build-id -m elf_x86_64 -pie '
                '-o OUT /lib/Scrt1.o a.o -lc\n')
        self.assertEqual(GEN.driver_link_arguments(text),
                         ['--build-id', '-m', 'elf_x86_64', '-pie', '/lib/Scrt1.o', 'a.o', '-lc'])
        clang = ' "/usr/bin/ld" "-pie" "-m" "elf64lriscv" "-o" "OUT" "a.o"\n'
        self.assertEqual(GEN.driver_link_arguments(clang), ['-pie', '-m', 'elf64lriscv', 'a.o'])

    def test_targets_name_their_emulations(self):
        for name, config in GEN.TARGETS.items():
            self.assertTrue(config['emulation'], name)
            if config.get('qemu'):
                self.assertTrue(config.get('hosted') and config.get('sysroot'), name)


class HarnessTests(unittest.TestCase):
    def test_linux_cross_workloads_name_a_reference_for_every_flavor(self):
        flavors = {flavor for flavor, _ in PREPARE.RUST_TARGETS.values()} | {'darwin', 'link'}
        self.assertLessEqual(flavors, set(LINUX_CROSS.REFERENCE))
        self.assertEqual(PREPARE.REFERENCE, LINUX_CROSS.REFERENCE)

    def test_recorded_links_are_relocated_into_the_workload(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            for path in ('inputs/src/main.o', 'inputs/usr/lib/crt2.o', 'inputs/usr/lib/libc.a'):
                (directory / path).parent.mkdir(parents=True, exist_ok=True)
                (directory / path).write_bytes(b'')
            argv = ['-m', 'i386pep', '-o', 'out/a.exe', 'main.o', '/usr/lib/../lib/crt2.o',
                    '-L/usr/lib', '-L', '/usr/lib', '-L/missing', '-lc', '--gc-sections']
            arguments, built = PREPARE.relocate(argv, Path('/src'), directory)
        self.assertEqual(built, Path('/src/out/a.exe'))
        self.assertEqual(arguments, ['-m', 'i386pep', '-o', '{output}', 'inputs/src/main.o',
                                     'inputs/usr/lib/crt2.o', '-Linputs/usr/lib', '-L',
                                     'inputs/usr/lib', '-L/missing', '-lc', '--gc-sections'])

    def test_a_crash_is_never_a_plausible_run(self):
        self.assertTrue(BENCH.plausible((0, '123\n')))
        self.assertTrue(BENCH.plausible((1, '124\n')))
        self.assertFalse(BENCH.plausible((-11, '')))
        self.assertFalse(BENCH.plausible((0, '')))
        self.assertFalse(BENCH.plausible(('link failed: x',)))

    def test_linker_arguments_split_like_a_shell(self):
        self.assertEqual(BENCH.parse_linker("bald=target/release/bald --no-fork"),
                         ('bald', ['target/release/bald', '--no-fork']))
        with self.assertRaises(Exception):
            BENCH.parse_linker('bald')


if __name__ == '__main__':
    unittest.main()
