import unittest

import bald_codec_source as source
import bald_codec_tests as suite


class DecompressionTests(unittest.TestCase):
    def test_sections_preserve_lazy_policy_and_slice_identity(self):
        controls = source.sources()
        self.assertEqual(set(controls), set(source.DEPS))
        for key, count in source.COUNTS.items():
            self.assertEqual(controls[key].count("#[test]"), count)
        body = controls[source.DECODE]
        self.assertNotIn("LinkStorage::new()", body)
        self.assertIn("crate::policy(true, false)", body)
        self.assertIn("crate::policy(false, false)", body)
        self.assertIn("std::ptr::eq(a, b)", body)
        guest = source.records(body)
        self.assertIn("a.len() == b.len() && a.as_ptr() == b.as_ptr()", guest)
        self.assertIn("header.sh_size.__bald_load_integer() - 4", guest)
        for mutation in ["\nheader.sh_size;", "\nsh_name: 4,", "\nstd::ptr::eq(a, b);"]:
            with self.assertRaises(ValueError):
                source.records(body + mutation)

    def test_elf_policy_and_packed_reads(self):
        body = source.elf(True)
        self.assertNotIn("LinkStorage::new()", body)
        self.assertIn("ImagePolicy { relocatable: true }", body)
        self.assertEqual(body.count("ImagePolicy { relocatable: false }"), 2)
        self.assertIn("bald_input_be64::transcode(par,", body)
        self.assertIn("bald_input_decompress::inflate(", body)
        self.assertIn("r_addend.__bald_load_integer()", body)
        self.assertNotIn("__bald_load_integer", source.elf(False))

    def test_stored_capacity_control_preserves_assertions(self):
        raw = source.encoder(exact=False)
        focused = source.encoder(exact=True)
        self.assertEqual(raw.count("#[test]"), 9)
        self.assertEqual(focused.count("#[test]"), 9)
        self.assertIn(r'b"prefix\0".to_vec()', raw)
        self.assertIn("Vec::with_capacity(prefix.len())", focused)
        self.assertEqual([s for s in raw.splitlines() if "assert" in s],
                         [s for s in focused.splitlines() if "assert" in s])
        self.assertIn("assert!(actual.capacity() <= expected.capacity());", focused)

    def test_harness_must_execute_the_same_assertions(self):
        crate = source.ELF
        cases = ["a", "b", "c", "d"]
        names = "".join(name + ": test\n" for name in cases)
        entries = {name: f"{i:016x}" for i, name in enumerate(cases)}
        menu = "".join(f"{ident} {crate}::{name}\n" for name, ident in entries.items())
        self.assertEqual(suite.selection(crate, names, menu), entries)
        for mutant in [menu.replace("d\n", "a\n"), menu.replace("d\n", "e\n"),
                       menu.replace("d\n", "d panics \n"), menu.replace("3 ", "2 "),
                       menu.replace(crate, "other"), menu.split("\n", 1)[1]]:
            with self.assertRaises(ValueError):
                suite.selection(crate, names, mutant)
        for mutant in [names.replace("d:", "a:"), names.replace("d:", "e:"), names.replace("test", "benchmark")]:
            with self.assertRaises(ValueError):
                suite.selection(crate, mutant, menu)


if __name__ == "__main__":
    unittest.main()
