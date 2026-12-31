"""Controls for preserving a public move without exposing private fields."""
from pathlib import Path
from subprocess import CompletedProcess
import tempfile
import unittest

from memchr_release import check_proof
from yaml_release import HELPER, NAME, REQUEST, SCANNER, check_moves, corpus, framed, tree_hash


class YamlTests(unittest.TestCase):
    def test_llvm_records(self):
        cases = corpus()
        self.assertEqual(len(cases), 484)
        self.assertEqual(sum(b"block value=" in row for _, row in cases), 87)
        self.assertEqual(sum(b"failed=1 " in row for _, row in cases), 301)
        self.assertEqual(sum(len(row) for _, row in cases), 233721)
        self.assertEqual(framed([(b"\0\n", b"")]), b"\2\0\0\0\0\n\0\0\0\0")

    def test_exact_changes(self):
        with tempfile.TemporaryDirectory() as tmp:
            source, staged, expected, entries = {}, {}, {}, {}
            original = {
                NAME: b"pub fn read(token: bald_llvm_yaml_scanner::Token) -> String { token.value }\n",
                SCANNER: b"pub struct Token { private: u8, pub value: String }\n",
            }
            revised = {
                NAME: original[NAME].replace(b"token.value", b"::bald_llvm_yaml_scanner::__rattle_extract_token_value(token)"),
                SCANNER: original[SCANNER] + b"\n#[doc(hidden)]\n#[inline(always)]\n"
                         b"pub fn __rattle_extract_token_value(owner: Token) -> String { owner.value }\n",
            }
            for name in original:
                source[name] = Path(tmp, name, "original")
                source[name].mkdir(parents=True)
                (source[name] / "lib.rs").write_bytes(original[name])
                staged[name] = Path(tmp, name, "staged")
                (staged[name] / "src").mkdir(parents=True)
                (staged[name] / "src/lib.rs").write_bytes(revised[name])
                expected[name] = dict(original_sha256=tree_hash(source[name]))
                site = dict(consumer=REQUEST, provider=REQUEST + "-scanner", record="Token", field="value",
                            helper=HELPER, cleanup=[], reason="sole owning field", byte=original[NAME].index(b"token.value"))
                entries[name] = dict(transformations=[dict(**expected[name], rule="owned field extraction", sites=[site])])

            def check():
                check_moves(entries, source, staged, expected)

            check()
            for name, before, after in [(NAME, b"(token)", b"(token.clone())"),
                                        (SCANNER, b"private:", b"pub private:"),
                                        (SCANNER, b"owner.value", b"owner.value.clone()")]:
                changed = staged[name] / "src/lib.rs"
                changed.write_bytes(revised[name].replace(before, after))
                with self.assertRaisesRegex(ValueError, "unexpected edit"):
                    check()
                changed.write_bytes(revised[name])
            for name in (SCANNER, NAME):
                site = entries[name]["transformations"][0]["sites"][0]
                site["cleanup"] = ["private"]
                with self.assertRaisesRegex(ValueError, "unexpected ownership"):
                    check()
                site["cleanup"] = []
                stray = staged[name] / "src/extra.rs"
                stray.touch()
                with self.assertRaisesRegex(ValueError, "module change"):
                    check()
                stray.unlink()
            check()

    def test_a_client_error_cannot_pass_as_a_dependency_failure(self):
        def proof(target, message):
            diagnostic = (f"ERROR: Checking the theorem of {target} failed: (Exit 1): "
                          "executing RattleTheorem command\n"
                          f"error: {message}\nfound 1 error\n")
            return check_proof(CompletedProcess([], 1, stderr=diagnostic), "//memchr", "//cpu")
        pointer = "no rule proves this statement: this makes or follows a raw pointer"
        self.assertFalse(proof("//memchr:memchr", pointer)["verdict"])
        with self.assertRaisesRegex(RuntimeError, "unexpected proof targets"):
            proof("//bald_llvm_yaml:bald_llvm_yaml", pointer)
        with self.assertRaisesRegex(RuntimeError, "unexpected proof failure"):
            proof("//memchr:memchr", "invalid program")
