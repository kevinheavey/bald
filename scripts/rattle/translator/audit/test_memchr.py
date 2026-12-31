"""Negative controls for the two CPU paths in the full release search audit."""
import unittest

from memchr_release import observed


def sample(path, native):
    width, suffix = ("ymm", "avx2") if path == "avx2" else ("xmm", "impl")
    result = ""
    for name in ("count", "memchr", "memchr2", "memchr3", "memrchr", "memrchr2", "memrchr3"):
        if native:
            result += f"\nIN: _RNvNtCsd4_6memchr4arch6x86_646memchr{len(name)+4}{name}_raw9find_{path}\n"
        else:
            result += f"\nIN: memchr::arch::x86_64::memchr::{name}_raw::block-1::find_{path}\n"
    if native:
        return result
    for kind in ["One", "Two", "Three"]:
        for op in ["find", "rfind"] + (["count"] if kind == "One" else []):
            result += (f"\nIN: memchr::arch::x86_64::{path}::memchr::impl-{kind}::{op}_raw_{suffix}\n"
                       f"0x012: c5 fd 74 0e     vpcmpeqb (%rsi), %{width}0, %{width}1\n"
                       f"0x016: c5 fd d7 c9     vpmovmskb %{width}1, %ecx\n")
    for strategy in ["empty", "one_byte", "two_way", "two_way_with_prefilter", path]:
        result += f"\nIN: memchr::memmem::searcher::searcher_kind_{strategy}\n"
    return result + f"\nIN: memchr::memmem::searcher::prefilter_kind_{path}\n"


class DispatchTests(unittest.TestCase):
    def test_dispatch(self):
        for path, other in [("avx2", "sse2"), ("sse2", "avx2")]:
            for native in [False, True]:
                text = sample(path, native)
                good = observed(text, path, native)
                self.assertEqual(good if native else good["loops"], 7)
                for bad in (text.replace("count_raw", "memchr_raw"),
                            text.replace("find_" + path, "find_" + other, 1),
                            text + sample(other, native),
                            text.replace("memchr3_raw", "unrelated::memchr3_raw")):
                    with self.assertRaises(ValueError):
                        observed(bad, path, native)
            with self.assertRaises(ValueError):
                observed(sample(path, True).replace("9count", "8count"), path, True)

    def test_instructions_and_strategy(self):
        for path, width, wrong in [("avx2", "ymm", "xmm"), ("sse2", "xmm", "ymm")]:
            text = sample(path, False)
            for bad in (text.replace(width, wrong),
                        text.replace("pmovmskb", "pmovmskbx", 1),
                        text.replace("vpcmpeqb", "novpcmpeqb", 1),
                        text.replace("0x016:", "comment:", 1),
                        text.replace("impl-Two::find", "impl-One::find"),
                        text.replace("searcher_kind_empty", "missing::searcher_kind_empty"),
                        text.replace("prefilter_kind_", "searcher_kind_")):
                with self.assertRaises(ValueError):
                    observed(bad, path, False)
