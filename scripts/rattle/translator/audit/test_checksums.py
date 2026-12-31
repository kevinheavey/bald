"""Negative controls for checksum results, instruction widths and traces."""
from collections import Counter
from pathlib import Path
import tempfile
import unittest

import cache_release
import twox_release
import twox_trace
from vector_ops import arithmetic


def block(bits):
    name = "xmm" if bits == 128 else "ymm"
    return [line.replace("ymm", name) for line in [
        "vxorps 0x20(%rdx),%ymm0,%ymm1",
        "vpalignr $0x8,%ymm0,%ymm0,%ymm0",
        "vpaddq %ymm0,%ymm2,%ymm2",
        "vpsrlq $0x20,%ymm1,%ymm0",
        "vpmuludq %ymm0,%ymm1,%ymm0",
        "vpaddq %ymm0,%ymm2,%ymm0",
    ]] * (512 // bits)


class Checksums(unittest.TestCase):
    def test_proof_failures_are_separate(self):
        raw = "error: no rule proves this statement: this makes or follows a raw pointer"
        foreign = "error: a proved function uses `rt_cpu::bald_cpu_avx2`, which is foreign and unsafe"

        def report(label, item):
            return (f"ERROR: BUILD: Checking the theorem of {label} failed: (Exit 1): "
                    f"error executing RattleTheorem command\n{item}\nfound 1 error\n")

        action = report("//cpu:rt_cpu", foreign) + report("//lib:twox_hash.tests", raw)
        result = twox_release.diagnostics("//lib", "//cpu", action)
        self.assertFalse(result["library_theorem"])
        self.assertEqual(result["diagnostics"], {"raw": 1, "foreign": 1})
        for bad in (action.replace("tests", "other"), action.replace("found 1", "found 2"),
                    action.replace(foreign, raw), action.replace(raw, "error: missing method"),
                    action + "ERROR: missing input\n", ""):
            with self.assertRaises((RuntimeError, ValueError)):
                twox_release.diagnostics("//lib", "//cpu", bad)

    def test_complete_observations(self):
        data = [f"{n % 32} {n} 1 2 3 4 5 6 7" for n in twox_release.LENGTHS]
        data += [f"{i} {n} 1 2 3 4 5 6 7" for i in range(32) for n in twox_release.ALIGNMENTS]
        data += [f"{i} {n} 1 2 3 4" for i in range(261) for n in twox_release.PARAMETERS]
        text = "\n".join(data).encode()
        self.assertEqual(2053, twox_release.rows(text))
        for bad in [text + b"\n0", text.split(b"\n", 1)[1], text[:-1], text.replace(b" 4 ", b" x ", 1)]:
            with self.assertRaises(ValueError):
                twox_release.rows(bad)

    def test_cache(self):
        data = [f"revision {v}" for v in [0, 1, 1 << 64, (1 << 127) + 7, (1 << 128) - 1]]
        data += [f"keys {k} 4 5 6" for k in (0, 2, 1026)]
        for size in cache_release.LENGTHS:
            data.append(f"identity {size} 1 2")
            for limit in [0, size // 2, size, size + 1, size + 4096, size + 8255]:
                data.extend(f"file {size} {limit} {i} 4 true 6" for i in range(7))
        text = "\n".join(data).encode()
        self.assertEqual(782, cache_release.rows(text))
        for bad in [text[:-1], text.replace(b"true", b"1", 1), text.replace(b"keys 0", b"keys 1", 1)]:
            with self.assertRaises(ValueError):
                cache_release.rows(bad)

    def test_preserve_existing_tests(self):
        folder = cache_release.INPUT / "tests"
        original = cache_release.client(folder)
        with tempfile.TemporaryDirectory() as work:
            for name in ("table_checks.rs", "rewritten_checks.rs"):
                (Path(work) / name).write_bytes((folder / name).read_bytes())
            self.assertEqual(original, cache_release.client(Path(work)))
            path = Path(work) / "table_checks.rs"
            path.write_bytes(path.read_bytes().replace(b"#[test]", b""))
            with self.assertRaises(ValueError):
                cache_release.client(Path(work))

    def test_packed(self):
        for bits in (128, 256):
            good = block(bits)
            self.assertEqual(512 // bits, arithmetic("accumulate", bits, good)["vpmuludq"])
            for bad in (good[1:], good + ["imul %eax,%ecx"], ["vpxor %ymm1,%ymm1,%ymm0", *good[1:]],
                        [op.replace("vpmuludq", "vpmulld") for op in good],
                        [op.replace("0x20,", "0x21,") for op in good],
                        [op.replace("$0x8,", "$0x7,") for op in good],
                        [op.replace("vxorps", "vxorpsx") for op in good],
                        good[:4] + block(384 - bits)[4:5] + good[5:]):
                with self.assertRaises(ValueError):
                    arithmetic("accumulate", bits, bad)

    def test_specialized_execution(self):
        for path, reg, other in [("sse2", "xmm", "avx2"), ("avx2", "ymm", "sse2")]:
            body = f"0x012: c5 ed f4 91     vpmuludq %{reg}0, %{reg}1, %{reg}2\n"
            for name in [f"twox_hash::xxhash3::large::{path}::accumulate_{path}",
                         f"_RNvNtNtNtCslbOIc7AuItC_9twox_hash7xxhash35large4{path}15accumulate_{path}",
                         f"twox_hash::xxhash3::streaming::example::do_{path}#beef"]:
                good = "IN: " + name + "\n" + body
                self.assertEqual(1, twox_release.observed(good, path))
                for bad in [good.replace("twox_hash", "bad_twox_hash"),
                            good.replace("pmuludq", "pmuludq_wrong"),
                            good.replace(reg, "zmm", 1), good + good.replace(path, other),
                            good.replace(path, path + "_other")]:
                    with self.assertRaises(ValueError):
                        twox_release.observed(bad, path)

    def test_dispatch_counts(self):
        body = ("IN: twox_hash::large\n"
                "0x100:  c5 ed f4 91             vpmuludq %ymm0,%ymm1,%ymm2\n"
                "0x104:  c5 fc 11 87 18 01 00 00 vmovups %ymm0, 0x118(%rdi)\n")
        trace = "Trace 0: 0x01 [0000/00000100/1040/0020] twox_hash::large\n"
        records = twox_trace.instructions((body + trace * 2).splitlines(True))
        self.assertEqual(records, Counter(instructions=4, vector_stores=2, vpmuludq_256=2))
        for bad in [body, trace, body + trace.replace("/00000100/", "/221/"),
                    body.replace("ymm", "xmm") + trace]:
            with self.assertRaises(ValueError):
                twox_trace.instructions(bad.splitlines(True))
        a = Counter(vpmuludq_256=2301)
        b = Counter(vpmuludq_256=4601)
        c = Counter(vpmuludq_256=6901)
        self.assertEqual(twox_trace.increment([a, b, c])["vpmuludq_256"], 2300)
        for bad in [[a, a, a], [a, c, b], [a, b, c + Counter(vector_stores=1)]]:
            with self.assertRaises(ValueError):
                twox_trace.increment(bad)


if __name__ == "__main__":
    unittest.main()
