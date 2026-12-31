import struct
import unittest

import alloc_pages as pages


def sample(cpus):
    rows = [f"cpus {cpus}"]
    calls = []
    for i, (advise, size, align, larger) in enumerate(pages.REQUESTS):
        for j, (verb, length) in enumerate([("alloc", size), ("grow", larger)]):
            address = ((i * 2 + j + 1) << 24) + align
            rows.append(f"{verb} {address} {length} {align}")
            if advise and length >= pages.CHUNK:
                lead = -address % pages.PAGE
                full = length - lead - (address + length) % pages.PAGE
                calls.append(f"madvise({hex(address + lead)}, {full}, MADV_HUGEPAGE) = 0")
    options = struct.pack("<12i", -3, 1 << 30, 1, -1, 2147483647, 1, -8, 1, 1, -8, cpus * 8, 1)
    return "\n".join([*rows, "complete"]), options, "\n".join([*calls, "+++ exited with 0 +++"])


class AllocPages(unittest.TestCase):
    def test_estimate_and_actual_glibc_call(self):
        rust = sample(4)
        rattle = sample(5)
        for data, end in [(rust, 32), (rattle, 40)]:
            observed = pages.observations(*data, 5)
            self.assertEqual(observed["mallopt"][-1], (-8, end, 1))
            self.assertEqual(observed["huge_page_calls"], 7)
        with self.assertRaisesRegex(ValueError, "options"):
            pages.observations(rust[0], rattle[1], rust[2], 5)
        with self.assertRaisesRegex(ValueError, "affinity"):
            pages.observations(*rattle, 4)
        for damaged in (rust[1][12:], rust[1] + b"?", rust[1][:-4] + bytes(4)):
            with self.assertRaisesRegex(ValueError, "options"):
                pages.observations(rust[0], damaged, rust[2], 5)

    def test_advice_requires_exact_whole_pages_and_threshold(self):
        rows, options, trace = sample(4)
        parts = trace.splitlines()
        for damaged in (parts[1:], parts[:1] + parts, parts[1:3] + parts[:1] + parts[3:],
                        [parts[0].replace("2093056", "2097152"), *parts[1:]],
                        [parts[0].replace("HUGEPAGE", "NOHUGEPAGE"), *parts[1:]],
                        [parts[0].replace("= 0", "= -1 EINVAL"), *parts[1:]]):
            with self.assertRaisesRegex(ValueError, "whole-page"):
                pages.observations(rows, options, "\n".join(damaged), 4)
        with self.assertRaisesRegex(ValueError, "misaligned"):
            pages.observations(rows.replace("16781312", "16781313"), options, trace, 4)

    def test_ordinary_cpu_query_and_allocation_code_preserved(self):
        src = b"use std::alloc::{GlobalAlloc, Layout, System};\nfn allocate() { System.alloc(layout); }\n"
        out = src.replace(b"std::alloc", b"rt_system ") + (
            b"\n#[doc(hidden)]\npub mod __bald_dispatch {\n"
            b"pub use ::bald_memory_advice::__bald_dispatch::{ForwardClone};\n}\n")
        tuning = b'#[cfg(all(target_os = "linux", target_env = "gnu"))]\n' * 3 + b"available_parallelism()"
        emitted = tuning.replace(b'target_env = "gnu"', b"all()")
        pages.checked_source(src, out, tuning, emitted)
        with self.assertRaisesRegex(ValueError, "glibc tuning"):
            pages.checked_source(src, out, tuning, emitted.replace(b"available_parallelism()", b"5"))
        with self.assertRaisesRegex(ValueError, "allocation"):
            pages.checked_source(src, out.replace(b".alloc(", b".alloc_zeroed("), tuning, emitted)
