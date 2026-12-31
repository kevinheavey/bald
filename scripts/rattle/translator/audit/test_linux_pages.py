"""Check the exact policies and ownership transitions reported by linux_pages."""
import unittest

from linux_pages import trace


class PageTrace(unittest.TestCase):
    def test_mapping_size_advice_and_owner(self):
        example = """mmap(NULL, 4096, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0) = 0x1000
madvise(0x1000, 4096, MADV_NOHUGEPAGE) = 0
mremap(0x1000, 4096, 8192, MREMAP_MAYMOVE) = 0x3000
munmap(0x3000, 8192)                    = 0
mmap(NULL, 524288, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0) = 0x4000
madvise(0x4000, 524288, MADV_DONTNEED) = 0
munmap(0x4000, 524288)                  = 0
mmap(NULL, 2097152, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0) = 0x200000
madvise(0x200000, 2097152, MADV_HUGEPAGE) = 0
madvise(0x200000, 2097152, MADV_DONTNEED) = 0
munmap(0x200000, 2097152)               = 0
+++ exited with 0 +++
"""
        trace(example, None)
        trace(example.replace("0x3000", "0x1000"), None)
        failure = "-1 ENOMEM (Cannot allocate memory) (INJECTED)"
        denied = example.replace(" = 0x3000", " = " + failure).replace("munmap(0x3000, 8192)", "munmap(0x1000, 4096)")
        trace(denied, "mremap")
        for changed, fault in [
            (denied.replace("munmap(0x1000, 4096)", "munmap(0x3000, 8192)"), "mremap"),
            (denied.replace(" (INJECTED)", ""), "mremap"),
            (example.replace("munmap(0x3000", "munmap(0x1000"), None),
            (example.replace("0x1000", "0x1001"), None),
            (example.replace("MAP_PRIVATE", "MAP_SHARED"), None),
            (example.replace("MADV_HUGEPAGE", "MADV_NOHUGEPAGE"), None),
            (example + "munmap(0x1000, 4096) = 0\n", None),
            (example, "mmap"), (example, "mremap"), (example, "madvise"),
        ]:
            with self.subTest(fault=fault), self.assertRaises(ValueError):
                trace(changed, fault)
