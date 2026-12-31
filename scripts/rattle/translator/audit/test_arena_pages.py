"""Reject a changed offset, protection, hint, or ownership transfer."""
import unittest

from arena_pages import A, INVALID, PAGE, driver, hint_trace


def transcript(base, fault=None):
    guard = 0x12000000
    aligned = (base + A - 1) // A * A
    options = "MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE"
    start = INVALID + " = -1 EINVAL (Invalid argument)"
    rows = ["madvise(0x91000, 4096, MADV_DONTNEED) = 0", start,
            f"mmap(NULL, {4 * A}, PROT_READ|PROT_WRITE, {options}, -1, 0) = {base:#x}"]
    if aligned != base:
        rows.append(f"munmap({base:#x}, {aligned - base}) = 0")
    rows.append(f"munmap({aligned + 3 * A:#x}, {base + A - aligned}) = 0")
    for index in range(3):
        hint = "NOHUGEPAGE" if index == 1 else "HUGEPAGE"
        rows.append(f"madvise({aligned + index * A:#x}, {(3 - index) * A}, MADV_{hint}) = 0")
    rows.extend([f"munmap({aligned:#x}, {3 * A}) = 0",
                 f"mmap(NULL, {5 * PAGE}, PROT_NONE, {options}, -1, 0) = {guard:#x}",
                 f"madvise({guard:#x}, {5 * PAGE}, MADV_NOHUGEPAGE) = 0",
                 f"munmap({guard:#x}, {5 * PAGE}) = 0", start])
    if fault is not None:
        at = [i for i, line in enumerate(rows) if line.startswith("madvise(")][fault]
        rows[at] = rows[at].replace(" = 0", " = -1 EAGAIN (Resource temporarily unavailable) (INJECTED)")
    return "\n".join(rows)


class Mappings(unittest.TestCase):
    def test_full_library_driver(self):
        source = driver()
        self.assertNotIn(b"use mem_owner::", source)
        self.assertIn(b"use bald_memory_advice::reservation::", source)
        self.assertEqual(source.count(b"fn main()"), 1)
        self.assertEqual(source.count(b"fn ownership()"), 1)

    def test_hint_ranges(self):
        for start in [A, A + PAGE, 2 * A - PAGE]:
            self.assertEqual(hint_trace(transcript(start)), (1, ["ok"] * 4))
            for pos in range(1, 5):
                events = ["ok"] * 4
                events[pos - 1] = "EAGAIN"
                self.assertEqual(hint_trace(transcript(start, pos), pos), (1, events))
                with self.assertRaises(ValueError):
                    hint_trace(transcript(start, pos))
                with self.assertRaises(ValueError):
                    hint_trace(transcript(start), pos)

    def test_missing_unmap_wrong_width_and_changed_advice(self):
        text = transcript(A)
        for old, replacement in [
            (f"madvise({2 * A:#x},", f"madvise({A:#x},"),
            (f", {2 * A}, MADV", f", {A}, MADV"),
            ("PROT_NONE", "PROT_READ"), ("|MAP_NORESERVE", ""),
            ("MADV_NOHUGEPAGE", "MADV_HUGEPAGE"),
            (f"munmap({4 * A:#x}, {A}) = 0\n", ""),
            (f"munmap({A:#x}, {3 * A}) = 0", f"munmap({A:#x}, {3 * A}) = -1 EINVAL"),
        ]:
            self.assertIn(old, text)
            with self.subTest(old=old), self.assertRaises(ValueError):
                hint_trace(text.replace(old, replacement, 1))
