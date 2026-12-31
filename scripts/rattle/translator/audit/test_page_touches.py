"""Negative controls for the page population clients and native boundary."""
from copy import deepcopy
import unittest

import page_touches as audit
from page_touch_calls import BLOCK, CHUNK, FRESH, PAGE, calls


def mapping(length):
    return f"mmap(NULL, {length}, PROT_READ|PROT_WRITE, MAP_SHARED, 7, 0) = 0x100000"


class PageTouches(unittest.TestCase):
    def test_reuse_requires_exact_ranges(self):
        length = 4 * CHUNK + 17
        log = [mapping(length), "madvise(0x200000, 17, MADV_POPULATE_WRITE) = 0",
               f"madvise(0x140000, {CHUNK}, MADV_POPULATE_WRITE) = 0", f"munmap(0x100000, {length}) = 0"]
        self.assertEqual(calls(log, "reused", length, 0x100000), [(CHUNK, CHUNK), (4 * CHUNK, 17)])
        for i, old, new in [(0, "MAP_SHARED", "MAP_PRIVATE"), (1, "17,", "18,"),
                            (2, "0x140000", "0x180000"), (2, "= 0", "= -1 EINVAL"), (3, "= 0", "= -1")]:
            changed = log.copy()
            changed[i] = changed[i].replace(old, new)
            with self.subTest(i=i, new=new), self.assertRaises(ValueError):
                calls(changed, "reused", length, 0x100000)
        for changed in (log[1:], log[:-1], log + [log[1]], [log[0], log[2], log[3]]):
            with self.assertRaises(ValueError):
                calls(changed, "reused", length, 0x100000)

    def test_shrink_in_place(self):
        length = FRESH + 1337
        span = length + 16 * PAGE
        shrink = f"mremap(0x100000, {span}, {length}, 0) = 0x100000"
        trace = [mapping(span), f"munmap(0x100000, {length}) = 0"]
        self.assertEqual(calls(trace + [shrink], "grow", length, 0x100000), [])
        for extra in [[], [shrink, shrink], [shrink.replace("0)", "MREMAP_MAYMOVE)")],
                      [shrink.replace("= 0x100000", "= 0x200000")]]:
            with self.assertRaises(ValueError):
                calls(trace + extra, "grow", length, 0x100000)

    def test_arena_uses_page_touches(self):
        trace = [f"mmap(NULL, {BLOCK + FRESH}, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0) = 0x200000"]
        self.assertEqual(calls(trace, "arena", 1, 0), [])
        with self.assertRaises(ValueError):
            calls(trace, "arena", 2, 0)
        with self.assertRaises(ValueError):
            calls(trace + ["madvise(0x200000, 33554432, MADV_POPULATE_WRITE) = 0"], "arena", 1, 0)

    def test_page_touch_is_the_only_local_change(self):
        for key, operation, before, after in [
                (audit.ARENA, "function", b"std::ptr::write_volatile", b"::rt_byte_store::write_volatile"),
                (audit.OUTPUT, "method", b"((address + page) as *mut u8).write_volatile(",
                 b"::rt_byte_store::via_ptr::write_volatile(((address + page) as *mut u8), ")]:
            tail = b"(addr.add(offset), 0);" if key == audit.ARENA else b"0);"
            original = b"    " + before + tail
            result = b"    " + after + tail + audit.EXPORTS
            site = dict(file="lib.rs", byte=4, operation=operation, before=before.decode(), after=after.decode())
            edit = dict(classification="foreign", support="store", sites=[site], removed_imports=[],
                        rust_mir_sha256=["a" * 64, "b" * 64])
            audit.check_edit(key, edit, "store", original, result)
            for field, change in [("support", "other"), ("classification", "compatibility"), ("sites", []),
                                  ("removed_imports", ["item"]), ("rust_mir_sha256", ["a" * 64])]:
                changed = deepcopy(edit)
                changed[field] = change
                with self.subTest(key=key, field=field), self.assertRaises(ValueError):
                    audit.check_edit(key, changed, "store", original, result)
            for changed in [result.replace(b"0);", b"1);"), result.replace(after, before), result + b"extra"]:
                with self.assertRaises(ValueError):
                    audit.check_edit(key, edit, "store", original, changed)


if __name__ == "__main__":
    unittest.main()
