"""Check that comparing system calls only ignores process and address choices."""
import unittest

from linux_calls import validate


TRACE = "getpid()   = 999\n" * 8 + r'''close(-1) = -1 EBADF (Bad file descriptor)
read(0, "\21\21\21\21", 4) = 4
pread64(0, "\21###", 4, 4095) = 4
mmap(NULL, 4096, PROT_READ|PROT_WRITE, MAP_PRIVATE, 0, 0x1000) = 0xabc000
munmap(0xabc000, 4096) = 0
write(1, "raw linux calls matched\n", 24) = 24
exit_group(73) = ?
'''


class CallTraceTests(unittest.TestCase):
    def test_accept_relocation_and_process_startup(self):
        validate(TRACE)
        validate("close(5) = 0\n" + TRACE.replace("999", "10").replace("0xabc000", "0x12000"))

    def test_reject_changed_call_or_result(self):
        for before, after in [
            ("getpid()   = 999\n", ""), ("999", "112"), ("EBADF", "EINVAL"),
            ("read(0", "read(1"), ("= 4", "= 3"), ("###", "##!"), ("4095", "4094"),
            ("MAP_PRIVATE", "MAP_SHARED"), ("0x1000", "0x2000"), ("0xabc000", "0x1"),
            ("munmap(0xabc000", "munmap(0xabd000"), ("24) = 24", "24) = 0"), ("73", "0"),
        ]:
            with self.subTest(before=before), self.assertRaises(ValueError):
                validate(TRACE.replace(before, after, 1))


if __name__ == "__main__":
    unittest.main()
