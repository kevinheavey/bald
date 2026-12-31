"""Check the host-dependent getrandom path without matching any returned bytes."""
import unittest

from linux_random import trace

OK = "getrandom(0x8123, 0x11, 0) = 0x11\n"
BAD = "getrandom(0x8123, 0x11, 0x80000000) = -1 EINVAL (Invalid argument)\n"
FILL = "getrandom(0x8123, 0x20, 0) = 0x20\n"


class RandomCalls(unittest.TestCase):
    def test_syscall_and_vdso_paths(self):
        direct = trace(OK * 4 + BAD, True)
        self.assertEqual(direct["successful_17_byte_syscalls"], 4)
        self.assertEqual(trace(OK * 4 + BAD, False), direct)
        host = trace(FILL + BAD.replace("0x80000000", "0x80000001"), False)
        self.assertEqual(host["successful_17_byte_syscalls"], 0)
        self.assertEqual(host["other_lengths_and_flags"], [[32, 0]])
        self.assertEqual(host["invalid_flags"], [0x80000001])

    def test_changed_length_flags_or_error(self):
        text = OK * 4 + BAD
        for bad in (OK * 3 + BAD, OK * 5 + BAD, text + BAD, BAD + OK * 4,
                    text.replace("0x80000000", "0x80000001"), text.replace("EINVAL", "EIO"),
                    text.replace("= 0x11", "= 0x10"), text.replace("0x8123", '"data"')):
            with self.assertRaises(ValueError):
                trace(bad, True)


if __name__ == "__main__":
    unittest.main()
