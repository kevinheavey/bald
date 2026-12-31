import unittest

import linux_signals as audit


SUBSCRIPTION = """signalfd4(-1, [USR1], 8, SFD_CLOEXEC)   = 4
rt_sigprocmask(SIG_BLOCK, [USR1], NULL, 8) = 0
close(4)                                = 0
clone(child_stack=0x1000, flags=CLONE_VM|CLONE_SIGHAND|CLONE_THREAD|CLONE_SYSVSEM) = 9
"""


class LinuxSignals(unittest.TestCase):
    def test_signal_numbers(self):
        for n, byte, value in [(7, 0, 64), (10, 1, 2), (29, 3, 16), (40, 4, 128)]:
            expected = [0] * 8
            expected[byte] = value
            self.assertEqual(audit.mask(n), expected)

    def test_one_subscription(self):
        output = "".join(f"signal {n}\n" for n in (1, 2, 3, 10, 12, 15, 28)) + "subscription checked\n"
        audit.check_subscription(output, SUBSCRIPTION)
        for before, after in [("SFD_CLOEXEC", "0"), ("[USR1]", "[USR2]"), ("close(4)", "close(3)"),
                              ("SIG_BLOCK", "SIG_SETMASK"), ("CLONE_THREAD", "CLONE_FILES"),
                              ("NULL, 8) = 0", "NULL, 8) = -1 EIO (Input/output error)")]:
            with self.subTest(before=before), self.assertRaises(ValueError):
                audit.check_subscription(output, SUBSCRIPTION.replace(before, after))
        with self.assertRaises(ValueError):
            audit.check_subscription(output.replace("signal 15", "signal 7"), SUBSCRIPTION)
        with self.assertRaises(ValueError):
            audit.check_subscription(output, SUBSCRIPTION + "rt_sigprocmask(SIG_UNBLOCK, [USR1], NULL, 8) = 0\n")

    def test_descriptor_mask(self):
        call = "signalfd4(-1, [USR1], 8, SFD_CLOEXEC)   = 4\n"
        audit.check_descriptor("open\n", call, "USR1")
        for text in [call.replace("USR1", "INT"), call.replace("8", "7"), call * 2,
                     call.replace("CLOEXEC", "NONBLOCK"), call.replace("4\n", "-1 EINVAL\n")]:
            with self.assertRaises(ValueError):
                audit.check_descriptor("open\n", text, "USR1")
