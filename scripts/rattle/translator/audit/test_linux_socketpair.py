import unittest

import linux_socketpair as audit
from linux_fd import check_failure


class LinuxSocketPair(unittest.TestCase):
    def test_control_is_the_original_handoff(self):
        source = audit.SOURCE.read_text()
        original = audit.ORIGINAL.read_text()
        audit.control(source, original)
        for changed in (original.replace("from(worker)", "from(parent)"), original + original):
            with self.assertRaises(ValueError):
                audit.control(source, changed)

    def test_proof_failure_names_the_function(self):
        error = ("error: `main` has goals that its tactic doesn't prove\n"
                 "    goal socketpair-status-requires-clause-buffer_4, old = replicate 7 0\nfound 1 error\n")
        goal = ("socketpair-status-requires-clause-buffer_4", "replicate 7 0", "channel")
        check_failure(error.replace("`main`", "`channel`"), *goal)
        with self.assertRaises(ValueError):
            check_failure(error, *goal)

    def test_two_way_transfer_and_close(self):
        log = "\n".join(audit.TRANSFER)
        audit.check_trace("close(3) = 0\n" + log, None)
        for before, after in [("|SOCK_CLOEXEC", ""), ("[3, 4]", "[3, 3]"), ("\\xff", "\\x00"),
                              ("close(3) = 0", ""), ('read(4, "", 3) = 0', 'read(4, "", 3) = -1'),
                              ("EBADF", "EINVAL")]:
            with self.subTest(before=before), self.assertRaises(ValueError):
                audit.check_trace(log.replace(before, after), None)
        with self.assertRaises(ValueError):
            audit.check_trace(log + "\n" + log, None)

    def test_failures_must_match_and_leave_no_traffic(self):
        error = audit.CALL + "0x7fd8) = -1 EMFILE (Too many open files)"
        audit.check_trace(error, "EMFILE")
        for wrong in (error + "\nclose(3) = 0", error + " (INJECTED)", error.replace("EMFILE", "ENFILE")):
            with self.assertRaises(ValueError):
                audit.check_trace(wrong, "EMFILE")
        injected = audit.CALL + "0x7fd8) = -1 EINVAL (Invalid argument)"
        audit.check_trace(injected + " (INJECTED)", "EINVAL")
        with self.assertRaises(ValueError):
            audit.check_trace(injected, "EINVAL")
