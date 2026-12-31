import unittest

import linux_fd as audit

TRACE = """fstat(5, {st_mode=S_IFREG|0755, st_size=12345, ...}) = 0
fcntl(0, F_GETFL) = 0x801 (flags O_WRONLY|O_NONBLOCK)
fstat(0, {st_mode=S_IFIFO|0600, st_size=0, ...}) = 0
fcntl(2147483647, F_GETFL) = -1 EBADF (Bad file descriptor)
fstat(2147483647, 0x1000) = -1 EBADF (Bad file descriptor)
"""


class LinuxFd(unittest.TestCase):
    def test_only_the_expected_proof_goal_can_fail(self):
        goal = "fcntl_getfl-flags-requires-clause-may_pass"
        witness = "number_1 = 0, number_2 = 1"
        error = "error: `main` has goals that its tactic doesn't prove\n"
        line = f"    goal {goal}, line 8 : ... where {witness}\n"
        valid = f"{error}{line}found 1 error\n"
        audit.check_failure(valid, goal, witness)
        for bad in [valid.replace(goal, "other"), valid.replace(witness, "number_2 = 3"),
                    valid + line, valid.replace("1 error", "2 errors"), "error: invalid syntax\n" + valid]:
            with self.assertRaises(ValueError):
                audit.check_failure(bad, goal, witness)

    def test_only_the_expected_calls(self):
        audit.check_trace(TRACE, "S_IFIFO", 0x801)
        audit.check_trace(TRACE.replace("0x801 (flags O_WRONLY|O_NONBLOCK)", "0 (flags O_RDONLY)"), "S_IFIFO", 0)
        for before, after in [("0x801", "0x1"), ("F_GETFL", "F_GETFD"), ("S_IFIFO", "S_IFREG"),
                              ("2147483647", "0"), ("EBADF", "EFAULT"), ("fstat(0", "fstat(7")]:
            with self.assertRaises(ValueError):
                audit.check_trace(TRACE.replace(before, after), "S_IFIFO", 0x801)
        with self.assertRaises(ValueError):
            audit.check_trace(TRACE + TRACE, "S_IFIFO", 0x801)
