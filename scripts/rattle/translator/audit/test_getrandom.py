import unittest

from getrandom_release import file_trace, trace


def sample():
    rows = ["183 getrandom(0x1,0,0) = 0"]
    for n in [1, 2, 3, 4, 7, 8, 15, 16, 31, 32, 255, 256, 257, 4095, 4096, 4097, 65537]:
        rows += [f"183 getrandom(0x1001,{n},0) = {n}", f"183 getrandom(0x2001,{n},0) = {n}"]
    return "\n".join([*rows, "183 getrandom(0x3000,4,0) = 4", "183 getrandom(0x3000,8,0) = 8"])


class TestRequests(unittest.TestCase):
    def test_file_fallback(self):
        operations = [
            "getrandom(0x44,8,1) = 8",
            'openat(-100,"/proc/self/maps",O_RDONLY|O_CLOEXEC) = 3',
            "close(3) = 0",
            "getrandom(0x1,0,0) = 0",
            'openat(AT_FDCWD,"/dev/random",O_RDONLY|O_CLOEXEC) = 3',
            "poll(0xabc,1,-1) = 1",
            "close(3) = 0",
            'openat(AT_FDCWD,"/dev/urandom",O_RDONLY|O_CLOEXEC) = 5',
            "futex(0x10,FUTEX_PRIVATE_FLAG|FUTEX_WAKE,2147483647,NULL,0x120,0) = 0",
        ]
        for n in [1, 2, 3, 4, 7, 8, 15, 16, 31, 32, 255, 256, 257, 4095, 4096, 4097, 65537]:
            operations += [f"read(5,0x1001,{n}) = {n}", f"read(5,0x2001,{n}) = {n}"]
        operations.extend(["read(5,0x44,4) = 4", "read(5,0x44,8) = 8"])
        log = "\n".join("192 " + x for x in operations)
        file_trace(log)
        file_trace(log.replace("AT_FDCWD", "-100"))
        for old, new in [
            ("random\"", "random2\""), ("O_CLOEXEC", "O_RDONLY"), ("getrandom(0x1", "getrandom(0x0"),
            ("poll(0xabc,1,-1)", "poll(0xabc,0,-1)"), ("close(3)", "close(4)"),
            ("FUTEX_WAKE", "FUTEX_WAIT"), ("2147483647", "0"), ("read(5", "read(3"),
            ("0x1001", "0x0"), ("65537) = 65537", "65537) = 9"), (" = 4097", " = -1 errno=4"),
            ("read(5,0x44,8)", "read(5,0x44,4)"),
        ]:
            with self.subTest(change=(old, new)), self.assertRaises(ValueError):
                file_trace(log.replace(old, new))
        for bad in [log + "\n192 close(5) = 0", log + "\n192 getrandom(0x234,8,0) = 8",
                    "192 " + operations[4] + "\n" + log, log.rsplit("\n", 1)[0], sample()]:
            with self.assertRaises(ValueError):
                file_trace(bad)

    def test_runtime_and_client(self):
        trace(sample())
        trace("183 getrandom(0x4000,8,1) = 8\n" + sample())

    def test_changed_request_or_return(self):
        log = sample()
        for other in [log.split("\n", 1)[1], log + "\n" + log, log.replace("0x1001", "0x0"),
                      log.replace("65537,0", "65536,0"), log.replace(" = 4097", " = 4096"),
                      log.replace("4,0)", "4,1)"), log.replace(" = 256", " = -1 errno=5"),
                      log.replace("0x1,0,0", "0x1,1,0"), log.removesuffix(" = 8")]:
            with self.assertRaises(ValueError):
                trace(other)
