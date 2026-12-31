"""Check that missing events and incompatible GNU calls cannot pass the lease audit."""
import unittest

from lease_trace import check_trace
import native_release
import output_lease as audit


def worker(tid, outcome):
    prefix = (f"rt_sigprocmask(SIG_BLOCK, [IO], NULL, 8) = 0\n"
              f"signalfd4(-1, [IO], 8, SFD_CLOEXEC) = 7\n"
              f"fcntl(4, F_SETOWN_EX, {{type=F_OWNER_TID, pid={tid}}}) = 0\n"
              f"fcntl(4, F_SETLEASE, F_RDLCK) = ")
    if outcome == "busy":
        return prefix + "-1 EAGAIN (Resource temporarily unavailable)\n"
    poll = prefix + "0\npoll([{fd=6, events=POLLIN}, {fd=7, events=POLLIN}], 2, -1) = "
    if outcome == "writer":
        return poll + "1 ([{fd=7, revents=POLLIN}])\n"
    if outcome == "race":
        return poll + "2 ([{fd=6, revents=POLLIN|POLLHUP}, {fd=7, revents=POLLIN}])\n"
    return poll + "1 ([{fd=6, revents=POLLIN|POLLHUP}])\nfcntl(4, F_GETLEASE) = 0 (F_RDLCK)\n"


class Traces(unittest.TestCase):
    def setUp(self):
        outcomes = ("ok", "writer", "ok", "busy", "busy", "ok", "ok")
        self.logs = {str(i): worker(i, value) for i, value in enumerate(outcomes, start=10)}

    def test_dropping_the_watcher_can_race_with_the_last_writer(self):
        self.assertEqual(check_trace(self.logs), dict(granted=5, busy=2, confirmed=4, interrupted=1))
        for event in ("writer", "race"):
            self.logs["16"] = worker(16, event)
            self.assertEqual(check_trace(self.logs), dict(granted=5, busy=2, confirmed=3, interrupted=2))

    def test_wrong_thread_or_descriptor_and_missing_notifications(self):
        for original, new in [
            ("pid=10", "pid=11"), ("F_OWNER_TID", "F_OWNER_PID"), ("SIG_BLOCK", "SIG_UNBLOCK"),
            ("SFD_CLOEXEC", "0"), ("4, F_SETLEASE", "5, F_SETLEASE"), ("4, F_GETLEASE", "5, F_GETLEASE"),
            ("fd=7, events", "fd=8, events"), ("F_RDLCK", "F_WRLCK"),
            ("1 ([{fd=6", "2 ([{fd=6"), ("fd=6, revents", "fd=12, revents"),
            ("F_GETLEASE", "F_GETFD"),
        ]:
            with self.subTest(original=original), self.assertRaises(ValueError):
                check_trace({**self.logs, "10": self.logs["10"].replace(original, new)})
        for bad in [
            {"11": worker(11, "ok")}, {"13": ""}, {"13": self.logs["13"].replace("EAGAIN", "EINVAL")},
            {"16": worker(16, "race").replace("fd=6, revents=POLLIN|POLLHUP", "fd=7, revents=POLLIN")},
            {"11": self.logs["11"] + "fcntl(4, F_GETLEASE) = 0 (F_RDLCK)\n"},
        ]:
            with self.assertRaises(ValueError):
                check_trace({**self.logs, **bad})


class Declarations(unittest.TestCase):
    def test_disallow_invented_dependency_name_or_version(self):
        package = "registry+https://github.com/rust-lang/crates.io-index#test-helper@1.2.3"
        dep = dict(package_id=package, features=["std"])
        line = native_release._requirement("test_helper", dep)
        self.assertIn('version = "=1.2.3"', line)
        self.assertIn("default-features = false", line)
        self.assertIn('features = ["std"]', line)
        for key, change in [
            ("renamed", dep), ("test_helper", dict(dep, package_id="1.2.3")),
            ("test_helper", dict(dep, package_id=package.replace("@1", "@^1"))),
            ("test_helper", dict(dep, package_id=package.replace("github.com", "example.org"))),
        ]:
            with self.assertRaises(ValueError):
                native_release._requirement(key, change)

    def test_declared_path_target_can_differ_from_the_cargo_package(self):
        root = native_release.ROOT.parents[2] / "third-party/rayon-core"
        unit = dict(package_id="path+" + root.as_uri() + "#bald-rayon-core@1.16.0",
                    source=str(root / "src/lib.rs"), features=[])
        self.assertTrue(native_release._requirement("rayon_core", unit).startswith("bald-rayon-core = "))
        with self.assertRaises(ValueError):
            native_release._requirement("bald_rayon_core", unit)

    def test_no_weaker_record_pointer(self):
        path = "linux_raw_sys::general::f_owner_ex"
        statement = b"call(&owner)"
        assertions = [
            f"size_of::<::{path}>() == 8", f"align_of::<::{path}>() == 4",
            f"offset_of!(::{path}, type_) == 0", f"offset_of!(::{path}, pid) == 4",
        ]
        checks = " ".join("const _: () = ::core::assert!(::core::mem::" + s + ");" for s in assertions)
        after = "{" + checks + "  (&owner) as *const ::" + path + " as *const ::core::ffi::c_void}"
        layout = dict(path=path, mutable=False, size=8, align=4,
                      fields=[dict(name="type_", ty="i32", offset=0), dict(name="pid", ty="i32", offset=4)])
        conversion = dict(operation="record address", file="lib.rs", before="&owner", byte=5, after=after,
                          abi_type="*const ::core::ffi::c_void", original_type=path, layout=layout)
        self.assertEqual(audit.owner_conversion(statement, conversion), f"call({after})".encode())
        for change in [
            dict(operation="pointer"), dict(layout=dict(layout, size=4)), dict(layout=dict(layout, mutable=True)),
            dict(layout=dict(layout, fields=layout["fields"][::-1])), dict(abi_type="*mut ::core::ffi::c_void"),
            dict(before="&other"), dict(after=after.replace("&owner", "&other")), dict(byte=0),
        ]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                audit.owner_conversion(statement, dict(conversion, **change))


if __name__ == "__main__":
    unittest.main()
