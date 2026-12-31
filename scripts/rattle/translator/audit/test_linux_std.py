"""Regression tests for counting Linux functions and checking descriptor behavior."""
import unittest

from linux_std import direct_edges, imports, overlap, public_functions, trace


SOURCE = """
pub fn read(fd: u32, buf: &mut [u8]) -> isize
pub unsafe fn close(fd: u32) -> isize
pub(crate) fn private(fd: u32) -> isize
mod raw {
    pub unsafe fn read(fd: u32, p: *mut u8, n: usize) -> isize;
    pub unsafe fn hidden(fd: u32) -> isize;
}
"""

CALLS = """fcntl(1, F_GETFD) = 0
fcntl(2147483647, F_GETFD) = -1 EBADF (Bad file descriptor)
read(2147483647, 0x77abc, 1) = -1 EBADF (Bad file descriptor)
"""


class LinuxStd(unittest.TestCase):
    def test_private_module(self):
        self.assertEqual(public_functions(SOURCE), {"read", "close"})
        for wrong in [SOURCE.replace("mod raw {", "pub mod raw {"), SOURCE.replace("close", "read"),
                      SOURCE.replace("pub fn read", "pub const fn read")]:
            with self.assertRaises(ValueError):
                public_functions(wrong)

    def test_aliases_and_consumers(self):
        declared = {
            "read": {"item": 'unsafe extern "C" { pub fn read() -> isize; }', "symbol": {}},
            "renamed": {"item": 'unsafe extern "C" { #[link_name = "read"] pub fn renamed() -> isize; }',
                        "symbol": {}},
            "other": {"item": 'unsafe extern "C" { pub fn other() -> i32; }', "symbol": {}},
            "close": {"item": "pub const close: u8 = 3;", "symbol": None},
        }
        surface = {
            "declarations": declared,
            "consumers": {"provider": {"uses": ["other"]}, "app": {"uses": ["close", "read", "renamed"]}},
            "forwarded_consumers": {"client": {"uses": ["other"]}},
        }
        packages = {"app": {"external": False}, "provider": {"external": True}, "client": {"external": False}}
        hits = overlap(surface, packages, {"client": {"stage": "passed MIR"}}, public_functions(SOURCE))
        self.assertEqual(hits["foreign_declarations"], 3)
        self.assertEqual(hits["distinct_symbols"], 2)
        self.assertEqual(hits["exact_names"], ["read"])
        self.assertEqual(hits["direct"]["workspace_consumers"], {"app": ["read"]})
        self.assertEqual(hits["direct"]["workspace_consumers_passing_mir"], [])
        self.assertEqual(hits["forwarded"]["workspace_consumers_passing_mir"], ["client"])
        self.assertEqual(hits["forwarded"]["exact_names"], [])
        surface["consumers"]["app"]["uses"].append("missing")
        with self.assertRaises(ValueError):
            overlap(surface, packages, {}, set())
        for item in ['unsafe extern "C" { pub fn different() -> i32; }', declared["read"]["item"] + "\nmore"]:
            with self.assertRaises(ValueError):
                imports({"read": {"item": item, "symbol": {}}})

    def test_separate_data_users_from_inline_code_and_record_users(self):
        def entry(item):
            return {"item": item, "symbol": None}
        declared = {
            "A": entry("pub const A: i32 = -1;"),
            "B": entry("pub type B = u64;"),
            "c_int": entry("pub use ::core::ffi::c_int;"),
            "wrapper": entry('#[inline]\npub const extern "C" fn wrapper() -> i32 { 1 }'),
            "masked": entry("pub const masked: i32 = 0;\npub fn f() {}"),
            "record": entry("pub type record = crate::opaque;"),
            "c_void": entry("pub use ::core::ffi::c_void;"),
            "call": {"item": 'unsafe extern "C" { pub fn call() -> i32; }', "symbol": {}},
        }
        uses = {"simple": ["A", "B", "c_int"], "mixed": ["A", "call"], "only": ["call"],
                "inline": ["wrapper"], "suffix": ["masked"], "opaque": ["record"], "void": ["c_void"]}
        users = {key: {"uses": value} for key, value in uses.items()}
        surface = dict(declarations=declared, consumers=users, forwarded_consumers={"proxy": users["simple"]})
        packages = {key: {"external": False} for key in [*uses, "proxy"]}
        hits = overlap(surface, packages, {}, {"call"})
        self.assertEqual(hits["direct"]["workspace_by_symbol"], {"call": ["mixed", "only"]})
        self.assertEqual(hits["direct"]["workspace_scalar_only"], {"simple": ["A", "B", "c_int"]})
        self.assertEqual(hits["forwarded"]["workspace_scalar_only"], {"proxy": ["A", "B", "c_int"]})
        self.assertEqual(hits["direct"]["workspace_other_without_symbols"], ["inline", "opaque", "suffix", "void"])
        self.assertEqual(hits["forwarded"]["workspace_other_without_symbols"], [])

    def test_unloaded_edges_and_test_only_calls_are_separate(self):
        inactive = dict(uses=[], unloaded_with_metadata_withheld=["library", "test"])
        split = dict(uses=["FLAG", "read"], library_scalar_uses=["FLAG"], additional_test_uses=["read"])
        packages = {"empty": {"external": False}, "test": {"external": False}}
        surface = dict(declarations={
            "FLAG": {"item": "pub const FLAG: i32 = 5;", "symbol": None},
            "read": {"item": 'unsafe extern "C" { pub fn read() -> i32; }', "symbol": {}},
        }, consumers={"empty": inactive, "test": split}, forwarded_consumers={})
        report = overlap(surface, packages, {}, {"read"})["direct"]
        self.assertEqual(report["workspace_consumers"], {"test": ["read"]})
        self.assertEqual(report["workspace_inactive_dependencies"], ["empty"])
        self.assertEqual(report["workspace_scalar_libraries_with_test_symbols"], {"test": ["read"]})
        for entry, key, bad in [
            (inactive, "uses", ["FLAG"]), (inactive, "unloaded_with_metadata_withheld", ["library"]),
            (split, "additional_test_uses", []), (split, "library_scalar_uses", ["read"]),
            (split, "uses", ["read"]), (split, "additional_test_uses", ["FLAG", "read"]),
        ]:
            saved = entry[key]
            entry[key] = bad
            with self.subTest(key=key), self.assertRaises(ValueError):
                overlap(surface, packages, {}, {"read"})
            entry[key] = saved

    def test_declared_edges_include_blocked_and_inactive_packages(self):
        provider = dict(pkg_id="libc#1", dependencies=[])
        host = dict(pkg_id="libc#1", dependencies=[])
        units = [provider, host]
        captured = {"libc": provider}
        packages = {"libc": dict(package_id="libc#1", external=True, dependencies=[])}
        for key, index in [("active", 0), ("blocked-crate", 0), ("inactive", 0),
                           ("external", 0), ("host-only", 1)]:
            captured[key.replace("-", "_")] = dict(pkg_id=key, dependencies=[dict(index=index, extern_crate_name="c")])
            packages[key] = dict(package_id=key, external=key == "external", dependencies=[] if index else ["libc"])
        direct = dict(workspace_consumers={"active": []}, workspace_inactive_dependencies=["inactive"])
        self.assertEqual(direct_edges(packages, direct, units, captured), dict(
            workspace_dependencies=["active", "blocked-crate", "inactive"],
            workspace_dependencies_without_record=["blocked-crate"]))
        for name in ("inactive", "host-only", "external", "unknown"):
            direct["workspace_consumers"][name] = []
            with self.subTest(name=name), self.assertRaises(ValueError):
                direct_edges(packages, direct, units, captured)
            del direct["workspace_consumers"][name]
        for name, key, value in [("blocked-crate", "dependencies", []), ("active", "package_id", "different"),
                                 ("host-only", "dependencies", ["libc"]), ("active", "external", None)]:
            original, packages[name][key] = packages[name][key], value
            with self.subTest(name=name, key=key), self.assertRaises(ValueError):
                direct_edges(packages, direct, units, captured)
            packages[name][key] = original
        del captured["blocked_crate"]
        with self.assertRaises(ValueError):
            direct_edges(packages, direct, units, captured)

    def test_descriptor_results(self):
        trace(CALLS)
        trace(CALLS.replace("0x77abc", "0x1"))
        for before, after in [("F_GETFD", "F_GETFL"), ("EBADF", "EFAULT"), (" = 0", " = 1"),
                              (", 1)", ", 2)"), ("2147483647", "1")]:
            with self.assertRaises(ValueError):
                trace(CALLS.replace(before, after))
        with self.assertRaises(ValueError):
            trace(CALLS + CALLS)


if __name__ == "__main__":
    unittest.main()
