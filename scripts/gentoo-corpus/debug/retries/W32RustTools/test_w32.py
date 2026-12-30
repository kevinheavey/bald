import json
from pathlib import Path
import subprocess
import tempfile
import unittest

import retry


class RustTools(unittest.TestCase):
    def setUp(self):
        self.target = dict(origin="full-build", flavor="lld", machine="x86-64", argv0="ld",
                           exit=0, role="shipped", ebuild_phase="compile", output_kind="dyn",
                           cpv="cat/p-1", cwd="/work", output="deps/foo-1234567890abcdef")
        self.record = dict(flavor="bfd", depfile=True, output_kind="dyn", exit=0, output_sha256="a" * 64, cwd="/work",
                           output="deps/foo-abcdef0123456789",
                           env=dict(CATEGORY="cat", PF="p-1", EBUILD_PHASE="compile"))

    def test_release(self):
        self.assertTrue(retry.eligible(self.target))
        for field, value in [("exit", 1), ("machine", "wasm"), ("role", "build-internal"),
                             ("ebuild_phase", "install"), ("argv0", "ld.lld")]:
            self.assertFalse(retry.eligible({**self.target, field: value}))

    def test_match(self):
        self.assertTrue(retry.match(self.target, self.record))
        for changes in [dict(flavor="lld"), dict(mode="lld"), dict(exit=1), dict(env={}),
                        dict(output="deps/foo-123"), dict(cwd="/elsewhere")]:
            self.assertFalse(retry.match(self.target, {**self.record, **changes}))
        self.target["output"] = self.record["output"] = "deps/libgraph_py.so"
        self.assertTrue(retry.match(self.target, self.record))

    def test_effective(self):
        plan = dict(archives=["a", "b"], row=dict(use="one two", ldflags="-Wl,-O1"))
        env = dict(A="b a", USE="two one", CFLAGS="-O0 -g -pipe", CXXFLAGS="-O0 -g -pipe",
                   LDFLAGS="-Wl,-O1")
        retry.verify_flags(plan, env)
        for key, value in [("A", "a"), ("A", "b b a"), ("USE", "one"),
                           ("CFLAGS", "-O0 -g -O2"), ("CXXFLAGS", "-O0 -g -g0")]:
            with self.assertRaises(ValueError):
                retry.verify_flags(plan, {**env, key: value})

    def test_vdb(self):
        row = dict(cpv="cat/p-1", dependencies={"cat/p-1": {}, "rust": {}, "gcc": {"USE": "a"}})
        self.assertEqual(retry.compare_vdb(row, [dict(cpv="gcc", USE="a")]), ["rust"])
        with self.assertRaises(ValueError):
            retry.compare_vdb(row, [dict(cpv="gcc", USE="b")])

    def test_wrapper_and_report(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            script = (retry.HERE / "rustc-wrapper").read_text().replace("/corpus/", tmp + "/")
            subprocess.run(["bash", "-c", script, "wrapper", "/bin/true", "--crate-name", "foo",
                            "-Copt-level=3"], check=True)
            self.target["case_id"] = "release"
            row = dict(cpv="cat/p-1", use="", ldflags="", dependencies={}, targets=[self.target])
            (root / "plan.json").write_text(json.dumps(dict(row=row, archives=["a"])))
            (root / "status").write_text("0")
            env = dict(A="a", USE="", CFLAGS="-O0 -g -pipe", CXXFLAGS="-O0 -g -pipe", LDFLAGS="")
            (root / "effective.json").write_text(json.dumps(env))
            records = root / "records/links-bfd"
            records.mkdir(parents=True)
            (records.parent / "installed.json").write_text('{"packages": []}')
            (records / "case.json").write_text(json.dumps(self.record))
            retry.report(root)
            call, = root.glob("rustc.*")
            call.write_bytes(call.read_bytes() + b"-Copt-level=3\0")
            with self.assertRaises(ValueError):
                retry.report(root)
            with self.assertRaises(ValueError):
                retry.check(call, "0" * 64)


if __name__ == "__main__":
    unittest.main()
