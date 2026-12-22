"""Small deterministic tests for discarded ELF links and the capture shim's file ownership."""
import contextlib
import io
import json
import os
from pathlib import Path
import runpy
import struct
import subprocess
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch

capture = runpy.run_path(str(Path(__file__).with_name("ld-capture.py")))
driver = capture["main"]


def image(wide, order, table, kind=3, extended=False, broken_note=False):
    """ELF with a build ID behind an unrelated note and optional missing section headers."""
    ident = b"\x7fELF" + bytes([2 if wide else 1, 1 if order == "<" else 2, 1]) + bytes(9)
    hdr = struct.Struct(order + ("16sHHIQQQI6H" if wide else "16sHHIIIII6H"))
    phdr = struct.Struct(order + ("IIQQQQQQ" if wide else "8I"))
    shdr = struct.Struct(order + ("IIQQQQIIQQ" if wide else "10I"))
    note = struct.Struct(order + "III")
    payload = note.pack(3, 1, 1) + b"OS\0\0" + b"x\0\0\0"
    payload += note.pack(4, 1024 if broken_note else 5, 3) + b"GNU\0" + b"\x12\x34\x56\x78\x9a\0\0\0"
    p = int(table == "program")
    s = int(table == "section")
    record = hdr.pack(ident, kind, 62 if wide else 3, 1, 0, p * hdr.size, s * hdr.size, 0,
                      hdr.size, phdr.size, p, shdr.size, 0 if extended else 2*s, 0)
    offset = hdr.size + p * phdr.size + 2*s*shdr.size
    if p:
        record += (phdr.pack(4, 4, offset, 0, 0, len(payload), len(payload), 4) if wide
                   else phdr.pack(4, offset, 0, 0, len(payload), len(payload), 4, 4))
    if s:
        record += shdr.pack(0, 0, 0, 0, 0, 2 if extended else 0, 0, 0, 0, 0)
        record += shdr.pack(0, 7, 0, 0, offset, len(payload), 0, 0, 4, 0)
    return record + payload


class CaptureTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def info(self, raw):
        f = self.root / "obj"
        f.write_bytes(raw)
        return capture["elf_info"](f)

    def test_section_notes(self):
        for wide in (False, True):
            for order in ("<", ">"):
                for extended in (False, True):
                    with self.subTest(wide=wide, order=order, extended=extended):
                        actual = self.info(image(wide, order, "section", kind=1, extended=extended))
                        self.assertEqual(actual, {"output_kind": "rel", "output_build_id": "123456789a"})

    def test_segment_without_section_table(self):
        for wide in (False, True):
            for order in ("<", ">"):
                for kind, label in ((2, "exec"), (3, "dyn")):
                    with self.subTest(wide=wide, order=order, kind=kind):
                        actual = self.info(image(wide, order, "program", kind))
                        self.assertEqual(actual, {"output_kind": label, "output_build_id": "123456789a"})

    def test_truncated_note(self):
        for wide in (False, True):
            for table in ("program", "section"):
                self.assertEqual(self.info(image(wide, "<", table)[:-1]), {"output_kind": "dyn"})
                self.assertEqual(self.info(image(wide, ">", table, broken_note=True)), {"output_kind": "dyn"})

    def test_non_elf_and_missing(self):
        self.assertEqual(self.info(b"!<arch>\n"), {"output_kind": "non-elf"})
        self.assertEqual(self.info(b"\x7fELF" + bytes(60)), {"output_kind": "elf-other-class"})
        self.assertEqual(capture["elf_info"](self.root / "missing"), {})

    def test_escaped_prerequisites(self):
        rule = "a.out: gpu\\:gfx90a.o bad\\ name.bc dollar$$.a \\\n other\\#file.o\ngpu\\:gfx90a.o:\n"
        self.assertEqual(capture["parse_depfile"](rule),
                         ["gpu:gfx90a.o", "bad name.bc", "dollar$.a", "other#file.o"])

    def test_split_and_last_request(self):
        request = capture["dependency_request"]
        for mode in ("bfd", "lld"):
            self.assertEqual(request(["--dependency-file=old", "--dependency-file", "new"], mode), "new")
            self.assertEqual(request(["--dependency-file", "a", "--dependency-file=b"], mode), "b")
            self.assertIsNone(request(["--", "--dependency-file=f"], mode))
            self.assertEqual(request(["--dependency-file"], mode), "")
            self.assertIsNone(request(["--dependency-file-suffix=a"], mode))
        self.assertEqual(request(["-dependency-file", "f"], "bfd"), "f")
        self.assertIsNone(request(["-dependency-file", "f"], "lld"))

    def test_stamp_does_not_consume_non_files(self):
        stamp = capture["dependency_stamp"]
        f = self.root / "input.d"
        self.assertIsNone(stamp(self.root))
        self.assertIsNone(stamp(f))
        f.write_text("one")
        original = stamp(f)
        self.assertIsNotNone(original)
        self.assertEqual(stamp(f), original)
        f.write_text("a longer value")
        self.assertNotEqual(stamp(f), original)

    def test_early_gnu_failure(self):
        for name in ("bad.map", "out.o", "in.o", "place.ld", "lib.a"):
            (self.root / name).touch()
        args = ["-o", "out.o", "--gc-sections", "in.o", "--version-script=bad.map",
                "-Tplace.ld", "-Ttext=0x10000", "-lfoo", "lib.a", "missing.o"]
        self.assertEqual(capture["failed_gnu_operands"](args, str(self.root)),
                         ["in.o", "bad.map", "place.ld", "lib.a"])

    def test_mingw_operands(self):
        (self.root / "lib").mkdir()
        for name in ("crt2.o", "libdemo.dll.a", "foo.lib", "out.o"):
            (self.root / "lib" / name).touch()
        args = ["-m", "i386pep", "-o", "out.o", "crt2.o", "-L", "lib", "-ldemo", "-l:foo.lib", "-lmissing"]
        self.assertTrue(capture["lld_mingw"](args))
        self.assertFalse(capture["lld_mingw"](["-m", "elf64_amdgpu"]))
        self.assertFalse(capture["lld_mingw"](["--"] + args))
        self.assertEqual(capture["mingw_operands"](args, str(self.root)),
                         ["lib/crt2.o", "lib/libdemo.dll.a", "lib/foo.lib"])

    def test_reproducer_respects_real_inputs(self):
        for version in (b"bald 1.0", b"LLD 23"):
            path = self.root / "test.tar"
            with tarfile.open(path, "w") as tar:
                for file, body in (("response.txt", b"args"), ("version.txt", version),
                                   ("replay.txt", b"replay"), ("dir/replay.txt", b"real")):
                    m = tarfile.TarInfo("test/" + file)
                    m.size = len(body)
                    tar.addfile(m, io.BytesIO(body))
            actual, kind = capture["read_reproducer"](str(path))
            self.assertEqual(kind, "reproduce")
            self.assertEqual(actual, ([] if version.startswith(b"bald") else ["/replay.txt"]) + ["/dir/replay.txt"])
            self.assertFalse(path.exists())

    def invoke(self, args, fake, mode="lld"):
        records = self.root / "records"
        records.mkdir()
        changes = dict(RECORDS=str(records), read_mode=lambda: mode, LLD="reference", BFD="gnu",
                       ld_so_conf_files=lambda: [], describe_input=lambda path, cwd: {"path": path},
                       file_digest=lambda path, st: "ab" * 32)
        with contextlib.chdir(self.root), patch.dict(driver.__globals__, changes), \
                patch.object(sys, "argv", ["ld." + mode, *args]), patch.object(subprocess, "run", fake):
            result = driver()
        case, = (records / "links").glob("*.json")
        return result, json.loads(case.read_bytes())

    def test_save_temps_keeps_dumpdir_last(self):
        shim = self.root / "as-capture" / "as"
        shim.parent.mkdir()
        shim.touch()
        head = "'-B' '/work/gcc/' '-flto' '-save-temps' "
        tail = "'-dumpdir' 'dir with spaces/outputs.'"
        extra = f"'-B' '{shim.parent}/'"
        seen = []

        def link(cmd, **kwargs):
            seen.append(kwargs["env"]["COLLECT_GCC_OPTIONS"])
            Path("user.d").write_text("a.out: input.o\n")
            return subprocess.CompletedProcess(cmd, 0, stderr=b"")

        with patch.dict(os.environ, {"COLLECT_GCC_OPTIONS": head + tail}, clear=True), \
                patch.dict(driver.__globals__, AS_CAPTURE=str(shim)):
            options = capture["assembler_options"]
            self.assertEqual(options(""), extra)
            self.assertEqual(options("'-O2'"), "'-O2' " + extra)
            self.assertEqual(options(tail), extra + " " + tail)
            result, record = self.invoke(["-plugin", "liblto_plugin.so", "input.o",
                                          "--dependency-file", "user.d"], link, mode="bfd")
        self.assertEqual(result, 0)
        self.assertEqual(seen, [head + extra + " " + tail])
        self.assertEqual(record["env"]["COLLECT_GCC_OPTIONS"], head + tail)

    def test_offload_environment_survives_capture_dataset_and_replay(self):
        import replay
        from unittest.mock import Mock

        build = runpy.run_path(str(Path(__file__).with_name("build-dataset.py")))
        args = ["input.o", "--dependency-file", "user.d"]
        core = {"COLLECT_GCC": "xgcc", "COLLECT_GCC_OPTIONS": "'-B' '/work/gcc/'",
                "COLLECT_LTO_WRAPPER": "/work/gcc/lto-wrapper"}
        env = {**core, "OFFLOAD_TARGET_NAMES": "nvptx-none", "GCC_EXEC_PREFIX": "/work/",
               "COMPILER_PATH": "/work/gcc/:/bin", "LIBRARY_PATH": "/work/lib/"}

        def link(cmd, **kwargs):
            Path("user.d").write_text("a.out: input.o\n")
            return subprocess.CompletedProcess(cmd, 0, stderr=b"")

        with patch.dict(os.environ, {**env, "UNRELATED": "ignored"}, clear=True):
            result, record = self.invoke(args, link)
        self.assertEqual(result, 0)
        self.assertEqual(record["env"], env)
        (self.root / "usr").mkdir(exist_ok=True)
        for settings in (core, env, {**env, "OFFLOAD_TARGET_DEFAULT": "1"}):
            published = build["replay_env"]({**record, "env": {**settings, "UNRELATED": "ignored"}})
            self.assertEqual(published, settings)
            toolchain = Mock(error="", path="/bin")
            toolchain.install.return_value = []
            with patch.object(replay, "has_gcc_lto_ir", return_value=True), \
                    patch.object(replay, "_toolchains", {}), \
                    patch.object(replay, "GccToolchain", return_value=toolchain):
                res = replay.gcc_lto_sandbox(self.root, {**record, "env": published},
                                             ["-plugin", "/work/gcc/liblto_plugin.so"], self.root)
            pairs = dict(zip(res["env"][1::3], res["env"][2::3]))
            self.assertEqual({k: pairs[k] for k in settings}, settings)
            self.assertEqual("OFFLOAD_TARGET_DEFAULT" in pairs, "OFFLOAD_TARGET_DEFAULT" in settings)

    def test_preserve_cmake_dependency_file(self):
        args = ["input.o", "--dependency-file", "user.d"]
        def link(cmd, **kwargs):
            self.assertEqual(cmd, ["reference", *args])
            Path("user.d").write_text("a.out: input.o\n")
            Path("a.out").write_bytes(image(False, "<", "program"))
            return subprocess.CompletedProcess(cmd, 0, stderr=b"")
        result, record = self.invoke(args, link)
        self.assertEqual(result, 0)
        self.assertEqual((self.root / "user.d").read_text(), "a.out: input.o\n")
        self.assertEqual(record["inputs"], [{"path": "input.o"}])
        self.assertEqual(record["output_build_id"], "123456789a")

    def test_stale_dependency_file_after_failed_link(self):
        args = ["input.o", "--dependency-file=user.d"]
        dep = self.root / "user.d"
        dep.write_text("a.out: old.o\n")
        (self.root / "input.o").touch()
        calls = []
        def link(cmd, **kwargs):
            calls.append(cmd)
            return subprocess.CompletedProcess(cmd, 1, stdout=b"", stderr=b"")
        result, record = self.invoke(args, link, "bfd")
        self.assertEqual(result, 1)
        self.assertEqual(calls, [["gnu", *args], ["gnu", *args, "--trace"]])
        self.assertEqual(record["inputs"], [{"path": "input.o"}])
        self.assertFalse(record["depfile"])
        self.assertEqual(dep.read_text(), "a.out: old.o\n")

    def test_missing_dependency_argument_never_consumes_retry_flag(self):
        calls = []
        def link(cmd, **kwargs):
            calls.append(cmd)
            return subprocess.CompletedProcess(cmd, 1, stdout=b"", stderr=b"")
        result, record = self.invoke(["--dependency-file"], link)
        self.assertEqual(result, 1)
        self.assertEqual(calls, [["reference", "--dependency-file"]])
        self.assertEqual(record["inputs_from"], "operands")


if __name__ == "__main__":
    unittest.main()
