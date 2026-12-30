"""Optional byte comparison for the seven W33Window links in disposable Docker.

Only use completed, checked local captures. No host extraction, bind mounts
or target execution. Each image contains just one link's inputs and the
reference tool in its own directory, outside ld's library search path.
"""
from contextlib import ExitStack
import hashlib
import io
import os
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile
import unittest

import zstandard

from test_w33_window import EXPECTED, verify, window

PLUGIN = "/usr/libexec/gcc/x86_64-pc-linux-gnu/16/liblto_plugin.so"
LOADER = "ld-linux-x86-64.so.2"
BINUTILS = "usr/lib64/binutils/x86_64-pc-linux-gnu/2.47/"
BFD = "libbfd-2.47.0.gentoo-sys-devel-binutils-st.so"
CTF = "libctf-2.47.0.gentoo-sys-devel-binutils-st.so"
TOOLS = {
    "usr/x86_64-pc-linux-gnu/binutils-bin/2.47/ld": "ld.bfd",
    "usr/lib64/" + LOADER: LOADER,
    "usr/lib64/libc.so.6": "libc.so.6",
    "usr/lib64/libz.so.1.4": "libz.so.1",
    "usr/lib64/libzstd.so.1.6.0": "libzstd.so.1",
    BINUTILS + "libsframe.so.3.0.0": "libsframe.so.3",
    BINUTILS + BFD: BFD,
    BINUTILS + CTF: CTF,
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def reference(base):
    window.check(base, window.retry_plan.DIGESTS["base.tar"])
    tools, links, plugin = {}, {}, None
    with tarfile.open(base, "r|", bufsize=1024 * 1024) as tar:
        for member in tar:
            name = member.name.removeprefix("./")
            if name.startswith("var/"):
                break
            if member.issym() and name.rpartition("/")[0] in ("", "usr"):
                links[name] = member.linkname
            if name in TOOLS:
                tools[".reference/" + TOOLS[name]] = tar.extractfile(member).read()
            if name == PLUGIN[1:]:
                plugin = sha(tar.extractfile(member).read())
    verify.gate.require(len(tools) == len(TOOLS) and plugin
                        and sha(tools[".reference/ld.bfd"]) == verify.gate.LINKER, "wrong tools")
    return tools, links, plugin


@unittest.skipUnless(os.getenv("W33_WINDOW_RUN") and os.getenv("W33_WINDOW_CACHE"),
                     "set W33_WINDOW_RUN and W33_WINDOW_CACHE to relink in Docker")
class RelinkTests(unittest.TestCase):
    def image_tar(self, store, row):
        files = self.tools.copy()
        links = self.roots.copy()
        cwd = row["cwd"].lstrip("/")
        self.assertEqual(row["argv0"], "ld")
        self.assertEqual(row["args"][:2], ["-plugin", PLUGIN])
        self.assertFalse(any(re.match(r"^-+plugin(=|$)", arg) for arg in row["args"][2:]))
        self.assertFalse(row["response_files"])
        self.assertFalse(verify.replay.linker_env(row))
        for item in row["inputs"]:
            digest = item["sha256"]
            self.assertRegex(digest, r"\A[0-9a-f]{64}\Z")
            blob = verify.gate.regular(store, f"{digest[:2]}/{digest}.zst")
            with zstandard.open(blob, "rb") as stream:
                data = stream.read()
            self.assertEqual((sha(data), len(data)), (digest, item["size"]))
            name = item.get("real", os.path.normpath(os.path.join(row["cwd"], item["path"])))
            name = name.lstrip("/")
            self.assertNotIn("..", Path(name).parts)
            self.assertTrue(files.setdefault(name, data) == data, name)
            for sym in item.get("symlinks", []):
                key, target = sym["link"].lstrip("/"), sym["target"]
                self.assertEqual(links.setdefault(key, target), target)
        self.assertEqual(sha(files[PLUGIN[1:]]), self.plugin)
        self.assertNotIn(cwd + "/" + row["output"], files.keys() | links.keys())

        # Install regular files before the recorded relative symlinks.
        dirs = {cwd, "tmp", "usr/lib", "usr/bin"}
        for path in files.keys() | links.keys() | dirs:
            dirs.update(str(d) for d in Path(path).parents if str(d) != ".")
        self.assertFalse(links.keys() & (dirs | files.keys()))
        buf = io.BytesIO()
        with tarfile.open(fileobj=buf, mode="w") as tar:
            for name in sorted(dirs):
                entry = tarfile.TarInfo(name)
                entry.type, entry.mode = tarfile.DIRTYPE, 0o755
                if name in (cwd, "tmp"):
                    entry.uid = 65534
                tar.addfile(entry)
            for name, data in files.items():
                entry = tarfile.TarInfo(name)
                entry.mode = 0o755 if name in self.tools else 0o644
                entry.size = len(data)
                tar.addfile(entry, io.BytesIO(data))
            for name, target in links.items():
                self.assertFalse(target.startswith("/") or ".." in Path(target).parts + Path(name).parts)
                entry = tarfile.TarInfo(name)
                entry.type, entry.linkname = tarfile.SYMTYPE, target
                tar.addfile(entry)
        return buf.getvalue()

    def relink(self, root, row):
        def docker(*args, data=None):
            return subprocess.check_output(["docker", "--host=unix:///var/run/docker.sock", *args],
                                           input=data, timeout=120,
                                           env=dict(PATH=os.environ["PATH"], DOCKER_CONFIG=config))

        with tempfile.TemporaryDirectory() as config, ExitStack() as cleanup:
            image = docker("import", "-", data=self.image_tar(root / "store", row)).decode().strip()
            cleanup.callback(docker, "image", "rm", image)
            cid = docker("create", "--pull=never", "--network=none", "--user=65534:65534",
                         "--cap-drop=ALL", "--security-opt=no-new-privileges", "--pids-limit=64",
                         "--memory=512m", "--workdir", row["cwd"], image, "/.reference/" + LOADER,
                         "--inhibit-cache", "--library-path", "/.reference", "--argv0", row["argv0"],
                         "/.reference/ld.bfd", *row["args"]).decode().strip()
            cleanup.callback(docker, "rm", "-f", cid)
            fmt = "{{.HostConfig.NetworkMode}} {{len .Mounts}} {{if .Config.Env}}env{{else}}empty{{end}}"
            self.assertEqual(docker("inspect", "-f", fmt, cid).strip(), b"none 0 empty")
            docker("start", "-a", cid)
            self.assertEqual(docker("inspect", "-f", "{{.State.ExitCode}}", cid).strip(), b"0")
            output = row["output"]
            data = docker("cp", cid + ":" + row["cwd"] + "/" + output, "-")
            with tarfile.open(fileobj=io.BytesIO(data)) as tar:
                member, = tar.getmembers()
                self.assertTrue(member.isreg())
                actual = tar.extractfile(member).read()
            self.assertEqual((sha(actual), len(actual)), (row["output_sha256"], row["output_size"]))
            self.assertTrue(actual == verify.gate.regular(root, "final/" + output).read_bytes(), output)
            print("Byte-identical", output, sha(actual), flush=True)

    def test_seven_links(self):
        base = Path(os.environ["W33_WINDOW_CACHE"]) / "base.tar"
        self.tools, self.roots, self.plugin = reference(base)
        run = Path(os.environ["W33_WINDOW_RUN"]).resolve()
        for cpv, outputs in EXPECTED.items():
            root = run / "recaptured" / cpv.replace("/", "__")
            self.assertEqual((root / "guest.status").read_text().strip(), "0")
            links, _ = verify.select(root, cpv, outputs)
            for name, (_, row) in links.items():
                with self.subTest(output=name):
                    self.assertEqual(row["output"], name)
                    self.relink(root, row)


if __name__ == "__main__":
    unittest.main()
