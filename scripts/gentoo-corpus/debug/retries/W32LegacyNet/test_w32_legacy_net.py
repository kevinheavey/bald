"""Small negative checks plus optional verification of real offline captures."""
import hashlib
import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

import retry_net as retry
from verify_net import verify_capture, verify_flags


class LegacyNet(unittest.TestCase):
    def test_scope(self):
        self.assertEqual(set(retry.TARGETS), {
            "net-dns/dnrd-2.20.3-r3",
            "net-misc/gofish-1.2-r2",
            "net-misc/netkit-bootparamd-0.17-r5",
            "net-misc/rsync-bpc-3.1.3.0_p20250706",
            "www-misc/multisort-1.1-r2",
        })
        for pin in retry.PINS.values():
            for key in ("recipe", "sha256"):
                self.assertRegex(pin[key], r"^[0-9a-f]{64}$")
        for file in retry.HERE.glob("*.sh"):
            subprocess.run(["bash", "-n", file], check=True)

    def test_only_target_cflags_change(self):
        source = 'printf ... "$flags" "$flags" "$flags"\nstart=$(date +%s)\n'
        for cpv in retry.TARGETS:
            with self.subTest(cpv=cpv):
                self.assertEqual(retry.compile_script(source, cpv, "baseline"), source)
                result = retry.compile_script(source, cpv, "retry")
                inline = cpv.startswith(("net-misc/gofish-", "www-misc/multisort-"))
                extra = "-fgnu89-inline" if inline else "-std=gnu17"
                self.assertIn(f'"$flags" "$flags {extra}" "$flags"', result)
                self.assertEqual("export DEBUG=1" in result, cpv == retry.NETKIT)
        with self.assertRaises(ValueError):
            retry.compile_script(source, retry.RPC, "retry")

    def test_flags(self):
        verify_flags("GNU C17 16.2.1 -O0 -g -pipe -I/usr/include/tirpc")
        verify_flags("-O0 -g -g")
        for flags in ("-O0", "-g", "-O0 -g -O2", "-O0 -g -g0", "-O0 -g -ggdb0"):
            with self.subTest(flags=flags), self.assertRaises(ValueError):
                verify_flags(flags)

    def test_archive_and_selection(self):
        pin = {"archive": "expected.tar.gz", "cflag": "-fgnu89-inline", "links": {"gofish": 1}}
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "status").write_text("0")
            (root / "archives").write_text(pin["archive"])
            env = {"A": "other.tar.gz", "USE": "amd64", "CFLAGS": "-O0 -g -fgnu89-inline",
                   "LDFLAGS": "-Wl,-O1 -Wl,--as-needed -Wl,-z,pack-relative-relocs"}
            (root / "effective.json").write_text(json.dumps(env))
            with self.assertRaisesRegex(ValueError, "archive mismatch"):
                verify_capture(root, pin, "amd64")
            env["A"] = pin["archive"]
            (root / "effective.json").write_text(json.dumps(env))
            with self.assertRaisesRegex(ValueError, "USE mismatch"):
                verify_capture(root, pin, "amd64 acl")
            with self.assertRaisesRegex(ValueError, "expected"):
                verify_capture(root, pin, "amd64")

    if os.environ.get("W32_INPUTS"):
        def test_preparation_and_measured_scripts(self):
            inputs = Path(os.environ["W32_INPUTS"])
            with tempfile.TemporaryDirectory() as temp:
                seed = retry.prepare(inputs, Path(temp))
                original = (seed / "compile.sh").read_text()
                configure = (seed / "configure.sh").read_text()
                for cpv in retry.TARGETS:
                    script = retry.compile_script(original, cpv, "retry")
                    setup = retry.configure_script(configure, cpv)
                    if cpv == retry.NETKIT:
                        expected = "7e89db975a8a0898fdd9a390ae9ae5026e56acfed8305cde5413b96117108faa"
                        self.assertEqual(hashlib.sha256(setup.encode()).hexdigest(),
                                         "f0d801aa6d21f4884b510c46e31e790fb2e56f31a7774832f7e4b35f4e3f834e")
                    else:
                        self.assertEqual(setup, configure)
                        expected = ("313c595e59fd4b5097566e9844167f0d01cd5437056566e55c1b3e9ad4a039b5"
                                    if "-std=gnu17" in script else
                                    "9a5c1ae422ccbb9a9008d9688327099a9d6b47c6166c077aa61ab5ffa7f52a75")
                    self.assertEqual(hashlib.sha256(script.encode()).hexdigest(), expected)

    if os.environ.get("W32_RESULTS"):
        def test_captures(self):
            roots = [Path(d) for d in os.environ["W32_RESULTS"].split(os.pathsep)]
            for cpv in retry.TARGETS:
                with self.subTest(cpv=cpv):
                    slug = cpv.replace("/", "__")
                    root, = [path for parent in roots for path in parent.glob(f"*/{slug}")
                             if (path / "effective.json").exists()]
                    release = json.loads((root.parents[1] / "release.json").read_text())
                    verify_capture(root, retry.PINS[cpv], release[cpv]["use"])


if __name__ == "__main__":
    unittest.main()
