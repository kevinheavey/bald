import tempfile
import unittest
from pathlib import Path

from check_capture import CRON, SYNC, check_units, expected_inputs, inspect_links
from retry import obtain


class Systems(unittest.TestCase):
    def setUp(self):
        category, pf = SYNC.split("/")
        self.link = dict(env=dict(CATEGORY=category, PF=pf, EBUILD_PHASE="compile"),
                         output="lsyncd", exit=0, output_sha256="a" * 64,
                         inputs=[dict(path=n, sha256="b" * 64) for n in expected_inputs(SYNC, "lsyncd")])
        self.good = "GNU C17 16.2.1 -g -O0 -fPIC"

    def test_probes(self):
        configure = dict(self.link, env=dict(self.link["env"], EBUILD_PHASE="configure"))
        probes = [configure, dict(self.link, output="cmTC_000"), dict(self.link, exit=1)]
        with self.assertRaises(ValueError):
            inspect_links(SYNC, probes, lambda _: [("test.c", self.good)])
        result = inspect_links(SYNC, probes + [self.link], lambda _: [("test.c", self.good)])
        self.assertEqual(set(result["raw_links"]), {"lsyncd"})

    def test_bad_producers(self):
        for lines in ([], ["GNU C -O0"], ["GNU C -g"], [self.good, "GNU C -O2 -g"],
                      [self.good + " -O3"], [self.good + " -g0"]):
            with self.subTest(lines=lines), self.assertRaises(ValueError):
                inspect_links(SYNC, [self.link], lambda _: [("t.c", line) for line in lines])

    def test_go_main(self):
        good = "Go cmd/compile go1.27.4; -N -l -shared regabi"
        check_units(CRON, "go.o", [("main", good)])
        for units in ([("runtime", good)], [("main", good.replace("-N ", ""))]):
            with self.assertRaises(ValueError):
                check_units(CRON, "go.o", units)

    def test_go_probe(self):
        self.link.update(env=dict(CATEGORY="app-admin", PF="cronlocker-0.5.0", EBUILD_PHASE="compile"),
                         output=f"/var/tmp/portage/{CRON}/temp/go-link-1/a.out")
        with self.assertRaisesRegex(ValueError, "missing links"):
            inspect_links(CRON, [self.link], lambda _: self.fail("read probe"))

    def test_missing_object(self):
        self.link["inputs"].pop()
        with self.assertRaisesRegex(ValueError, "wrong objects"):
            inspect_links(SYNC, [self.link], lambda _: [("test.c", self.good)])

    def test_offline_tampering(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "archive"
            path.write_bytes(b"wrong")
            with self.assertRaisesRegex(ValueError, "mismatch"):
                obtain(path, "", "0" * 64, False)


if __name__ == "__main__":
    unittest.main()
