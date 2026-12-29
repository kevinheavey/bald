"""Exercise the generated shell wrapper in a temporary offline Linux root."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

GENERATOR = Path(__file__).with_name("capture_archives.py")
FIRST = "app-admin/fetchlog-1.6"
SECOND = "other/fetchlog-1.6"

COMPILE = r"""
set -eu
test "$2" = debug
echo override >> /etc/portage/make.conf
echo 100 > /corpus/build.ns
echo 0 > /corpus/status
mode=$(cat /seed/mode)
if [[ $mode == fail ]]; then echo 23 >/corpus/status; exit 23; fi
CATEGORY=${1%/*}
PF=${1#*/}
EBUILD_PHASE=prepare
A=wrong
source /etc/portage/bashrc
EBUILD_PHASE=compile
(CATEGORY=dependency; source /etc/portage/bashrc)
unset MAKEFLAGS
A="  renamed.tar.gz   patch.xz "
if [[ $CATEGORY == other ]]; then A=other.zip; fi
if [[ $mode == empty ]]; then A=; fi
if [[ $mode == unsafe ]]; then A=../other.zip; fi
if [[ $mode == missing ]]; then A=absent; fi
if [[ $mode != skip ]]; then
    source /etc/portage/bashrc
    if [[ $mode == conflict ]]; then A=patch.xz; fi
    source /etc/portage/bashrc
    if [[ $CATEGORY == app-admin ]]; then
        [[ $MAKEFLAGS == 'CFLAGS=-O0\ -g\ -pipe\ -Wall'* ]]
    else
        [[ -z ${MAKEFLAGS:-} ]]
    fi
fi
echo '{}' >/corpus/records/links/link.json
mkdir -p "/var/tmp/portage/$1/temp"
if [[ $mode == stale ]]; then exit 0; fi
cat >"/var/tmp/portage/$1/temp/environment" <<'ENV'
A="also-wrong"
CFLAGS="-O2"
declare -x CFLAGS="-O0 -g -pipe -fcommon"
export CXXFLAGS='-O0 -g3 -pipe'
declare -- LDFLAGS="-Wl,-z,now"
declare USE="a b"
declare RESTRICT=""
LICENSE=MIT
INHERITED=" toolchain-funcs"
CHOST=x86_64-pc-linux-gnu
touch /executed
ENV
"""


class Wrapper(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.seed = self.root / "seed"
        self.portage = self.root / "etc/portage"
        self.corpus = self.root / "corpus"
        dist = self.root / "var/cache/distfiles"
        for directory in (self.seed, self.portage, dist):
            directory.mkdir(parents=True)
        for name in ("renamed.tar.gz", "patch.xz", "other.zip"):
            (dist / name).touch()
        for name in ("bin", "lib", "lib64"):
            (self.root / name).symlink_to("usr/" + name)
        (self.portage / "make.conf").write_text("original")
        (self.portage / "bashrc").write_text("# original")
        (self.seed / "packages").write_text(f"{FIRST}\n{SECOND}\n")
        (self.seed / "compile.sh").write_text(COMPILE)
        (self.seed / "collect.py").write_text(
            'import json,sys; print(json.dumps({"target":sys.argv[1]}))'
        )
        command = [sys.executable, str(GENERATOR)]
        wrapper = self.seed / "capture.sh"
        subprocess.run([*command, "--out", wrapper], check=True)
        self.assertEqual(wrapper.read_bytes(), subprocess.check_output(command))

    def attempt(self, cpv, mode="ok", code=0):
        (self.seed / "mode").write_text(mode)
        run = subprocess.run([
            "bwrap", "--unshare-all", "--clearenv", "--setenv", "PATH", "/usr/bin",
            "--bind", self.root, "/", "--ro-bind", "/usr", "/usr", "--dev", "/dev",
            "--chdir", "/", "bash", "/seed/capture.sh", cpv,
        ], capture_output=True, text=True)
        self.assertEqual(run.returncode, code, run.stderr)
        self.assertEqual((self.portage / "make.conf").read_text(), "original")
        self.assertEqual((self.portage / "bashrc").read_text(), "# original")
        self.assertFalse((self.root / "executed").exists())
        metadata = self.corpus / "effective.json"
        if code:
            self.assertFalse(metadata.exists())
            return
        records = self.corpus / "records"
        self.assertTrue((records / "links-bfd/link.json").is_file())
        self.assertEqual(json.loads((records / "installed.json").read_text())["target"], cpv)
        return json.loads(metadata.read_text())

    def test_sequential_and_retry(self):
        first = self.attempt(FIRST)
        self.assertEqual(first["A"], "renamed.tar.gz patch.xz")
        self.assertEqual(first["CFLAGS"], "-O0 -g -pipe -fcommon")
        self.assertEqual(first["CXXFLAGS"], "-O0 -g3 -pipe")
        self.assertEqual(first["LDFLAGS"], "-Wl,-z,now")
        self.assertEqual(first["INHERITED"], " toolchain-funcs")
        self.assertEqual(self.attempt(SECOND)["A"], "other.zip")
        self.assertEqual(self.attempt(FIRST), first)
        self.attempt(FIRST, "stale", 1)

    def test_invalid_observations(self):
        for mode in ("skip", "empty", "conflict", "unsafe", "missing"):
            with self.subTest(mode=mode):
                self.attempt(FIRST, mode, 1)

    def test_failed_compile(self):
        self.attempt(FIRST, "fail", 23)
        self.assertEqual((self.corpus / "status").read_text(), "23\n")

    def test_reject_before_build(self):
        for cpv in ("../fetchlog-1.6", "app-admin/fetchlog-1", FIRST + "\n" + SECOND):
            self.attempt(cpv, code=1)
            self.assertFalse(self.corpus.exists())


if __name__ == "__main__":
    unittest.main()
