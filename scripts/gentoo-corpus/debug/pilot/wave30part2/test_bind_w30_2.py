"""Offline wave 30 part 2 binding tests. See binding.md for public input pins."""

import argparse
from copy import deepcopy
import csv
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

DEBUG = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(DEBUG))
from pilot.wave30part2 import bind_captures as binding, extract_wave30part2 as wave
import review_owners
from review_owners import parse, sha

TARGET = "app-admin/cancd-0.1.0-r6"
SECOND = "app-admin/sysstat-12.6.2-r2"
OTHER = "app-admin/cancd-0.1.0-r5"
LIBC = "sys-libs/glibc-2.43-r7"
TARGETS = {r["cpv"]: r for r in wave.TARGETS}


def write(path, data):
    path.write_text(json.dumps(data, sort_keys=True) + "\n")


def read(path):
    return parse(path.read_bytes())


def csv_data(rows, header=binding.HEADER):
    stream = io.StringIO(newline="")
    csv.writer(stream).writerows([header, *rows])
    return stream.getvalue().encode()


class Fixtures(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = root = Path(tmp.name)
        self.args = argparse.Namespace(captures=root / "recaptured", draft=root / "draft.json",
                                       candidates=root / "candidates.csv", out=root / "bound")
        self.link = self.add(TARGET)
        self.folder = self.link.parents[2]
        self.effective = self.folder / "effective.json"
        self.installed = self.folder / "records/installed.json"

    def add(self, cpv, name="tool", shared=False):
        folder = self.args.captures / cpv.replace("/", "__")
        links = folder / "records/links-bfd"
        links.mkdir(parents=True, exist_ok=True)
        if not (folder / "effective.json").exists():
            row = TARGETS.get(cpv, TARGETS[TARGET])
            flags = dict(LICENSE=row["license"], RESTRICT="", A=Path(row["file"]).name,
                         USE=" ".join(binding.configurations(cpv)[-1]))
            write(folder / "effective.json", flags)
            write(folder / "records/installed.json", dict(
                target=cpv, packages=[dict(cpv=LIBC, LICENSE="LGPL-2.1+")],
                target_elf=[], target_distfiles=[flags["A"]],
                input_owners={"/usr/lib64/libc.so": LIBC},
            ))
            (folder / "status").write_text("0\n")
            (folder / "archives").write_text((flags["A"] + "\n") * 2)
        inputs = [dict(path="./tool.o", sha256="a" * 64, size=32)]
        if shared:
            inputs.append(dict(path="/lib64/libc.so", real="/usr/lib64/libc.so",
                               sha256="b" * 64, size=100))
        output = f"bin/{name},out"
        category, pf = cpv.split("/")
        record = dict(
            argv0="ld", args=["-o", output, "@./list"], cwd=f"/var/tmp/portage/{cpv}/work",
            env=dict(CATEGORY=category, PF=pf, EBUILD_PHASE="compile"),
            output=output, output_kind="dyn", output_sha256="d" * 64, output_size=128,
            exit=0, flavor="bfd", mode="bfd", depfile=True, inputs=inputs,
            response_files=[dict(path="./list", sha256="c" * 64, size=8)],
        )
        path = links / (name + ".json")
        write(path, record)
        return path

    def candidates(self, draft):
        self.rows = [[cpv, c["case_id"], digest, c["record"], c["output"]]
                     for cpv, p in draft["packages"].items()
                     for digest, c in p["candidates"].items()]
        self.args.candidates.write_bytes(csv_data(self.rows))

    def scan(self, *targets):
        draft, inventory = review_owners.scan(self.args.captures, targets or [TARGET])
        draft["release_matches"] = []
        draft["snapshot"] = sha(json.dumps([draft, inventory], sort_keys=True).encode())
        write(self.args.draft, draft)
        self.candidates(draft)
        return draft


class CaptureChecks(Fixtures):
    def bind(self, rows=None, draft=None):
        # Exercise capture checks without downloading or faking an extractor pin.
        source = dict(owners={c: {"license": r["license"]} for c, r in TARGETS.items()},
                      archives={c: {"path": r["file"]} for c, r in TARGETS.items()},
                      source_revision=wave.pilot.SOURCE, public_revision=wave.PUBLIC, part=wave.PART)
        selected, _ = binding.selection(csv_data(self.rows if rows is None else rows), TARGETS)
        return binding.bind(self.args.captures, draft or read(self.args.draft), selected, source)

    def test_csv(self):
        self.scan()
        row, = self.rows
        selected, count = binding.selection(csv_data([row, [OTHER, *row[1:]]]), TARGETS)
        self.assertEqual(count, 1)
        self.assertEqual(selected[TARGET]["tool.json"][2], "bin/tool,out")
        for data in (
            csv_data([]), csv_data([row], binding.HEADER[::-1]), csv_data([row[:-1]]),
            csv_data([[OTHER, *row[1:]]]), csv_data([row, row]), b'\xff', b'"unfinished',
        ):
            with self.subTest(data=data), self.assertRaises((ValueError, csv.Error)):
                binding.selection(data, TARGETS)
        for key, bad in [(0, "app-admin/cancd"), (1, "F" * 24), (2, "f" * 63),
                         (3, "../tool.json"), (3, r"dir\tool.json"), (3, "tool"), (4, "")]:
            changed = row.copy()
            changed[key] = bad
            with self.subTest(key=key, bad=bad), self.assertRaises(ValueError):
                binding.selection(csv_data([changed]), TARGETS)

    def test_every_identity_field_and_raw_bytes(self):
        self.scan()
        self.bind()
        for i, value in enumerate((SECOND, "0" * 24, "0" * 64, "other.json", "bin/tool")):
            row = self.rows[0].copy()
            row[i] = value
            with self.subTest(i=i), self.assertRaises((ValueError, OSError)):
                self.bind([row])
        for path in (self.link, self.installed, self.effective):
            raw = path.read_bytes()
            path.write_bytes(raw + b" ")
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "SHA-256"):
                self.bind()
            path.write_bytes(raw)
        raw = self.link.read_bytes()
        self.link.write_bytes(b'{"output":"another",' + raw[1:])
        self.rows[0][2] = sha(self.link.read_bytes())
        with self.assertRaisesRegex(ValueError, "duplicate key"):
            self.bind()

    def test_repeated_case_needs_exact_capture(self):
        write(self.link.with_name("repeat.json"), dict(read(self.link), seconds=1))
        self.scan()
        a, b = self.rows
        self.assertEqual(a[1], b[1])
        self.assertNotEqual(a[2], b[2])
        with self.assertRaisesRegex(ValueError, "duplicate selection"):
            self.bind()
        evidence, *_ = self.bind([b])
        self.assertEqual(set(evidence["packages"][TARGET]["approved"]), {b[2]})
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            self.bind([[*a[:3], *b[3:]]])

    def test_edited_subset_does_not_depend_on_global_checksum(self):
        self.add(OTHER)
        draft = self.scan(TARGET, OTHER)
        digest = sha(self.link.read_bytes())
        for key, value in (("role", "shipped"), ("owners_reviewed", True), ("evidence", {}),
                           ("inputs", {"./tool.o": "a" * 64}), ("input_owners", {}),
                           ("record", "other.json"), ("case_id", "0" * 24)):
            changed = deepcopy(draft)
            changed["packages"][TARGET]["candidates"][digest][key] = value
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "edited"):
                self.bind(draft=changed)
        for key, value in (("license", "MIT"), ("observations", {}), ("notices", ["ok"]),
                           ("redistributable", True), ("restrictions_reviewed", True),
                           ("notices_reviewed", True), ("missing_restrict", {TARGET: ""})):
            changed = deepcopy(draft)
            changed["owners"][TARGET][key] = value
            with self.subTest(key=key), self.assertRaises((ValueError, KeyError)):
                self.bind(draft=changed)
        draft["packages"][TARGET]["approved"] = {"anything": {}}
        with self.assertRaisesRegex(ValueError, "draft"):
            self.bind(draft=draft)

    def test_probes_and_bad_links_even_with_fresh_draft(self):
        original = read(self.link)
        item, = original["inputs"]
        for changes in [
            dict(output="conftest"), dict(output="cmTC_DEAD"), dict(output="/dev/null"),
            dict(output="/dev/./null"), dict(output="CMakeFiles/./CMakeScratch/build/try"),
            dict(cwd=original["cwd"] + "/meson-private"), dict(env={"EBUILD_PHASE": "configure"}),
            dict(role="configure-probe"), dict(cpv=OTHER), dict(cp="app-admin/other"),
            dict(cwd=f"/var/tmp/portage/{TARGET}0/work"), dict(env={"PF": "other-1"}),
            dict(env={"CATEGORY": "app-editors"}), dict(case_id="0" * 24),
            dict(mode="lld"), dict(exit=1), dict(exit=False), dict(output_kind="rel"),
            dict(depfile=False), dict(output_size=True), dict(output_error="failed"),
            dict(output_sha256="invalid"), dict(args=["-o", "wrong", "@./list"]),
            dict(args=["-o", "wrong"], response_files=[]), dict(response_files=[]),
            dict(inputs=[item, item]), dict(inputs=[dict(item, owner=LIBC)]),
            dict(inputs=[dict(item, size=True)]), dict(inputs=[dict(item, sha256="invalid")]),
            dict(inputs=[dict(item, path="/tmp/unowned")]), dict(input_owners={}),
            dict(inputs=[item, dict(item, path="tool.o", sha256="f" * 64)]),
            dict(inputs=[item, dict(item, path="different.o", size=1)]),
            dict(inputs=[dict(item, path=original["output"])]),
            dict(inputs=[dict(item, real="relative")]),
            dict(response_files=[dict(original["response_files"][0], owner=LIBC)]),
        ]:
            record = dict(original, **changes)
            if "output" in changes:
                record["args"] = ["-o", record["output"], "@./list"]
            write(self.link, record)
            self.scan()
            # Propose even records that the real scanner excluded.
            row = [TARGET, review_owners.dataset.case_id(record), sha(self.link.read_bytes()),
                   self.link.name, record["output"]]
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                self.bind([row])

    def test_metadata_and_compilation(self):
        flags = read(self.effective)
        for changes in (dict(PF="wrong"), dict(cpv=OTHER), dict(target=OTHER), dict(CPV=OTHER),
                        dict(LICENSE="MIT"),
                        dict(A="other.tar.gz"), dict(A=flags["A"] + " extra.tgz"),
                        dict(USE="amd64"), dict(RESTRICT=None),
                        *[dict(RESTRICT=f"flag? ( {t} )") for t in ("fetch", "mirror", "bindist")]):
            write(self.effective, dict(flags, **changes))
            self.scan()
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                self.bind()
        write(self.effective, flags)
        installed = read(self.installed)
        for old in (dict(LICENSE="MIT"), dict(LICENSE=flags["LICENSE"], RESTRICT="test")):
            packages = [*installed["packages"], dict(cpv=TARGET, **old)]
            write(self.installed, dict(installed, packages=packages))
            self.scan()
            with self.subTest(old=old), self.assertRaisesRegex(ValueError, "conflicting"):
                self.bind()
        for bad in (dict(target_distfiles=["other.tar.gz"]), dict(input_owners={"x": OTHER})):
            write(self.installed, dict(installed, **bad))
            self.scan()
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, "installed"):
                self.bind()
        write(self.installed, installed)
        draft = self.scan()
        with self.assertRaisesRegex(ValueError, "snapshot"):
            self.bind(draft=dict(draft, snapshot="0" * 64))
        for name, value in (("status", "1\n"), ("archives", flags["A"] + "\nbad\n")):
            path = self.folder / name
            original = path.read_bytes()
            path.write_text(value)
            with self.subTest(name=name), self.assertRaises(ValueError):
                self.bind()
            path.write_bytes(original)

    def test_conflicting_shared_ownership_and_restrictions(self):
        self.add(TARGET, shared=True)
        other = self.add(SECOND, shared=True)
        path = other.parents[1] / "installed.json"
        installed = read(path)
        for restriction in ("", "mirror", None):
            installed["packages"][0]["RESTRICT"] = restriction
            write(path, installed)
            self.scan(TARGET, SECOND)
            with self.subTest(restriction=restriction), self.assertRaises(ValueError):
                self.bind()
        installed = read(self.installed)
        installed["packages"].append(dict(cpv=TARGET, LICENSE="GPL-2"))
        installed["input_owners"]["/lib64/libc.so"] = TARGET
        write(self.installed, installed)
        self.scan()
        with self.assertRaisesRegex(ValueError, "conflicting owner"):
            self.bind()

    def test_response_file_order_and_direct_output(self):
        link = read(self.link)
        link["args"].append("@./extra")
        link["response_files"].append(dict(path="./extra", sha256="f" * 64, size=12))
        write(self.link, link)
        self.scan()
        self.bind()
        link["response_files"].reverse()
        write(self.link, link)
        self.scan()
        with self.assertRaisesRegex(ValueError, "response file order"):
            self.bind()

    def test_unsafe_sibling(self):
        self.scan()
        self.link.with_name("other.json").symlink_to(self.link)
        with self.assertRaisesRegex(ValueError, "unsafe"):
            self.bind()


@unittest.skipUnless(os.getenv("WAVE30PART2_CACHE"), "requires offline wave30part2 cache")
class Extracted(Fixtures):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name) / "extracted"
        wave.build(Path(os.environ["WAVE30PART2_CACHE"]), cls.work)
        cls.source = read(cls.work / "evidence.json")

    def setUp(self):
        super().setUp()
        self.args.work = self.work

    def cli(self, expected):
        command = [sys.executable, "-B", binding.__file__]
        for key, value in vars(self.args).items():
            command.extend(["--" + key, str(value)])
        result = subprocess.run(command, capture_output=True, text=True)
        self.assertEqual(result.returncode, expected, result.stderr)
        self.assertFalse(result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        if expected == 1:
            self.assertIn("gaps.json", result.stderr)

    def test_all_eleven_and_private_output(self):
        link = read(self.link)
        link.pop("response_files")
        link["args"] = ["--output=" + link["output"], "./tool.o"]
        write(self.link, link)
        for cpv in TARGETS.keys() - {TARGET}:
            self.add(cpv)
        self.scan(*TARGETS)
        self.cli(0)
        out = self.args.out
        self.assertEqual(out.stat().st_mode & 0o777, 0o700)
        self.assertTrue(all(p.stat().st_mode & 0o077 == 0 for p in out.rglob("*")))
        evidence = read(out / "evidence.json")
        result = read(out / "gaps.json")
        self.assertTrue(evidence["review_required"] and result["review_required"])
        self.assertTrue(result["snapshot_checked"])
        self.assertEqual(result["issues"], [])
        self.assertEqual(result["unknown_restrict"], [])
        self.assertEqual(result["unselected_targets"], [])
        self.assertEqual(len(result["files"]), 20)
        self.assertEqual(evidence["archives"], self.source["archives"])
        self.assertEqual(evidence["draft_sha256"], sha(self.args.draft.read_bytes()))
        self.assertEqual(evidence["candidates_sha256"], sha(self.args.candidates.read_bytes()))
        self.assertEqual(evidence["extractor_sha256"]["evidence.json"],
                         sha((self.work / "evidence.json").read_bytes()))
        for cpv, cid, digest, name, output in self.rows:
            case = evidence["packages"][cpv]["approved"][digest]
            self.assertEqual((case["case_id"], case["record"], case["output"]), (cid, name, output))
            self.assertNotIn("role", case)
            self.assertFalse(result["owners"][cpv]["redistributable"])
            info = self.source["owners"][cpv]
            self.assertEqual(evidence["owners"][cpv], dict(info, restrict="", redistributable=False))
            self.assertIn(info["exceptions"][0], "\n".join(result["warnings"]))
        for name, digest in result["files"].items():
            self.assertEqual(sha((out / "notice-stage" / name).read_bytes()), digest)
        self.cli(2)
        self.assertEqual(read(out / "gaps.json"), result)

    def test_mixed_batch_shared_response_and_unknown_terms(self):
        self.add(TARGET, name="second", shared=True)
        self.add(TARGET, name="ignore")
        other = self.add(OTHER)
        record = read(self.link)
        record["args"] = ["@/usr/lib64/libc.so"]
        record["response_files"] = [dict(path="/usr/lib64/libc.so", sha256="b" * 64, size=100)]
        write(self.link, record)
        # The previous installation cannot supply the missing compile-phase value.
        data = read(self.installed)
        data["packages"].append(dict(cpv=TARGET, LICENSE="GPL-2", RESTRICT=""))
        write(self.installed, data)
        write(self.effective, dict(LICENSE="GPL-2"))
        self.scan(TARGET, OTHER)
        self.args.candidates.write_bytes(csv_data(r for r in self.rows if r[3] != "ignore.json"))
        other.parents[2].rename(self.root / "unavailable")
        self.cli(1)
        out = self.args.out
        gaps = read(out / "gaps.json")
        evidence = read(out / "evidence.json")
        self.assertEqual(gaps["outside_part_rows"], 1)
        self.assertFalse(gaps["snapshot_checked"])
        self.assertEqual(set(gaps["unselected_targets"]), TARGETS.keys() - {TARGET})
        self.assertEqual(gaps["shared_owners"], [LIBC])
        self.assertEqual(gaps["unknown_restrict"], [TARGET, LIBC])
        self.assertEqual(set(evidence["packages"]), {TARGET})
        self.assertEqual(set(evidence["archives"]), {TARGET})
        self.assertEqual(len(evidence["packages"][TARGET]["approved"]), 2)
        self.assertIn([TARGET, sha(self.link.read_bytes()), "response_files", "/usr/lib64/libc.so"],
                      gaps["uncovered"][LIBC])
        self.assertEqual({row[2] for row in gaps["uncovered"][LIBC]}, {"inputs", "response_files"})
        self.assertIn(f"{LIBC}: missing upstream attribution", gaps["issues"])
        for owner in (LIBC, TARGET):
            self.assertIn(f"{owner}: unknown RESTRICT", gaps["issues"])
            self.assertNotIn("restrict", evidence["owners"][owner])
            self.assertFalse(evidence["owners"][owner]["redistributable"])
        self.assertNotIn("RESTRICT", read(out / "recipes.json")[0]["effective"])
        self.assertNotIn("RESTRICT", read(out / "base-recipes.json")[0]["flags"])
        for key in ("A", "USE"):
            self.assertIn(f"no captured {key}", "\n".join(gaps["warnings"]))

    def test_empty_installed_restrict_still_needs_attribution(self):
        self.add(TARGET, shared=True)
        data = read(self.installed)
        data["packages"][0]["RESTRICT"] = ""
        write(self.installed, data)
        self.scan()
        self.cli(1)
        out = self.args.out
        gaps = read(out / "gaps.json")
        self.assertEqual(gaps["unknown_restrict"], [])
        self.assertIn(f"{LIBC}: missing upstream attribution", gaps["issues"])
        self.assertEqual(read(out / "base-recipes.json")[0]["flags"]["RESTRICT"], "")
        self.assertEqual(read(out / "evidence.json")["owners"][LIBC]["restrict"], "")

    def test_source_tampering_and_copied_record_leave_no_output(self):
        self.scan()
        copy = self.args.work = self.root / "copy"
        shutil.copytree(self.work, copy)
        info = self.source["owners"][TARGET]
        for name in ("evidence.json", "sources/" + info["upstream"][0]["path"],
                     "sources/" + info["texts"]["GPL-2"]["path"]):
            path = copy / name
            original = path.read_bytes()
            path.write_bytes(original + b" ")
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "SHA-256"):
                binding.stage(self.args)
            self.assertFalse(self.args.out.exists())
            path.write_bytes(original)
        self.link.with_name("copy.json").write_bytes(self.link.read_bytes())
        self.cli(2)
        self.assertFalse(self.args.out.exists())

    @unittest.skipUnless(os.getenv("BIND_W30_2_GNU"), "requires Linux bubblewrap and GNU tools")
    def test_gnu_capture(self):
        # Feed the real recorder and collector a tiny test-authored object.
        # The Gentoo path below runs system ld.bfd. No package build or replay.
        corpus = self.root / "corpus"
        corpus.mkdir()
        subprocess.run(["gcc", "-O0", "-g", "-fPIC", "-x", "c", "-c", "-o", corpus / "one.o", "-"],
                       input=b"int fixture(void) { return 7; }\n", check=True)
        subprocess.run([
            "bwrap", "--unshare-all", "--die-with-parent", "--clearenv",
            "--setenv", "PATH", "/system/bin", "--ro-bind", "/usr", "/system",
            "--symlink", "system/bin", "/bin", "--symlink", "system/lib", "/lib",
            "--symlink", "system/lib64", "/lib64", "--dev", "/dev", "--tmpfs", "/tmp",
            "--ro-bind", DEBUG.parent / "ld-capture.py", "/usr/lib/corpus/ld-capture",
            "--symlink", "/usr/lib/corpus/ld-capture", "/ld",
            "--symlink", "/system/bin/ld.bfd", "/usr/x86_64-pc-linux-gnu/binutils-bin/2.47/ld.bfd",
            "--ro-bind", DEBUG.parent / "collect.py", "/collect.py",
            "--bind", corpus, "/corpus", "bash", "-ec", """
                mkdir -p /etc/corpus /corpus/records/links "/var/tmp/portage/$1/work"
                echo bfd >/etc/corpus/mode
                cd "/var/tmp/portage/$1/work"
                cp /corpus/one.o .
                echo ./one.o >list
                python3 -B /ld -shared -o conftest ./one.o
                python3 -B /ld -shared -o fixture.so @./list
                mv /corpus/records/links /corpus/records/links-bfd
                python3 -B /collect.py "$1" >/corpus/records/installed.json
                cp fixture.so /corpus/
            """, "bash", TARGET,
        ], check=True)
        # Retain fixture compile flags and replace the hand-written records.
        (self.folder / "records").rename(self.root / "handwritten")
        (corpus / "records").rename(self.folder / "records")
        draft = self.scan()
        excluded, = draft["packages"][TARGET]["excluded"].values()
        self.assertEqual(excluded["reason"], "configure probe")
        row, = self.rows
        self.cli(0)
        evidence = read(self.args.out / "evidence.json")
        case = evidence["packages"][TARGET]["approved"][row[2]]
        self.assertEqual(case["input_owners"], {"./one.o": TARGET, "./list": TARGET})
        self.assertEqual(case["response_files"], ["./list"])
        self.assertEqual(case["output_sha256"], sha((corpus / "fixture.so").read_bytes()))

    @unittest.skipUnless(os.getenv("BIND_W30_2_PUBLIC"), "requires pinned public indexes")
    def test_source_configurations(self):
        import validate

        root = Path(os.environ["BIND_W30_2_PUBLIC"])
        fields = ("cpv", "file", "size", "sha256", "license")
        rows = validate.release_rows(root / "sources.parquet", "src/sources.parquet", fields)
        self.assertCountEqual([r for r in rows if r["cpv"] in TARGETS],
                              [{k: t[k] for k in fields} for t in TARGETS.values()])
        fields = ("cpv", "use", "ebuild", "ebuild_sha256", "files")
        name = "configurations.parquet"
        configs = {c: [] for c in TARGETS}
        for row in validate.release_rows(root / name, "src/" + name, fields):
            cpv = row["cpv"]
            if cpv in configs:
                archive = self.source["archives"][cpv]
                self.assertEqual(row["files"], [archive["path"]])
                self.assertEqual(archive["gentoo"][row["ebuild"]], row["ebuild_sha256"])
                configs[cpv].append(sorted(row["use"].split()))
        for cpv in TARGETS:
            self.assertCountEqual(configs[cpv], binding.configurations(cpv))

    @unittest.skipUnless(os.getenv("BIND_W30_2_PUBLIC"), "requires public pilot and indexes")
    def test_pilot_and_reviewer_clis(self):
        import validate

        root = Path(os.environ["BIND_W30_2_PUBLIC"])
        part, objects = root / "part-01", root / "objects.parquet"
        counts = validate.validate(part, wave.PART_SUM, root / "sources.parquet", objects)
        self.assertEqual(counts, dict(packages=2, cases=2, objects=20, direct=2))
        for token in ("GPL-2", "GPL-3", "LGPL-2.1", "LGPL-3"):
            text = self.work / "sources/wave30part2/gentoo/licenses" / token
            self.assertEqual(text.read_bytes(), (part / f"notices/{token}.txt").read_bytes())
        pilot = validate.table(part, "invocations")
        self.assertEqual({r["cpv"] for r in pilot},
                         {"app-admin/fetchlog-1.6", "app-admin/genromfs-0.5.7"})
        for row in pilot:
            self.assertNotIn(row["cpv"], TARGETS)
            row["env"] = parse(row["env"])
            self.assertEqual(row["case_id"], review_owners.dataset.case_id(row))
            self.assertEqual(row["output"], binding.output_path(row["args"]))

        # Exercise the pilot's actual shared path spellings, sizes, digests
        # and installed flags on a synthetic target link. Keep pilot IDs separate.
        base = {r["cpv"]: r["flags"] for r in read(part / "base-recipes.json")}
        installed = dict(target=TARGET, packages=[dict(cpv=c, **v) for c, v in base.items()],
                         input_owners={})
        record = read(self.link)
        for item in pilot[0]["inputs"]:
            if item["owner"] not in base:
                continue
            inp = {k: item[k] for k in ("path", "sha256", "size")}
            if item["real_path"]:
                inp["real"] = item["real_path"]
            if not item["path"].startswith("/etc/ld.so.conf"):
                installed["input_owners"][inp.get("real", inp["path"])] = item["owner"]
            record["inputs"].append(inp)
        write(self.installed, installed)
        write(self.link, record)
        args = self.args
        subprocess.run([sys.executable, "-B", DEBUG / "review_owners.py",
                        "--captures", args.captures, "--cpv", TARGET,
                        "--release-objects", objects, "--out", args.draft], check=True)
        draft = read(args.draft)
        self.assertTrue(draft["release_matches"])
        self.candidates(draft)
        self.cli(1)
        report = read(args.out / "gaps.json")
        self.assertEqual(report["shared_owners"], sorted(base))
        self.assertEqual(report["unknown_restrict"], sorted(base))
        self.assertIn("verify generator", "\n".join(report["warnings"]))
        self.assertEqual(sum(map(len, report["uncovered"].values())), len(record["inputs"]) - 1)
        repeat = subprocess.run([
            sys.executable, "-B", DEBUG / "review_notices.py", "--captures", args.captures,
            "--recipes", args.out / "recipes.json", "--base-recipes", args.out / "base-recipes.json",
            "--sources", self.work / "sources", "--evidence", args.out / "evidence.json",
            "--out", self.root / "repeat",
        ], capture_output=True)
        self.assertEqual(repeat.returncode, 1, repeat.stderr)
        for key in ("files", "issues", "uncovered", "owners", "review_required"):
            self.assertEqual(parse(repeat.stdout)[key], report[key])


if __name__ == "__main__":
    unittest.main()
