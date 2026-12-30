"""Offline capture fixtures and optional pinned public checks. See binding.md."""

import argparse
from copy import deepcopy
import csv
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

DEBUG = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(DEBUG))
from pilot.wave35part07 import bind_captures as binder, extract
import review_owners
from review_owners import parse, sha

CACHE = os.getenv("BIND_W35_07_CACHE")
LCDF = "app-text/lcdf-typetools-2.110"
QGIT = "dev-vcs/qgit-2.13"
AUDACIOUS = "media-plugins/audacious-plugins-4.6.2"
YAROCK = "media-sound/yarock-1.5.1-r1"
OTHER = "app-admin/fetchlog-1.6"
SHARED = "sys-libs/glibc-2.43-r7"


def write(path, obj):
    path.write_bytes((json.dumps(obj, sort_keys=True) + "\n").encode())


def read(path):
    return parse(path.read_bytes())


class Batch(unittest.TestCase):
    """Small temporary ld-capture.py and collect.py layouts, without a build."""

    def setUp(self):
        self.root = root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.args = argparse.Namespace(
            captures=root / "recaptured", draft=root / "draft.json", candidates=root / "candidates.csv",
            work=root / "work", out=root / "bound",
        )
        self.link = self.add(YAROCK)
        self.installed = self.link.parents[1] / "installed.json"
        self.effective = self.link.parents[2] / "effective.json"

    def add(self, cpv, name="one", shared=False):
        root = self.args.captures / cpv.replace("/", "__")
        links = root / "records/links-bfd"
        links.mkdir(parents=True, exist_ok=True)
        if not (root / "effective.json").exists():
            license = extract.TARGETS.get(cpv, {"license": "GPL-2+"})["license"]
            write(root / "effective.json", dict(LICENSE=license, RESTRICT="", CFLAGS="-O0 -g"))
            write(root / "records/installed.json", dict(
                target=cpv, packages=[dict(cpv=SHARED, LICENSE="LGPL-2.1+")],
                input_owners={"/usr/lib64/libc.so.6": SHARED}, target_elf=[],
            ))
            (root / "status").write_bytes(b"0\n")
        inputs = [dict(path="./local.o", size=4, sha256="a" * 64)]
        if shared:
            inputs.append(dict(path="/lib64/libc.so.6", real="/usr/lib64/libc.so.6",
                               size=6, sha256="b" * 64))
        output = f"bin/{name},out"
        category, pf = cpv.split("/")
        path = links / (name + ".json")
        write(path, dict(
            argv0="ld", args=["-o", output, "./local.o", "@./args"], output=output,
            cwd=f"/var/tmp/portage/{cpv}/work", mode="bfd", flavor="bfd", depfile=True, exit=0,
            env=dict(CATEGORY=category, PF=pf, EBUILD_PHASE="compile"),
            output_kind="dyn", output_size=42, output_sha256="f" * 64, inputs=inputs,
            response_files=[dict(path="./args", size=7, sha256="c" * 64)],
        ))
        return path

    def csv(self, rows, header=("cpv", "case_id", "capture_sha256", "record", "output")):
        with self.args.candidates.open("w", encoding="utf-8", newline="") as stream:
            csv.writer(stream).writerows([header, *rows])

    def select(self, draft):
        self.rows = [[cpv, case["case_id"], digest, case["record"], case["output"]]
                     for cpv, pkg in draft["packages"].items()
                     for digest, case in pkg["candidates"].items()]
        self.csv(self.rows)

    def scan(self, *cpvs):
        draft, inventory = review_owners.scan(self.args.captures, cpvs or [YAROCK])
        draft["release_matches"] = []
        draft["snapshot"] = sha(json.dumps([draft, inventory], sort_keys=True).encode())
        write(self.args.draft, draft)
        self.select(draft)
        return draft

    def reject(self, reason):
        with self.assertRaisesRegex(ValueError, reason):
            binder.stage(self.args)
        self.assertFalse(os.path.lexists(self.args.out))

    def cli(self, expected):
        cmd = [sys.executable, "-B", binder.__file__]
        for name, value in vars(self.args).items():
            cmd.extend(["--" + name, value])
        proc = subprocess.run(cmd, capture_output=True, text=True, umask=0)
        self.assertEqual(proc.returncode, expected, proc.stderr)
        self.assertNotIn("Traceback", proc.stderr)
        self.assertEqual(proc.stdout, "")
        if expected == 1:
            self.assertIn("gaps.json", proc.stderr)


class Fixtures(Batch):
    def setUp(self):
        super().setUp()
        # Substitute tiny source files only for these unit tests. Pinned below
        # runs the committed extractor and CLI with the original hashes.
        work = self.args.work
        (work / "sources").mkdir(parents=True)
        owners, members = {}, {}
        for cpv in (YAROCK, QGIT):
            spec = extract.TARGETS[cpv]
            token = spec["license"]
            path = work / "sources" / token
            path.write_bytes(token.encode())
            ref = dict(path=token, sha256=sha(path.read_bytes()))
            owners[cpv] = dict(license=token, upstream=[ref], texts={token: ref})
            archives = {n: dict(sha256=a["sha256"], size=a["size"], url="fixture",
                                unselected=["example.cpp"], no_terms=[], no_credit=[])
                        for n, a in spec["archives"].items()}
            members[cpv] = dict(license=token, archives=archives, pins={},
                                configurations=[dict(files=list(archives), use="amd64")])
        write(work / "owners.json", dict(owners=owners, packages={}))
        write(work / "members.json", members)
        pins = {name: sha((work / name).read_bytes()) for name in binder.EXTRACTOR}
        self.enterContext(patch.dict(binder.EXTRACTOR, pins))

    def test_exact_csv_and_identity(self):
        self.scan()
        row, = self.rows
        self.assertEqual(row[4], "bin/one,out")
        self.csv([row], binder.HEADER[::-1])
        self.reject("expected")
        for rows in [[], [row[:-1]], [row + ["extra"]], [row, row]]:
            with self.subTest(rows=rows):
                self.csv(rows)
                self.reject("no wave|incomplete|duplicate")
        for index, value in [
            (0, YAROCK.removesuffix("-r1")), (0, "media-sound/yarock"),
            (1, "F" * 24), (1, "0" * 24), (2, "1" * 64), (2, "2" * 63),
            (3, "../one.json"), (3, "dir\\one.json"), (4, "one,out"), (4, "./bin/one,out"),
        ]:
            with self.subTest(field=index, value=value):
                changed = row.copy()
                changed[index] = value
                self.csv([changed])
                self.reject("no wave|invalid|mismatch")
        self.link.rename(self.link.with_name("two.json"))
        self.csv([[*row[:3], "two.json", row[4]]])
        self.reject("edited candidate")

    def test_repeated_case_id_different_capture_bytes(self):
        write(self.link.with_name("two.json"), dict(read(self.link), seconds=3.0))
        self.scan()
        first, second = self.rows
        self.assertEqual(first[1], second[1])
        self.assertNotEqual(first[2], second[2])
        self.reject("duplicate selection")
        self.csv([second])
        self.assertEqual(binder.stage(self.args), 0)
        selected = read(self.args.out / "evidence.json")["packages"][YAROCK]["approved"]
        self.assertEqual(list(selected), [second[2]])
        self.assertEqual(selected[second[2]]["record"], "two.json")

    def test_original_bytes_and_snapshot(self):
        draft = self.scan()
        for path in (self.link, self.installed, self.effective):
            data = path.read_bytes()
            with self.subTest(path=path):
                path.write_bytes(data + b" ")
                self.reject("SHA-256 mismatch")
            path.write_bytes(data)
        write(self.args.draft, dict(draft, snapshot="0" * 64))
        self.reject("snapshot")
        write(self.args.draft, draft)
        self.link.write_bytes(b'{"exit": 1,' + self.link.read_bytes()[1:])
        self.rows[0][2] = sha(self.link.read_bytes())
        self.csv(self.rows)
        self.reject("duplicate key")

    def test_mixed_draft_rechecks_each_selected_field(self):
        other = self.add(OTHER)
        draft = self.scan(YAROCK, OTHER)
        other.parents[2].rename(self.root / "not-local")
        digest = sha(self.link.read_bytes())
        for section, fields in [
            ("case", dict(owners_reviewed=True)), ("case", dict(role="test")),
            ("case", dict(input_owners={"./args": SHARED, "./local.o": YAROCK})),
            ("case", dict(inputs={"./local.o": "a" * 64})), ("case", dict(evidence={})),
            ("package", dict(approved={digest: {}})), ("package", dict(cp="media-sound/other")),
            ("owner", dict(observations={})), ("owner", dict(redistributable=True)),
            ("owner", dict(missing_restrict={YAROCK: ""})),
        ]:
            with self.subTest(section=section, fields=fields):
                changed = deepcopy(draft)
                package = changed["packages"][YAROCK]
                row = {"case": package["candidates"][digest], "package": package,
                       "owner": changed["owners"][YAROCK]}[section]
                row.update(fields)
                write(self.args.draft, changed)
                self.reject("candidate|ownership draft|terms|unreviewed|edited")
        write(self.args.draft, draft)
        self.assertEqual(binder.stage(self.args), 0)
        gaps = read(self.args.out / "gaps.json")
        self.assertFalse(gaps["snapshot_checked"])
        self.assertEqual(gaps["outside_part_rows"], 1)
        self.assertIn("Global snapshot", " ".join(gaps["warnings"]))
        self.assertEqual(list(gaps["owners"]), [YAROCK])

    def test_probes_and_incomplete_gnu_links(self):
        good = read(self.link)
        for changes in [
            dict(output="conftest"), dict(output="cmTC_A1B"), dict(output="a.out"),
            dict(output="meson-private/check"), dict(output="/dev/./null"),
            dict(cwd=good["cwd"] + "/CMakeFiles/CMakeScratch/try", output="/build/tool"),
            dict(env={"EBUILD_PHASE": "configure"}), dict(role="configure-probe"),
            dict(flavor="lld"), dict(mode="test-bfd"), dict(exit=1), dict(exit=False),
            dict(depfile=False), dict(output_kind="rel"), dict(output_size=True),
            dict(output_sha256="bad"), dict(output_error="missing"),
        ]:
            with self.subTest(changes=changes):
                record = {**good, **changes}
                record["args"] = ["-o", record["output"], "./local.o", "@./args"]
                write(self.link, record)
                self.scan()
                # Even an excluded record named explicitly in the CSV must fail.
                self.csv([[YAROCK, review_owners.dataset.case_id(record), sha(self.link.read_bytes()),
                           self.link.name, record["output"]]])
                self.reject("probe|GNU ld|link|relocatable|output")

    def test_fresh_draft_cannot_mask_inconsistent_records(self):
        good = read(self.link)
        item, = good["inputs"]
        rsp, = good["response_files"]
        for changes in [
            dict(cpv=QGIT), dict(cp="media-sound/other"), dict(env={"PF": "yarock-1.5.1"}),
            dict(cwd=good["cwd"].replace("-r1", "-r10")), dict(case_id="1" * 24),
            dict(record="renamed.json"), dict(capture_sha256="1" * 64),
            dict(args=["-o", "wrong", "@./args"]), dict(response_files=[]),
            dict(args=["-o", good["output"], "@other", "@./args"],
                 response_files=[rsp, dict(rsp, path="other")]),
            dict(inputs=[dict(item, size=True)]), dict(inputs=[item, item]),
            dict(inputs=[item, dict(item, path="local.o", sha256="d" * 64)]),
            dict(inputs=[dict(item, path=good["output"])]),
            dict(inputs=[dict(item, path="/tmp/unowned.o")]),
            dict(inputs=[dict(item, owner=SHARED)]), dict(response_files=[dict(rsp, owner=SHARED)]),
            dict(input_owners={"./local.o": SHARED}),
        ]:
            with self.subTest(changes=changes):
                write(self.link, {**good, **changes})
                self.scan()
                self.reject("identity|CPV|output|response|input|owner|duplicate")

    def test_metadata_and_restrictions(self):
        good = read(self.effective)
        for changes in [
            dict(CPV=QGIT), dict(LICENSE="MIT"), dict(RESTRICT=None), dict(RESTRICT=" "),
            dict(A="wrong.tar.gz"), dict(USE="amd64 unexpected"),
            *[dict(RESTRICT=f"test? ( {word} )") for word in ("bindist", "mirror", "fetch")],
        ]:
            with self.subTest(changes=changes):
                write(self.effective, {**good, **changes})
                self.scan()
                self.reject("identity|LICENSE|RESTRICT|source")
        write(self.effective, good)
        installed = read(self.installed)
        for old in [dict(LICENSE="MIT"), dict(LICENSE="GPL-3", RESTRICT="test"),
                    dict(LICENSE="GPL-3", RESTRICT="fetch")]:
            with self.subTest(old=old):
                write(self.installed, dict(installed, packages=[dict(cpv=YAROCK, **old)]))
                self.scan()
                self.reject("conflicting installed")
        write(self.installed, installed)
        self.scan()
        (self.effective.parent / "status").write_bytes(b"1")
        self.reject("failed build")

    def test_installed_identity_even_with_matching_digest(self):
        self.add(YAROCK, shared=True)
        draft = self.scan()
        original = read(self.installed)
        for changes, reason in [
            (dict(target=QGIT), "installed metadata"),
            (dict(PF="yarock-1.5.1"), "identity"),
            (dict(packages=original["packages"] * 2), "duplicate key"),
            (dict(input_owners={}), "stale or edited candidate"),
        ]:
            with self.subTest(changes=changes):
                write(self.installed, {**original, **changes})
                draft["packages"][YAROCK]["installed_sha256"] = sha(self.installed.read_bytes())
                write(self.args.draft, draft)
                self.reject(reason)

    def test_known_nonblocking_restriction_and_missing_status(self):
        self.effective.with_name("status").unlink()
        write(self.effective, dict(read(self.effective), RESTRICT="test"))
        self.scan()
        self.assertEqual(binder.stage(self.args), 0)
        result = read(self.args.out / "gaps.json")
        self.assertEqual(result["unknown_restrict"], {})
        self.assertIn(f"{YAROCK}: no build status", result["warnings"])
        self.assertIn(f"{YAROCK}: RESTRICT test", result["warnings"])
        self.assertEqual(read(self.args.out / "evidence.json")["owners"][YAROCK]["restrict"], "test")

    def test_missing_compile_restrict_never_borrows_installed_empty(self):
        write(self.effective, {"LICENSE": "GPL-3"})
        installed = read(self.installed)
        installed["packages"].append(dict(cpv=YAROCK, LICENSE="GPL-3", RESTRICT=""))
        write(self.installed, installed)
        self.scan()
        self.assertEqual(binder.stage(self.args), 1)
        out = self.args.out
        self.assertNotIn("RESTRICT", read(out / "recipes.json")[0]["effective"])
        self.assertNotIn("restrict", read(out / "evidence.json")["owners"][YAROCK])
        gaps = read(out / "gaps.json")
        self.assertEqual(gaps["unknown_restrict"], {YAROCK: [YAROCK]})
        self.assertEqual(gaps["issues"], [f"{YAROCK}: unknown RESTRICT"])
        self.assertEqual([s[2:] for s in gaps["uncovered"][YAROCK]],
                         [["inputs", "./local.o"], ["response_files", "./args"]])
        for field in ("A", "USE"):
            self.assertIn("no captured " + field, " ".join(gaps["warnings"]))

    def test_shared_terms_across_targets(self):
        self.add(YAROCK, shared=True)
        other = self.add(QGIT, shared=True).parents[1] / "installed.json"
        installed = read(other)
        installed["packages"][0]["RESTRICT"] = ""
        write(other, installed)
        original = read(self.installed)
        for value in ["test", "mirror"]:
            with self.subTest(value=value):
                changed = deepcopy(original)
                changed["packages"][0]["RESTRICT"] = value
                write(self.installed, changed)
                self.scan(YAROCK, QGIT)
                self.reject("conflicting installed RESTRICT|blocked RESTRICT")
        write(self.installed, original)
        self.scan(YAROCK, QGIT)
        self.assertEqual(binder.stage(self.args), 1)
        gaps = read(self.args.out / "gaps.json")
        self.assertEqual(gaps["unknown_restrict"], {SHARED: [YAROCK]})
        self.assertEqual({p[0] for p in gaps["uncovered"][SHARED]}, {QGIT, YAROCK})
        self.assertEqual(gaps["shared_owners"], [SHARED])
        self.assertIn(f"{SHARED}: missing upstream attribution", gaps["issues"])
        self.assertNotIn("RESTRICT", read(self.args.out / "base-recipes.json")[0]["flags"])
        info = read(self.args.out / "evidence.json")
        self.assertNotIn("restrict", info["owners"][SHARED])
        self.assertEqual(info["packages"][QGIT]["observations"][SHARED]["restrict"], "")

    def test_shared_response_and_ambiguous_owner(self):
        path = "/etc/tool.rsp"
        record = read(self.link)
        record["args"] = ["@" + path]
        record["response_files"][0].update(path=path, real="/etc/other.rsp")
        write(self.link, record)
        data = read(self.installed)
        data["packages"][0]["RESTRICT"] = ""
        data["input_owners"].update({path: SHARED, "/etc/other.rsp": YAROCK})
        write(self.installed, data)
        self.scan()
        self.reject("unresolved")
        del data["input_owners"]["/etc/other.rsp"]
        write(self.installed, data)
        self.scan()
        self.assertEqual(binder.stage(self.args), 1)
        gaps = read(self.args.out / "gaps.json")
        self.assertEqual(gaps["unknown_restrict"], {})
        self.assertEqual(gaps["uncovered"][SHARED],
                         [[YAROCK, self.rows[0][2], "response_files", path]])

    def test_siblings_and_destination(self):
        self.scan()
        sibling = self.link.with_name("duplicate.json")
        sibling.symlink_to(self.link)
        self.reject("unsafe")
        sibling.unlink()
        sibling.write_bytes(self.link.read_bytes())
        self.reject("duplicate record")
        self.args.out.symlink_to(self.root / "missing")
        with self.assertRaisesRegex(ValueError, "must be new"):
            binder.stage(self.args)
        self.assertTrue(self.args.out.is_symlink())


class Pinned(Batch):
    @classmethod
    def setUpClass(cls):
        if not CACHE:
            raise unittest.SkipTest("pass the populated extract.py cache for pinned tests")
        cls.work = Path(cls.enterClassContext(tempfile.TemporaryDirectory())) / "extracted"
        with (patch("sources.urlopen", side_effect=AssertionError),
              patch("subprocess.check_output", side_effect=AssertionError)):
            cls.owners = extract.prepare(Path(CACHE), cls.work)["owners"]
        cls.members = read(cls.work / "members.json")

    def setUp(self):
        super().setUp()
        self.args.work = self.work

    def test_four_targets_and_seven_configurations(self):
        all_cpvs = {LCDF, QGIT, AUDACIOUS, YAROCK}
        self.assertEqual(self.owners.keys(), all_cpvs)
        links = {cpv: self.add(cpv) for cpv in all_cpvs}
        direct = read(self.link)
        direct.pop("response_files")
        direct["args"] = ["--output=" + direct["output"], "./local.o"]
        write(self.link, direct)
        write(self.link.with_name("probe.json"), dict(direct, output="conftest"))
        self.add(QGIT, name="unselected", shared=True)
        seen = set()
        for variant in (0, -1):
            self.args.out = out = self.root / f"bound-{variant}"
            for cpv, path in links.items():
                cfg = self.members[cpv]["configurations"][variant]
                seen.add((cpv, cfg["use"]))
                files = " ".join(Path(f).name for f in reversed(cfg["files"]))
                write(path.parents[2] / "effective.json", dict(
                    LICENSE=self.owners[cpv]["license"], A=files, RESTRICT="",
                    USE=" ".join(reversed(cfg["use"].split())), CFLAGS="-O0 -g -pipe",
                ))
            draft = self.scan(*all_cpvs)
            self.csv([row for row in self.rows if row[3] != "unselected.json"])
            self.cli(0)
            evidence = read(out / "evidence.json")
            gaps = read(out / "gaps.json")
            self.assertEqual(evidence["snapshot"], draft["snapshot"])
            self.assertEqual(evidence["draft_sha256"], sha(self.args.draft.read_bytes()))
            self.assertEqual(evidence["candidates_sha256"], sha(self.args.candidates.read_bytes()))
            for name, digest in binder.EXTRACTOR.items():
                self.assertEqual(sha((self.work / name).read_bytes()), digest)
            self.assertEqual(evidence["extractor_sha256"], binder.EXTRACTOR)
            self.assertTrue(gaps["snapshot_checked"] and gaps["review_required"])
            self.assertTrue(evidence["review_required"])
            self.assertEqual(gaps["issues"], [])
            self.assertEqual(gaps["unselected_targets"], [])
            self.assertEqual(evidence["owners"].keys(), all_cpvs)
            self.assertEqual(read(out / "base-recipes.json"), [])
            self.assertEqual(len(gaps["files"]), 20)
            for path, digest in gaps["files"].items():
                self.assertEqual(sha((out / "notice-stage" / path).read_bytes()), digest)
            for cpv, path in links.items():
                package = evidence["packages"][cpv]
                original = self.members[cpv]
                self.assertEqual(package["configurations"], [original["configurations"][variant]])
                self.assertEqual(package["archives"].keys(), original["archives"].keys())
                for key in ("installed_sha256", "effective_sha256"):
                    self.assertEqual(package[key], draft["packages"][cpv][key])
                (digest, case), = package["approved"].items()
                self.assertEqual(digest, sha(path.read_bytes()))
                self.assertEqual(case["case_id"], review_owners.dataset.case_id(read(path)))
                self.assertEqual(case["input_owners"]["./local.o"], cpv)
                self.assertNotIn("role", case)
                if cpv != YAROCK:
                    self.assertEqual(case["response_files"], ["./args"])
                    self.assertEqual(case["inputs"]["./args"], "c" * 64)
                self.assertEqual(evidence["owners"][cpv],
                                 dict(self.owners[cpv], restrict="", redistributable=False))
                self.assertIs(gaps["owners"][cpv]["redistributable"], False)
            queues = [a for cpv in gaps["source_gaps"].values() for a in cpv.values()]
            self.assertEqual([sum(len(a[key]) for a in queues)
                              for key in ("unselected", "no_terms", "no_credit")], [171, 85, 16])
            self.assertEqual(out.stat().st_mode & 0o777, 0o700)
            for path in out.rglob("*"):
                self.assertEqual(path.stat().st_mode & 0o077, 0)
        self.assertEqual(len(seen), 7)
        self.cli(2)
        self.assertEqual(read(self.args.out / "gaps.json"), gaps)

    def test_audacious_requires_exact_archive_set_and_use(self):
        path = self.add(AUDACIOUS).parents[2] / "effective.json"
        good = read(path)
        first, ice = [Path(f).name for f in self.members[AUDACIOUS]["archives"]]
        for flags in [dict(A=first), dict(A=ice), dict(A=f"{first} {ice} {ice}"),
                      dict(A=f"{first} {ice} extra"), dict(USE="alsa mp3")]:
            with self.subTest(flags=flags):
                write(path, {**good, **flags})
                self.scan(AUDACIOUS)
                self.reject("source A|source USE")

    def test_extractor_indices_and_original_notice_bytes(self):
        self.scan()
        work = self.args.work = self.root / "copy"
        shutil.copytree(self.work, work)
        owner = self.owners[YAROCK]
        for name in ["owners.json", "members.json", "sources/" + owner["upstream"][0]["path"],
                     "sources/" + owner["texts"]["GPL-3"]["path"]]:
            with self.subTest(name=name):
                path = work / name
                data = path.read_bytes()
                path.write_bytes(data + b"\n")
                self.reject("SHA-256 mismatch")
                path.write_bytes(data)
        name = "sources/" + owner["upstream"][0]["path"]
        path = work / name
        path.unlink()
        path.symlink_to(self.work / name)
        self.cli(2)
        self.assertFalse(self.args.out.exists())

    @unittest.skipUnless(os.getenv("BIND_W35_07_PART"), "requires complete public pilot")
    def test_pilot_and_shared_inputs(self):
        import sources
        import validate

        part = Path(os.environ["BIND_W35_07_PART"])
        index = Path(CACHE) / sources.REV / "sources.parquet"
        self.assertEqual(validate.validate(part, extract.PART_SUM, index),
                         dict(packages=2, cases=2, objects=20, direct=2))
        public = validate.table(part, "invocations")
        targets = {r["cpv"] for r in public}
        self.assertEqual(targets, {OTHER, "app-admin/genromfs-0.5.7"})
        self.assertTrue(targets.isdisjoint(self.owners))
        for row in public:
            row["env"] = parse(row["env"])
            self.assertEqual(review_owners.dataset.case_id(row), row["case_id"])
        for token in ("BSD", "GPL-2", "GPL-3", "ISC", "LGPL-2.1", "LGPL-3"):
            path = self.work / "sources/wave35part07/gentoo/licenses" / token
            self.assertEqual(path.read_bytes(), (part / f"notices/{token}.txt").read_bytes())

        # Exercise public base paths with our synthetic target. No pilot target
        # input, output or case ID is used as a wave35part07 record.
        base = {r["cpv"]: r["flags"] for r in read(part / "base-recipes.json")}
        self.assertEqual(len(base), 4)
        self.assertTrue(all("RESTRICT" not in flags for flags in base.values()))
        record = read(self.link)
        owners = {}
        for item in public[0]["inputs"]:
            if item["owner"] not in base:
                continue
            raw = {k: item[k] for k in ("path", "sha256", "size")}
            if item["real_path"]:
                raw["real"] = item["real_path"]
            if not raw["path"].startswith("/etc/"):  # generated config files
                owners[raw.get("real", raw["path"])] = item["owner"]
            record["inputs"].append(raw)
        write(self.link, record)
        write(self.installed, dict(target=YAROCK, input_owners=owners,
                                   packages=[dict(cpv=c, **flags) for c, flags in base.items()]))
        self.scan()
        self.cli(1)
        result = read(self.args.out / "gaps.json")
        self.assertEqual(result["unknown_restrict"], {c: [YAROCK] for c in base})
        self.assertEqual(result["shared_owners"], sorted(base))
        self.assertEqual(sum(map(len, result["uncovered"].values())), 18)
        self.assertEqual(sum("verify generator" in w for w in result["warnings"]), 2)
        self.assertTrue(all("RESTRICT" not in r["flags"]
                            for r in read(self.args.out / "base-recipes.json")))

    @unittest.skipUnless(os.getenv("BIND_W35_07_OBJECTS"), "requires release objects.parquet")
    def test_reviewer_clis(self):
        import validate

        index = Path(os.environ["BIND_W35_07_OBJECTS"])
        self.assertEqual(validate.file_hash(index), validate.PINS["release_files"]["objects.parquet"])
        self.add(YAROCK, shared=True)
        a = self.args
        subprocess.run([sys.executable, "-B", DEBUG / "review_owners.py", "--captures", a.captures,
                        "--cpv", YAROCK, "--release-objects", index, "--out", a.draft], check=True)
        self.select(read(a.draft))
        self.cli(1)
        result = read(a.out / "gaps.json")
        self.assertEqual(result["uncovered"][SHARED],
                         [[YAROCK, self.rows[0][2], "inputs", "/lib64/libc.so.6"]])
        proc = subprocess.run([
            sys.executable, "-B", DEBUG / "review_notices.py", "--captures", a.captures,
            "--recipes", a.out / "recipes.json", "--base-recipes", a.out / "base-recipes.json",
            "--evidence", a.out / "evidence.json", "--sources", self.work / "sources",
            "--out", self.root / "repeat",
        ], capture_output=True)
        self.assertEqual(proc.returncode, 1, proc.stderr)
        repeat = parse(proc.stdout)
        for key in ("issues", "uncovered", "owners", "files", "review_required"):
            self.assertEqual(result[key], repeat[key])

if __name__ == "__main__":
    if len(sys.argv) > 1 and not sys.argv[1].startswith("-"):
        CACHE = sys.argv.pop(1)
    unittest.main()
