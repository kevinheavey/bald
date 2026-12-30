"""Offline binding tests. See binding.md for the verified public inputs."""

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

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from pilot.wave30part4 import bind_captures as binding
from pilot.wave30part4 import extract_wave30part4 as extract
import review_owners
from review_owners import parse, sha

TARGET = "app-admin/watchfolder-0.3.3-r2"
SECOND = "mail-filter/normalizemime-1.21"
OTHER = "app-admin/fetchlog-1.6"
SHARED = "sys-libs/glibc-2.43-r7"
CACHE = os.environ.get("NOTICES4_CACHE")
PUBLIC = os.environ.get("BIND_W30_4_PUBLIC")


def save(path, value):
    path.write_text(json.dumps(value, sort_keys=True) + "\n", encoding="utf-8")


def read(path):
    return parse(path.read_bytes())


class Fixtures(unittest.TestCase):
    """Synthetic ld-capture and collect files in the capture.sh directory layout."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = self.root = Path(tmp.name)
        self.args = argparse.Namespace(captures=root / "recaptured", draft=root / "draft.json",
                                       candidates=root / "candidates.csv", out=root / "bound")
        self.link = self.add(TARGET)
        self.installed = self.link.parents[1] / "installed.json"
        self.effective = self.link.parents[2] / "effective.json"

    def add(self, cpv, name="100-1", shared=False):
        target = binding.TARGETS.get(cpv, dict(license="GPL-2+", file="other.tgz"))
        root = self.args.captures / cpv.replace("/", "__")
        links = root / "records/links-bfd"
        links.mkdir(parents=True, exist_ok=True)
        if not (root / "effective.json").exists():
            (root / "status").write_text("0\n")
            save(root / "effective.json", dict(A=Path(target["file"]).name, USE="amd64",
                                              LICENSE=target["license"], RESTRICT=""))
            save(links.parent / "installed.json", dict(
                target=cpv, packages=[dict(cpv=SHARED, LICENSE="LGPL-2.1+")],
                target_elf=[], input_owners={"/usr/lib64/libc.so.6": SHARED},
            ))
        inputs = [dict(path="./local.o", sha256="a" * 64, size=32)]
        if shared:
            inputs.append(dict(path="/lib64/libc.so.6", real="/usr/lib64/libc.so.6",
                               sha256="b" * 64, size=64))
        path = links / (name + ".json")
        output = "build/" + name + ",out"
        save(path, dict(
            argv0="ld", args=["@./options", "-o", output, "./local.o"],
            cwd=f"/var/tmp/portage/{cpv}/work/src", flavor="bfd", mode="bfd",
            env=dict(CATEGORY=cpv.split("/")[0], PF=cpv.split("/")[1], EBUILD_PHASE="compile"),
            output=output, output_kind="dyn", output_size=81, output_sha256="f" * 64,
            depfile=True, exit=0, inputs=inputs,
            response_files=[dict(path="./options", size=3, sha256="c" * 64)],
        ))
        return path

    def csv(self, rows, header=binding.HEADER):
        with self.args.candidates.open("w", encoding="utf-8", newline="") as f:
            csv.writer(f).writerows([header, *rows])

    def scan(self, *targets):
        draft, inventory = review_owners.scan(self.args.captures, targets or [TARGET])
        draft["release_matches"] = []
        draft["snapshot"] = sha(json.dumps([draft, inventory], sort_keys=True).encode())
        save(self.args.draft, draft)
        self.rows = [[c, row["case_id"], d, row["record"], row["output"]]
                     for c, package in draft["packages"].items()
                     for d, row in package["candidates"].items()]
        self.csv(self.rows)
        return draft

    def selection(self):
        return binding.selection(self.args.candidates.read_bytes())[0]

    def verify(self):
        # Exercise capture checks without requiring any downloaded notice bytes.
        selected = self.selection()
        sources = {c: {"license": binding.TARGETS[c]["license"]} for c in selected}
        provenance = {c: {"inputs": {}} for c in selected}
        return binding.bind(self.args.captures, read(self.args.draft), selected, sources, provenance)


class CaptureChecks(Fixtures):
    def test_strict_csv(self):
        self.scan()
        row, = self.rows
        self.assertEqual(self.selection()[TARGET][self.link.name].output, "build/100-1,out")
        self.csv([row], binding.HEADER[::-1])
        with self.assertRaisesRegex(ValueError, "expected"):
            self.selection()
        for rows in ([], [row[:-1]], [row + ["extra"]], [row, row], [[OTHER] + row[1:]],
                     [[TARGET, "A" * 24, *row[2:]]], [[*row[:2], "0" * 63, *row[3:]]],
                     *[[[*row[:3], name, row[4]]] for name in
                       ("../x.json", "/x.json", "x\\y.json", "x", "x\n.json")]):
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                self.csv(rows)
                self.selection()

    def test_five_fields_and_unmodified_bytes(self):
        self.scan()
        self.verify()
        for index, value in enumerate([SECOND, "0" * 24, "d" * 64, "other.json", "./different"]):
            row = self.rows[0].copy()
            row[index] = value
            self.csv([row])
            with self.subTest(index=index), self.assertRaises((ValueError, KeyError, OSError)):
                self.verify()
        self.csv(self.rows)
        for path in (self.link, self.installed, self.effective):
            original = path.read_bytes()
            path.write_bytes(original + b" ")
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "SHA-256"):
                self.verify()
            path.write_bytes(original)

    def test_same_case_requires_one_exact_capture(self):
        second = self.link.with_name("different.json")
        save(second, dict(read(self.link), seconds=1.1))
        self.scan()
        a, b = self.rows
        self.assertEqual(a[1], b[1])
        self.assertNotEqual(a[2], b[2])
        with self.assertRaisesRegex(ValueError, "duplicate"):
            self.selection()
        self.csv([b])
        evidence = self.verify()[0]
        self.assertEqual(list(evidence["packages"][TARGET]["approved"]), [b[2]])

    def test_edited_draft_in_mixed_batch(self):
        other = self.add(OTHER)
        draft = self.scan(TARGET, OTHER)
        other.parents[2].rename(self.root / "unavailable")
        self.assertFalse(self.verify()[0]["snapshot_checked"])
        digest = sha(self.link.read_bytes())
        approved = deepcopy(draft)
        approved["packages"][TARGET]["approved"][digest] = {"role": "shipped"}
        save(self.args.draft, approved)
        with self.assertRaisesRegex(ValueError, "unreviewed"):
            self.verify()
        for field, value in [
            ("input_owners", {"./local.o": TARGET, "./options": SHARED}),
            ("inputs", {"./local.o": "a" * 64}), ("record", "renamed.json"),
            ("case_id", "d" * 24), ("owners_reviewed", True), ("role", "shipped"),
            ("evidence", {}), ("suggested_role", "test"),
        ]:
            edited = deepcopy(draft)
            edited["packages"][TARGET]["candidates"][digest][field] = value
            save(self.args.draft, edited)
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "candidate"):
                self.verify()
        for field, value in [
            ("observations", {TARGET: {}}), ("redistributable", True), ("notices", ["a"]),
            ("missing_restrict", {TARGET: ""}), ("restrictions_reviewed", True),
        ]:
            edited = deepcopy(draft)
            edited["owners"][TARGET][field] = value
            save(self.args.draft, edited)
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.verify()

    def test_ineligible_even_with_matching_hash_and_case(self):
        record = read(self.link)
        for changes in [
            dict(cpv=SECOND), dict(cp="app-admin/wrong"), dict(case_id="1" * 24),
            dict(cwd=f"/var/tmp/portage/{TARGET}0/work"), dict(env={"CATEGORY": "other"}),
            dict(env={"PF": "watchfolder-0.3.3"}), dict(env={"EBUILD_PHASE": "configure"}),
            dict(output="conftest"), dict(output="CMakeFiles/CMakeScratch/out"),
            dict(output="CMakeFiles/./CMakeTmp/out"), dict(output="/dev/./null"),
            dict(output="cmTC_AF08"), dict(output="/dev/null"), dict(role="configure-probe"),
            dict(mode="lld"), dict(flavor="lld"), dict(argv0="ld.lld"), dict(attempt="lld"),
            dict(exit=1), dict(exit=False),
            dict(output_kind="rel"), dict(output_error="error"), dict(depfile=False),
            dict(output_size=True), dict(output_sha256="invalid"), dict(response_files=[]),
            dict(args=["-o", "other", "@./options"]), dict(args=["@./options"] * 2),
            dict(inputs=record["inputs"] * 2), dict(inputs=[dict(record["inputs"][0], size=True)]),
            dict(inputs=[dict(record["inputs"][0], path="/tmp/unresolved.o")]),
            dict(inputs=[dict(record["inputs"][0], owner=SHARED)]),
            dict(response_files=[dict(record["response_files"][0], owner=SHARED)]),
            dict(input_owners={"./local.o": TARGET}),
            dict(inputs=[dict(record["inputs"][0], path=record["output"])]),
            dict(inputs=[dict(record["inputs"][0], real=record["cwd"] + "/./local.o")]),
            dict(inputs=[dict(record["inputs"][0], error="")]),
            dict(inputs=[*record["inputs"], dict(path="local.o", size=12, sha256="e" * 64)]),
        ]:
            raw = {**record, **changes}
            if "output" in changes:
                raw["args"] = ["@./options", "-o", raw["output"], "./local.o"]
            save(self.link, raw)
            self.scan()
            # Select even a record that scan() classified as excluded.
            self.csv([[TARGET, review_owners.dataset.case_id(raw), sha(self.link.read_bytes()),
                       self.link.name, raw["output"]]])
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                self.verify()

    def test_implicit_response_output_and_unselected_probe(self):
        raw = read(self.link)
        raw["args"] = ["@./options"]
        raw["output_build_id"] = "a" * 40
        save(self.link, raw)
        save(self.link.with_name("probe.json"), dict(raw, output="a.out"))
        elf = [{"output_build_id": raw["output_build_id"]}]
        save(self.installed, dict(read(self.installed), target_elf=elf))
        save(self.effective, dict(read(self.effective), RESTRICT="test"))
        draft = self.scan()
        case, = draft["packages"][TARGET]["candidates"].values()
        self.assertEqual(case["suggested_role"], "shipped")
        evidence, _, _, warnings = self.verify()
        bound, = evidence["packages"][TARGET]["approved"].values()
        self.assertNotIn("role", bound)
        self.assertEqual(evidence["owners"][TARGET]["restrict"], "test")
        self.assertTrue(any("response file expansion" in w for w in warnings))

    def test_effective_terms_and_build_status(self):
        flags = read(self.effective)
        for changes in [dict(cpv=SECOND), dict(LICENSE="MIT"), dict(A="wrong"), dict(A=""),
                        dict(RESTRICT=None), dict(USE=[]),
                        *[dict(RESTRICT=f"flag? ( {t} )") for t in ("fetch", "mirror", "bindist")]]:
            save(self.effective, {**flags, **changes})
            self.scan()
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                self.verify()
        save(self.effective, flags)
        draft = self.scan()
        save(self.args.draft, dict(draft, snapshot="d" * 64))
        with self.assertRaisesRegex(ValueError, "snapshot"):
            self.verify()
        save(self.args.draft, draft)
        (self.effective.parent / "status").write_text("1")
        with self.assertRaisesRegex(ValueError, "failed build"):
            self.verify()

    def test_wrong_installed_target_even_with_matching_digest(self):
        draft = self.scan()
        save(self.installed, dict(read(self.installed), target=SECOND))
        draft["packages"][TARGET]["installed_sha256"] = sha(self.installed.read_bytes())
        save(self.args.draft, draft)
        with self.assertRaisesRegex(ValueError, "installed target"):
            self.verify()

    def test_installed_inventory_and_shared_conflicts(self):
        self.add(TARGET, shared=True)
        inst = read(self.installed)
        for changes in [
            dict(packages=[dict(cpv=TARGET, LICENSE="MIT"), *inst["packages"]]),
            dict(packages=[dict(cpv=TARGET, LICENSE="GPL-2", RESTRICT="test"), *inst["packages"]]),
            dict(packages=[dict(cpv=SHARED, LICENSE="LGPL-2.1+", RESTRICT="mirror")]),
            dict(packages=[]), dict(input_owners={**inst["input_owners"], "/lib64/libc.so.6": TARGET}),
        ]:
            save(self.installed, {**inst, **changes})
            self.scan()
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                self.verify()
        save(self.installed, inst)
        other = self.add(SECOND, shared=True).parents[1] / "installed.json"
        changed = read(other)
        changed["packages"][0]["RESTRICT"] = ""
        save(other, changed)
        self.scan(TARGET, SECOND)
        with self.assertRaisesRegex(ValueError, "conflicting installed terms"):
            self.verify()

    def test_duplicate_json_and_unsafe_siblings(self):
        self.scan()
        self.link.with_name("unsafe.json").symlink_to(self.link)
        with self.assertRaisesRegex(ValueError, "unsafe"):
            self.verify()
        self.link.with_name("unsafe.json").unlink()
        self.link.write_bytes(b'{"exit":1,' + self.link.read_bytes()[1:])
        self.rows[0][2] = sha(self.link.read_bytes())
        self.csv(self.rows)
        with self.assertRaisesRegex(ValueError, "duplicate key"):
            self.verify()


@unittest.skipUnless(CACHE, "set NOTICES4_CACHE for offline extraction")
class Pinned(Fixtures):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name) / "work"
        extract.prepare(Path(CACHE), cls.work)
        cls.owners = read(cls.work / "owners.json")["owners"]
        cls.provenance = read(cls.work / "provenance.json")

    def setUp(self):
        super().setUp()
        self.args.work = self.work

    def cli(self, status):
        cmd = [sys.executable, "-B", binding.__file__]
        for key, value in vars(self.args).items():
            cmd.extend(["--" + key, str(value)])
        result = subprocess.run(cmd, text=True, capture_output=True)
        self.assertEqual(result.returncode, status, result.stderr)
        self.assertEqual(result.stdout, "")
        self.assertNotIn("Traceback", result.stderr)
        if status == 1:
            self.assertIn("gaps.json", result.stderr)

    def test_all_eleven(self):
        for cpv in self.owners:
            self.add(cpv)
        direct = read(self.link)
        del direct["response_files"]
        direct["args"] = ["--output=" + direct["output"], "./local.o"]
        save(self.link, direct)
        self.scan(*self.owners)
        self.cli(0)
        out = self.args.out
        self.assertEqual(out.stat().st_mode & 0o777, 0o700)
        self.assertTrue(all(p.stat().st_mode & 0o077 == 0 for p in out.rglob("*")))
        gaps, evidence = read(out / "gaps.json"), read(out / "evidence.json")
        self.assertTrue(gaps["snapshot_checked"] and evidence["review_required"])
        self.assertEqual(gaps["issues"], [])
        self.assertEqual(gaps["unselected_targets"], [])
        self.assertEqual(len(evidence["packages"]), 11)
        self.assertEqual(set(evidence["owners"]), set(self.owners))
        for name, digest in evidence["extractor_sha256"].items():
            self.assertEqual(sha((self.work / name).read_bytes()), digest)
        for cpv, source in self.owners.items():
            self.assertEqual(evidence["owners"][cpv], dict(source, restrict="", redistributable=False))
            self.assertFalse(gaps["owners"][cpv]["redistributable"])
            package = evidence["packages"][cpv]
            self.assertEqual(package["source_inputs"], self.provenance[cpv]["inputs"])
            parts = [cpv.encode(), source["license"].encode()]
            for item in source["upstream"]:
                path = self.work / item["path"]
                parts.extend([path.name.encode(), path.read_bytes()])
            stage = out / "notice-stage/notices"
            self.assertEqual((stage / (cpv.replace("/", "__") + ".txt")).read_bytes(),
                             b"\n\n".join(parts))
            for token, ref in source["texts"].items():
                self.assertEqual(sha((stage / (token + ".txt")).read_bytes()), ref["sha256"])
            for note in source["exceptions"]:
                self.assertTrue(any(note in warning for warning in gaps["warnings"]))
        self.cli(2)
        self.assertEqual(gaps, read(out / "gaps.json"))
        self.args.out = self.root / "repeat"
        self.cli(0)

        def hashes(folder):
            return {p.relative_to(folder): sha(p.read_bytes()) for p in folder.rglob("*") if p.is_file()}

        self.assertEqual(hashes(out), hashes(self.args.out))

    def test_mixed_batch_shared_inputs_and_unknown_restrict(self):
        self.add(TARGET, name="second", shared=True)
        self.add(TARGET, name="unselected")
        self.add(SECOND, shared=True)
        other = self.add(OTHER)
        # A previous installation cannot supply missing compile-phase restrictions.
        installed = read(self.installed)
        installed["packages"].append(dict(cpv=TARGET, LICENSE="GPL-2", RESTRICT=""))
        save(self.installed, installed)
        save(self.effective, dict(LICENSE="GPL-2"))
        self.scan(TARGET, SECOND, OTHER)
        self.csv([r for r in self.rows if r[3] != "unselected.json"])
        other.parents[2].rename(self.root / "unavailable")
        self.cli(1)
        out = self.args.out
        gaps, evidence = read(out / "gaps.json"), read(out / "evidence.json")
        self.assertEqual(gaps["outside_part_rows"], 1)
        self.assertEqual(evidence["draft_sha256"], sha(self.args.draft.read_bytes()))
        self.assertEqual(evidence["candidates_sha256"], sha(self.args.candidates.read_bytes()))
        self.assertFalse(gaps["snapshot_checked"])
        self.assertEqual(gaps["shared_owners"], [SHARED])
        self.assertEqual(gaps["unknown_restrict"], sorted([TARGET, SHARED]))
        self.assertEqual({t for t, _, _, _ in gaps["uncovered"][SHARED]}, {TARGET, SECOND})
        self.assertIn(f"{SHARED}: missing upstream attribution", gaps["issues"])
        self.assertIn(f"{TARGET}: no captured A", gaps["warnings"])
        for owner in (TARGET, SHARED):
            self.assertIn(f"{owner}: unknown RESTRICT", gaps["issues"])
            self.assertNotIn("restrict", evidence["owners"][owner])
        self.assertNotIn("RESTRICT", read(out / "recipes.json")[0]["effective"])
        self.assertNotIn("RESTRICT", read(out / "base-recipes.json")[0]["flags"])
        self.assertEqual(set(evidence["packages"]), {TARGET, SECOND})
        approved = evidence["packages"][TARGET]["approved"]
        self.assertEqual(len(approved), 2)
        for digest, case in approved.items():
            self.assertEqual(sha(self.link.with_name(case["record"]).read_bytes()), digest)
            self.assertNotIn("role", case)
            self.assertEqual(case["input_owners"]["./options"], TARGET)
        self.assertFalse(any(o["redistributable"] for o in evidence["owners"].values()))

    def test_shared_response_file_and_observed_empty_restrict(self):
        path = "/etc/link.args"
        rec = read(self.link)
        rec["args"][0] = "@" + path
        rec["response_files"][0]["path"] = path
        save(self.link, rec)
        installed = read(self.installed)
        installed["packages"][0]["RESTRICT"] = ""
        installed["input_owners"][path] = SHARED
        save(self.installed, installed)
        self.scan()
        self.assertEqual(binding.stage(self.args), 1)
        gaps = read(self.args.out / "gaps.json")
        self.assertEqual(gaps["unknown_restrict"], [])
        self.assertEqual(gaps["uncovered"][SHARED], [[TARGET, self.rows[0][2], "response_files", path]])

    def test_pins_and_failures_leave_no_output(self):
        self.scan()
        work = self.args.work = self.root / "copy"
        shutil.copytree(self.work, work)
        source = self.owners[TARGET]
        for name in ("owners.json", "provenance.json", source["upstream"][0]["path"],
                     source["texts"]["GPL-2"]["path"]):
            path = work / name
            original = path.read_bytes()
            path.write_bytes(original + b" ")
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                binding.stage(self.args)
            self.assertFalse(self.args.out.exists())
            path.write_bytes(original)
        self.link.with_name("copy.json").write_bytes(self.link.read_bytes())
        self.cli(2)
        self.assertFalse(self.args.out.exists())

    @unittest.skipUnless(PUBLIC, "set BIND_W30_4_PUBLIC for the pinned pilot and indexes")
    def test_public_shard_and_source_rows(self):
        import validate

        public = Path(PUBLIC)
        part = public / "part-01"
        stats = validate.validate(part, extract.PART_SUM, public / "sources.parquet",
                                  public / "objects.parquet")
        self.assertEqual(stats, dict(packages=2, cases=2, objects=20, direct=2))
        pilot = validate.table(part, "invocations")
        self.assertEqual({r["cpv"] for r in pilot}, {OTHER, "app-admin/genromfs-0.5.7"})
        self.assertTrue(self.owners.keys().isdisjoint(r["cpv"] for r in pilot))
        for row in pilot:
            row["env"] = parse(row["env"])
            self.assertEqual(review_owners.dataset.case_id(row), row["case_id"])
        for token in ("GPL-2", "GPL-3", "LGPL-2.1"):
            name = f"notices/{token}.txt"
            self.assertEqual((part / name).read_bytes(), (self.work / "wave30part4" / name).read_bytes())

        fields = ["cpv", "file", "license", "sha256", "size"]
        rows = validate.release_rows(public / "sources.parquet", "src/sources.parquet", fields)
        actual = [r for r in rows if r["cpv"] in self.owners]
        expected = [dict(cpv=c, file=t["file"], license=t["license"],
                         **self.provenance[c]["inputs"][t["file"]]) for c, t in binding.TARGETS.items()]
        self.assertCountEqual(actual, expected)
        columns = ["cpv", "ebuild", "ebuild_sha256", "files"]
        configs = validate.release_rows(public / "configurations.parquet",
                                        "src/configurations.parquet", columns)
        matched = [r for r in configs if r["cpv"] in self.owners]
        self.assertEqual(len(matched), 13)
        self.assertEqual({r["cpv"] for r in matched}, self.owners.keys())
        for row in matched:
            inputs = self.provenance[row["cpv"]]["inputs"]
            self.assertEqual(inputs[row["ebuild"]]["sha256"], row["ebuild_sha256"])
            self.assertEqual(row["files"], [binding.TARGETS[row["cpv"]]["file"]])

    @unittest.skipUnless(PUBLIC, "set BIND_W30_4_PUBLIC for the two reviewer CLIs")
    def test_reviewers_with_pilot_base_flags(self):
        import validate

        public = Path(PUBLIC)
        index = public / "objects.parquet"
        self.assertEqual(validate.file_hash(index), validate.PINS["release_files"]["objects.parquet"])
        part = public / "part-01"
        validate.inventory(part, extract.PART_SUM)
        base = {r["cpv"]: r["flags"] for r in read(part / "base-recipes.json")}
        installed = read(self.installed)
        installed["packages"] = [dict(cpv=c, **flags) for c, flags in base.items()]
        installed["input_owners"] = {}
        # Use only shared public inputs. The target link and its local object
        # stay synthetic. Leave generated configuration out of the VDB map.
        rec = read(self.link)
        shared = {}
        for item in validate.table(part, "invocations")[0]["inputs"]:
            if item["owner"] not in base:
                continue
            path = item["path"]
            shared[path] = item["owner"]
            raw = {k: item[k] for k in ("path", "sha256", "size")}
            if item["real_path"]:
                raw["real"] = item["real_path"]
            if links := parse(item["symlinks"]):
                raw["symlinks"] = links
            if not path.startswith("/etc/ld.so.conf"):
                installed["input_owners"][raw.get("real", path)] = shared[path]
            rec["inputs"].append(raw)
        self.assertEqual(len(shared), 18)
        save(self.installed, installed)
        save(self.link, rec)
        debug = Path(binding.__file__).resolve().parents[2]
        args = self.args
        subprocess.run([sys.executable, "-B", debug / "review_owners.py",
                        "--cpv", TARGET, "--captures", args.captures,
                        "--release-objects", index, "--out", args.draft], check=True)
        draft = read(args.draft)
        self.assertEqual(len(draft["release_matches"]), 18)
        (digest, row), = draft["packages"][TARGET]["candidates"].items()
        self.csv([[TARGET, row["case_id"], digest, row["record"], row["output"]]])
        self.cli(1)
        out = args.out
        gaps = read(out / "gaps.json")
        for owner in base:
            self.assertCountEqual(gaps["uncovered"][owner], [
                [TARGET, digest, "inputs", path] for path, cpv in shared.items() if cpv == owner
            ])
        self.assertEqual(sum("verify generator" in w for w in gaps["warnings"]), 2)
        self.assertEqual(gaps["unknown_restrict"], sorted(base))
        repeat = subprocess.run([sys.executable, "-B", debug / "review_notices.py",
                                 "--captures", args.captures, "--sources", self.work,
                                 "--recipes", out / "recipes.json", "--base-recipes", out / "base-recipes.json",
                                 "--evidence", out / "evidence.json", "--out", self.root / "repeat"],
                                capture_output=True)
        self.assertEqual(repeat.returncode, 1, repeat.stderr)
        report = parse(repeat.stdout)
        for field in ("review_required", "owners", "files", "issues", "uncovered"):
            self.assertEqual(report[field], gaps[field])


if __name__ == "__main__":
    unittest.main()
