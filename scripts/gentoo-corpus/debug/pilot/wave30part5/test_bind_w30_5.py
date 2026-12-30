"""Offline tests for wave 30 part 5. See binding.md for BIND_W30_5."""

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

import bind_captures as binding
from bind_captures import extract, parse, review_owners, sha

TARGET = "app-admin/pwcrypt-1.2.2-r3"
SECOND = "net-misc/passt-2026.07.28"
OTHER = "test/elsewhere-1"
LIBC = "sys-libs/glibc-2.43-r7"
PORTAGE = "sys-apps/portage-3.0.83-r1"
TARGETS = {r["cpv"]: r for r in extract.TARGETS}


def read(path):
    return parse(path.read_bytes())


def write(path, data):
    path.write_text(json.dumps(data, sort_keys=True) + "\n", encoding="utf-8")


class Fixtures(unittest.TestCase):
    """Synthetic collect.py and ld-capture.py records, never package builds."""

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = root = Path(temp.name).resolve()
        self.args = argparse.Namespace(captures=root / "recaptured", draft=root / "draft.json",
                                       candidates=root / "candidates.csv", out=root / "bound")
        self.link = self.add(TARGET)
        self.installed = self.link.parents[1] / "installed.json"
        self.effective = self.link.parents[2] / "effective.json"

    def add(self, cpv, name="link", shared=False):
        folder = self.args.captures / cpv.replace("/", "__")
        links = folder / "records/links-bfd"
        links.mkdir(parents=True, exist_ok=True)
        if not (folder / "effective.json").exists():
            row = TARGETS.get(cpv, dict(file="else.tar", license="MIT"))
            archive = Path(row["file"]).name
            write(folder / "effective.json", dict(
                A=archive, USE=binding.source_uses(cpv)[-1], LICENSE=row["license"], RESTRICT="",
                CFLAGS="-O0 -g -pipe", CXXFLAGS="-O0 -g -pipe",
            ))
            (folder / "archives").write_text((archive + "\n") * 2)
            (folder / "status").write_text("0\n")
            write(folder / "records/installed.json", dict(
                target=cpv, packages=[dict(cpv=LIBC, LICENSE="LGPL-2.1+")],
                input_owners={"/usr/lib64/libc.so": LIBC, "/etc/args": LIBC},
                target_elf=[dict(output_build_id="1234")],
            ))
        inputs = [dict(path="./local.o", sha256="a" * 64, size=5)]
        if shared:
            inputs.append(dict(path="/lib64/libc.so", real="/usr/lib64/libc.so",
                               sha256="b" * 64, size=17))
        rsp = "/etc/args" if shared else "./args"
        category, pf = cpv.split("/")
        output = "bin/" + name + ",out"
        record = dict(
            argv0="ld", args=["-o", output, "@" + rsp], cwd=f"/var/tmp/portage/{cpv}/work",
            env=dict(CATEGORY=category, PF=pf, EBUILD_PHASE="compile"),
            flavor="bfd", mode="bfd", depfile=True, exit=0, inputs=inputs,
            response_files=[dict(path=rsp, sha256="c" * 64, size=8)],
            output=output, output_kind="dyn", output_size=42, output_build_id="1234",
            output_sha256="d" * 64, stderr="fixture diagnostic stays in the raw link",
        )
        path = links / (name + ".json")
        write(path, record)
        return path

    def csv(self, rows, header=binding.HEADER):
        with self.args.candidates.open("w", encoding="utf-8", newline="") as stream:
            csv.writer(stream).writerows([header, *rows])

    def select(self, draft):
        self.rows = [[cpv, case["case_id"], digest, case["record"], case["output"]]
                     for cpv, p in draft["packages"].items()
                     for digest, case in p["candidates"].items()]
        self.csv(self.rows)

    def scan(self, *cpvs):
        draft, inventory = review_owners.scan(self.args.captures, cpvs or [TARGET])
        draft["release_matches"] = []
        draft["snapshot"] = sha(json.dumps([draft, inventory], sort_keys=True).encode())
        write(self.args.draft, draft)
        self.select(draft)
        return draft

    def bind(self):
        selected, _ = binding.selection(self.args.candidates.read_bytes(), TARGETS)
        sources = {c: {"license": TARGETS[c]["license"]} for c in selected}
        return binding.bind(self.args.captures, read(self.args.draft), selected, sources)


class Captures(Fixtures):
    def test_csv_and_exact_identity(self):
        self.scan()
        row, = self.rows
        self.assertEqual(row[-1], "bin/link,out")
        self.bind()
        for header, rows in [(binding.HEADER[::-1], [row]), (binding.HEADER, []),
                             (binding.HEADER, [row[:-1]]), (binding.HEADER, [row, row])]:
            self.csv(rows, header)
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                self.bind()
        for field, value in [
            (0, TARGET[:-1] + "4"), (0, SECOND), (1, "e" * 24), (1, "a" * 25),
            (2, "0" * 64), (2, "A" * 64), (3, "alias.json"), (3, "../link.json"),
            (3, "sub\\link.json"), (4, "link,out"), (4, row[-1] + " "),
        ]:
            self.csv([row[:field] + [value] + row[field + 1:]])
            with self.subTest(value=value), self.assertRaises((ValueError, OSError, KeyError)):
                self.bind()

    def test_same_case_different_raw_capture(self):
        write(self.link.with_name("again.json"), dict(read(self.link), seconds=0.5))
        self.scan()
        first, second = self.rows
        self.assertEqual(first[1], second[1])
        self.assertNotEqual(first[2], second[2])
        with self.assertRaisesRegex(ValueError, "duplicate selection"):
            self.bind()
        self.csv([second])
        evidence, *_ = self.bind()
        self.assertEqual(list(evidence["packages"][TARGET]["approved"]), [second[2]])
        self.csv([second[:3] + [first[3], second[4]]])
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            self.bind()

    def test_raw_and_metadata_hashes(self):
        self.scan()
        for path in (self.installed, self.effective, self.link):
            raw = path.read_bytes()
            path.write_bytes(raw + b" ")
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "SHA-256"):
                self.bind()
            path.write_bytes(raw)
        self.link.write_bytes(b'{"cwd":"elsewhere",' + raw[1:])
        self.rows[0][2] = sha(self.link.read_bytes())
        self.csv(self.rows)
        with self.assertRaisesRegex(ValueError, "duplicate key"):
            self.bind()

    def test_edited_subset_still_checks_candidates_and_owners(self):
        self.add(OTHER)
        draft = self.scan(TARGET, OTHER)
        candidate = draft["packages"][TARGET]["candidates"][self.rows[0][2]]
        self.assertEqual(candidate["suggested_role"], "shipped")
        for key, value in [
            ("input_owners", {"./local.o": LIBC, "./args": TARGET}),
            ("inputs", {"./local.o": "a" * 64}), ("evidence", {}), ("record", "other.json"),
            ("role", "shipped"), ("owners_reviewed", True), ("case_id", "f" * 24),
        ]:
            edited = deepcopy(draft)
            edited["packages"][TARGET]["candidates"][self.rows[0][2]][key] = value
            write(self.args.draft, edited)
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "edited"):
                self.bind()
        for key, value in [("observations", {TARGET: {}}), ("license", "MIT"),
                           ("missing_restrict", {TARGET: ""}), ("redistributable", True),
                           ("notices_reviewed", True), ("restrictions_reviewed", True)]:
            edited = deepcopy(draft)
            edited["owners"][TARGET][key] = value
            write(self.args.draft, edited)
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.bind()

    def test_invalid_links_even_in_fresh_drafts(self):
        link = read(self.link)
        item, = link["inputs"]
        for changes in [
            dict(cpv=SECOND), dict(cp="app-admin/wrong"), dict(case_id="e" * 24),
            dict(cwd=f"/var/tmp/portage/{TARGET}0/work"), dict(env={"PF": "pwcrypt-1.2.2"}),
            dict(env={"CATEGORY": "other"}), dict(mode="lld"), dict(exit=1),
            dict(input_owners={"./args": TARGET, "./local.o": LIBC}),
            dict(inputs=[dict(item, path="/usr/lib64/libc.so")]),
            dict(inputs=[item, dict(item, path="./second.o", size=7)]),
            dict(output_kind="rel"), dict(output_size=True), dict(output_error="failed"),
            dict(output_sha256="x"), dict(depfile=False), dict(args="ld"),
            dict(response_files=[]), dict(args=["-o", "different", "@./args"]),
            dict(args=["--output=other"], response_files=[]), dict(inputs=[item, item]),
            dict(inputs=[dict(item, sha256="a")]), dict(inputs=[dict(item, size=False)]),
            dict(inputs=[dict(item, path="/tmp/unowned.o")]), dict(inputs=[dict(item, owner=LIBC)]),
            dict(response_files=[dict(link["response_files"][0], owner=LIBC)]),
        ]:
            write(self.link, {**link, **changes})
            self.scan()
            # Submit excluded captures too, with their actual record hash.
            if not self.rows:
                digest = sha(self.link.read_bytes())
                self.csv([[TARGET, "a" * 24, digest, self.link.name, link["output"]]])
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                self.bind()

    def test_probes_cannot_be_selected_even_with_build_id(self):
        link = read(self.link)
        for output, phase in [
            ("conftest7", "compile"), ("cmTC_AB12", "compile"), ("a.out", "compile"),
            ("meson-private/check", "compile"), ("utility", "configure"), ("/dev/null", "compile"),
        ]:
            raw = dict(link, output=output, args=["-o", output, "@./args"], env={"EBUILD_PHASE": phase})
            write(self.link, raw)
            self.scan()
            self.csv([[TARGET, review_owners.dataset.case_id(raw), sha(self.link.read_bytes()),
                       self.link.name, output]])
            with self.subTest(output=output), self.assertRaisesRegex(ValueError, "probe"):
                self.bind()

    def test_contradictory_installation_and_path_aliases(self):
        self.add(TARGET, shared=True)
        draft = self.scan()
        data = read(self.installed)
        write(self.installed, dict(data, target=SECOND))
        draft["packages"][TARGET]["installed_sha256"] = sha(self.installed.read_bytes())
        write(self.args.draft, draft)
        with self.assertRaisesRegex(ValueError, "installed target mismatch"):
            self.bind()
        data["input_owners"]["/lib64/libc.so"] = TARGET
        write(self.installed, data)
        self.scan()
        with self.assertRaisesRegex(ValueError, "conflicting owner"):
            self.bind()

    def test_source_and_installed_terms(self):
        flags = read(self.effective)
        for changes in [
            dict(cpv=SECOND), dict(PF="pwcrypt-1.2.2"), dict(CATEGORY="other"),
            dict(A="wrong.tar"), dict(USE="foreign"), dict(LICENSE="GPL-2"),
            dict(RESTRICT=None), dict(RESTRICT=" "), dict(RESTRICT="flag? ( fetch )"),
            dict(RESTRICT="mirror"), dict(RESTRICT="bindist"),
        ]:
            write(self.effective, {**flags, **changes})
            self.scan()
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                self.bind()
        write(self.effective, flags)
        installed = read(self.installed)
        for change in (dict(LICENSE="MIT"), dict(RESTRICT="test")):
            previous = dict(flags, cpv=TARGET, **change)
            write(self.installed, dict(installed, packages=[previous]))
            self.scan()
            with self.assertRaisesRegex(ValueError, "conflicting installed"):
                self.bind()

    def test_conflicting_base(self):
        self.add(TARGET, shared=True)
        other = self.add(SECOND, shared=True)
        installed = other.parents[1] / "installed.json"
        data = read(installed)
        for value in ("", "bindist"):
            data["packages"][0]["RESTRICT"] = value
            write(installed, data)
            self.scan(TARGET, SECOND)
            with self.subTest(value=value), self.assertRaises(ValueError):
                self.bind()

    def test_status_archives_and_snapshot(self):
        draft = self.scan()
        write(self.args.draft, dict(draft, snapshot="0" * 64))
        with self.assertRaisesRegex(ValueError, "snapshot"):
            self.bind()
        write(self.args.draft, draft)
        for name in ("status", "archives"):
            path = self.effective.with_name(name)
            saved = path.read_text()
            path.write_text("1\n")
            with self.assertRaises(ValueError):
                self.bind()
            path.write_text(saved)
        self.link.with_name("other.json").symlink_to(self.link)
        with self.assertRaisesRegex(ValueError, "unsafe"):
            self.bind()


@unittest.skipUnless(os.getenv("BIND_W30_5"), "see binding.md for the offline public inputs")
class Public(Fixtures):
    @classmethod
    def setUpClass(cls):
        cls.public = Path(os.environ["BIND_W30_5"]).resolve()
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.work = Path(temp.name) / "extracted"
        extract.prepare(cls.public / "cache", cls.work)
        cls.owners = read(cls.work / "owners.json")["owners"]

    def setUp(self):
        super().setUp()
        self.args.work = self.work

    def cli(self, expected):
        cmd = [sys.executable, "-B", binding.__file__]
        for key, value in vars(self.args).items():
            cmd.extend(["--" + key, value])
        result = subprocess.run(cmd, text=True, capture_output=True)
        self.assertEqual(result.returncode, expected, result.stderr)
        self.assertEqual(result.stdout, "")
        self.assertNotIn("Traceback", result.stderr)
        if expected == 1:
            self.assertIn("gaps.json", result.stderr)

    def test_source_indexes_and_pilot(self):
        import validate

        pins = validate.PINS["release_files"]
        for name in ("sources.parquet", "configurations.parquet"):
            self.assertEqual(validate.file_hash(self.public / name), pins["src/" + name])
        rows = [r for r in validate.table(self.public, "sources") if r["cpv"] in TARGETS]
        self.assertCountEqual(rows, [{k: r[k] for k in ("cpv", "file", "size", "sha256", "license")}
                                     for r in TARGETS.values()])
        configs = [(r["cpv"], r["use"], r["files"])
                   for r in validate.table(self.public, "configurations") if r["cpv"] in TARGETS]
        self.assertCountEqual(configs, [(c, use, [r["file"]]) for c, r in TARGETS.items()
                                        for use in binding.source_uses(c)])

        part = self.public / "part-01"
        counts = validate.validate(part, extract.MANIFEST, self.public / "sources.parquet")
        self.assertEqual(counts, dict(packages=2, cases=2, objects=20, direct=2))
        rows = validate.table(part, "invocations")
        targets = {r["cpv"] for r in rows}
        self.assertEqual(targets, {"app-admin/fetchlog-1.6", "app-admin/genromfs-0.5.7"})
        self.assertTrue(targets.isdisjoint(TARGETS))
        base = {r["cpv"]: r["flags"] for r in read(part / "base-recipes.json")}
        self.assertEqual(len(base), 4)
        self.assertTrue(all(binding.terms(info)["restrict"] is None for info in base.values()))
        for row in rows:
            self.assertEqual({i["owner"] for i in row["inputs"]}, {row["cpv"], *base})
            row["env"] = parse(row["env"])
            self.assertEqual(row["case_id"], review_owners.dataset.case_id(row))
            self.assertEqual(row["output"], binding.output_path(row["args"]))
        texts = {k: v for info in self.owners.values() for k, v in info["texts"].items()}
        self.assertEqual(set(texts), {"BSD", "GPL-2", "GPL-3", "LGPL-2", "LGPL-2.1", "LGPL-3"})
        for token, item in texts.items():
            if token != "LGPL-2":  # supplied by liblockfile
                self.assertEqual((self.work / item["path"]).read_bytes(),
                                 (part / f"notices/{token}.txt").read_bytes())

    def test_all_eleven_and_no_overwrite(self):
        link = read(self.link)
        link.pop("response_files")
        write(self.link, dict(link, args=["--output=" + link["output"], "./local.o"]))
        for cpv in TARGETS.keys() - {TARGET}:
            self.add(cpv)
        self.scan(*TARGETS)
        self.cli(0)
        out = self.args.out
        self.assertEqual(out.stat().st_mode & 0o777, 0o700)
        self.assertTrue(all(path.stat().st_mode & 0o077 == 0 for path in out.rglob("*")))
        evidence, gaps = read(out / "evidence.json"), read(out / "gaps.json")
        self.assertEqual(evidence["draft_sha256"], sha(self.args.draft.read_bytes()))
        self.assertEqual(evidence["candidates_sha256"], sha(self.args.candidates.read_bytes()))
        self.assertTrue(evidence["snapshot_checked"])
        self.assertEqual(evidence["targets_sha256"], sha((binding.HERE / "targets.json").read_bytes()))
        for name, digest in evidence["extractor_sha256"].items():
            self.assertEqual(digest, sha((self.work / name).read_bytes()))
        self.assertEqual(set(evidence["packages"]), set(TARGETS))
        self.assertEqual(len(TARGETS), 11)
        self.assertEqual(gaps["issues"], [])
        self.assertEqual(gaps["unselected_targets"], [])
        self.assertEqual(gaps["shared_owners"], [])
        self.assertTrue(evidence["review_required"] and gaps["review_required"])
        self.assertEqual(sum(len(r["upstream"]) for r in self.owners.values()), 812)
        self.assertEqual(len(gaps["files"]), 18)
        for path, digest in gaps["files"].items():
            self.assertEqual(sha((out / "notice-stage" / path).read_bytes()), digest)
        for cpv, source in self.owners.items():
            self.assertEqual(evidence["owners"][cpv], dict(source, restrict="", redistributable=False))
            self.assertFalse(gaps["owners"][cpv]["redistributable"])
            self.assertIn(source["exceptions"][0], "\n".join(gaps["warnings"]))
            self.assertEqual(evidence["packages"][cpv]["archive"]["sha256"], TARGETS[cpv]["sha256"])
        self.cli(2)
        self.assertEqual(read(out / "gaps.json"), gaps)

    def test_mixed_batch_and_reviewer_clis(self):
        import validate

        index = self.public / "objects.parquet"
        self.assertEqual(validate.file_hash(index), validate.PINS["release_files"]["objects.parquet"])
        self.add(TARGET, name="ignored")
        self.add(TARGET, name="shared", shared=True)
        other = self.add(OTHER)
        installed = read(self.installed)
        installed["packages"].append(dict(cpv=PORTAGE, LICENSE="GPL-2", RESTRICT="test"))
        write(self.installed, installed)
        record = read(self.link)
        record["inputs"].append(dict(path="/etc/ld.so.conf", sha256="e" * 64, size=15))
        write(self.link, record)
        args = self.args
        debug = binding.HERE.parents[1]
        subprocess.run([sys.executable, "-B", debug / "review_owners.py", "--captures", args.captures,
                        "--cpv", TARGET, "--cpv", OTHER, "--release-objects", index,
                        "--out", args.draft], check=True)
        self.select(read(args.draft))
        self.csv([row for row in self.rows if row[3] != "ignored.json"])
        other.parents[2].rename(self.root / "unavailable")
        self.cli(1)
        out = args.out
        evidence, gaps = read(out / "evidence.json"), read(out / "gaps.json")
        self.assertFalse(evidence["snapshot_checked"])
        self.assertEqual(gaps["outside_part_rows"], 1)
        self.assertIn("verify generator", "\n".join(gaps["warnings"]))
        self.assertEqual(gaps["shared_owners"], sorted([PORTAGE, LIBC]))
        self.assertEqual(gaps["unknown_restrict"], [LIBC])
        self.assertNotIn("restrict", evidence["owners"][LIBC])
        base = {row["cpv"]: row["flags"] for row in read(out / "base-recipes.json")}
        self.assertNotIn("RESTRICT", base[LIBC])
        self.assertEqual(base[PORTAGE]["RESTRICT"], "test")
        self.assertIn(f"{LIBC}: unknown RESTRICT", gaps["issues"])
        self.assertIn(f"{PORTAGE}: missing upstream attribution", gaps["issues"])
        self.assertEqual(set(evidence["packages"]), {TARGET})
        chosen = evidence["packages"][TARGET]["approved"]
        self.assertEqual({r["record"] for r in chosen.values()}, {"link.json", "shared.json"})
        for digest, case in chosen.items():
            self.assertNotIn("role", case)
            raw = self.link.with_name(case["record"]).read_bytes()
            self.assertEqual(digest, sha(raw))
            link = parse(raw)
            files = link["inputs"] + link["response_files"]
            self.assertEqual(case["inputs"], {f["path"]: f["sha256"] for f in files})
        self.assertNotIn("fixture diagnostic", (out / "evidence.json").read_text())
        shared = sha(self.link.with_name("shared.json").read_bytes())
        self.assertEqual(gaps["uncovered"][LIBC], [
            [TARGET, shared, "inputs", "/lib64/libc.so"],
            [TARGET, shared, "response_files", "/etc/args"],
        ])
        self.assertEqual(chosen[shared]["evidence"]["/lib64/libc.so"], {"/usr/lib64/libc.so": LIBC})
        self.assertFalse(any(o["redistributable"] for o in evidence["owners"].values()))

        repeat = subprocess.run([sys.executable, "-B", debug / "review_notices.py",
                                "--captures", args.captures, "--sources", args.work,
                                "--recipes", out / "recipes.json",
                                "--base-recipes", out / "base-recipes.json",
                                "--evidence", out / "evidence.json", "--out", self.root / "repeat"],
                                capture_output=True)
        self.assertEqual(repeat.returncode, 1, repeat.stderr)
        repeated = parse(repeat.stdout)
        for key in ("issues", "uncovered", "owners", "files", "review_required"):
            self.assertEqual(repeated[key], gaps[key])

    def test_missing_effective_stays_unknown(self):
        flags = read(self.effective)
        installed = read(self.installed)
        installed["packages"].append(dict(cpv=TARGET, **flags))
        write(self.installed, installed)
        write(self.effective, {"LICENSE": flags["LICENSE"]})
        self.scan()
        self.cli(1)
        out = self.args.out
        self.assertNotIn("restrict", read(out / "evidence.json")["owners"][TARGET])
        self.assertNotIn("RESTRICT", read(out / "recipes.json")[0]["effective"])
        gaps = read(out / "gaps.json")
        self.assertEqual(gaps["issues"], [f"{TARGET}: unknown RESTRICT"])
        for key in ("A", "USE"):
            self.assertIn(f"no captured {key}", "\n".join(gaps["warnings"]))

    def test_tampering_and_duplicate_record_leave_no_output(self):
        self.scan()
        copy = self.args.work = self.root / "copy"
        shutil.copytree(self.work, copy)
        info = self.owners[TARGET]
        for name in ["owners.json", info["upstream"][0]["path"], info["texts"]["GPL-2"]["path"]]:
            path = copy / name
            raw = path.read_bytes()
            path.write_bytes(raw + b" ")
            with self.subTest(path=name), self.assertRaisesRegex(ValueError, "SHA-256"):
                binding.stage(self.args)
            self.assertFalse(self.args.out.exists())
            path.write_bytes(raw)
        self.link.with_name("duplicate.json").write_bytes(self.link.read_bytes())
        self.cli(2)
        self.assertFalse(self.args.out.exists())


if __name__ == "__main__":
    unittest.main()
