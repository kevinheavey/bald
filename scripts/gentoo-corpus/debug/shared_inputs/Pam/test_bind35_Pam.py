"""Offline JoinPam tests. See binding35.md for the optional public fixtures."""

import argparse
import csv
from copy import deepcopy
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch

import zstandard

import bind35 as bind
from bind35 import CRYPT, PAM, owners, parse, sha

TARGET = "test/consumer-1-r2"
SECOND = "test/other-1"
HERE = Path(__file__).resolve().parent
DEBUG = HERE.parents[1]


def save(path, value):
    path.write_text(json.dumps(value, sort_keys=True) + "\n", encoding="utf-8")
    return path


def load(path):
    return parse(path.read_bytes())


def arguments(root):
    return argparse.Namespace(work=root / "extracted", captures=root / "recaptured",
                              draft=root / "draft.json", candidates=root / "candidates.csv",
                              store=None, out=root / "bound")


def write_csv(path, rows, header=bind.HEADER):
    with path.open("w", newline="", encoding="utf-8") as stream:
        csv.writer(stream).writerows([header, *rows])


def rows(draft):
    return [[cpv, c["case_id"], digest, c["record"], c["output"]]
            for cpv, pkg in draft["packages"].items()
            for digest, c in pkg["candidates"].items()]


def blob(store, digest, data):
    path = store / digest[:2] / (digest + ".zst")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(zstandard.ZstdCompressor().compress(data))
    return path


def captured(row):
    return dict(path=row["path"], real=row["real_path"], symlinks=row["symlinks"],
                sha256=row["sha256"], size=row["size"])


class Join(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.args = a = arguments(self.root)
        # Miniature pinned files for unit tests only. The public tests below
        # exercise the immutable production pins through the CLI.
        self.enterContext(patch.dict(bind.PINS))
        (a.work / "sources").mkdir(parents=True)
        ref = dict(path="COPYING", sha256=sha(b"terms"))
        (a.work / "sources/COPYING").write_bytes(b"terms")
        self.installed, self.objects, recipes, evidence = {}, [], [], {}
        for cpv, name, restrict in [(PAM, "libpam", ""), (CRYPT, "libcrypt", "test")]:
            flags = dict(LICENSE="BSD", USE="abi_x86_64 amd64", BINPKGMD5=name,
                         CFLAGS="-O2", CXXFLAGS="-O2", INHERITED="multilib")
            recipes.append(dict(cpv=cpv, flags=flags, ebuild_sha256="1" * 64,
                                build_environment_sha256="2" * 64))
            self.installed[cpv] = dict(cpv=cpv, **flags, **bind.BUILD[cpv])
            if restrict:
                self.installed[cpv]["RESTRICT"] = restrict
            evidence[cpv] = dict(license="BSD", restrict=restrict, upstream=[ref],
                                 texts={"BSD": ref}, exceptions=["review"])
            path = f"/usr/lib64/{name}.so"
            self.objects.append(dict(
                owner=cpv, path="/" + path, real_path=path + ".1",
                symlinks=[dict(link=path, target=name + ".so.1")],
                sha256=sha(name.encode()), size=len(name), pack="pack", offset=512, stored_size=20,
            ))
        save(a.work / "base-recipes.json", recipes)
        save(a.work / "evidence.json", dict(owners=evidence, packages={}))
        save(a.work / "ownership.json", dict(
            inputs=self.objects, revision="fixture", pilot="fixture", sources="fixture",
            base_tar_sha256="3" * 64, installed={c: dict(contents_sha256="4" * 64) for c in evidence},
        ))
        for key in bind.PINS:
            bind.PINS[key] = sha((a.work / key).read_bytes())
        self.link = self.add(TARGET)
        self.package = self.link.parents[2]
        self.vdb = self.package / "records/installed.json"
        self.scan(TARGET)

    def add(self, target):
        root = self.args.captures / target.replace("/", "__")
        links = root / "records/links-bfd"
        links.mkdir(parents=True)
        (root / "status").write_text("0\n")
        save(root / "effective.json", dict(LICENSE="MIT", RESTRICT="", USE="amd64",
                                             CFLAGS="-O0 -g -pipe", CXXFLAGS="-O0 -g -pipe"))
        save(links.parent / "installed.json", dict(
            target=target, packages=list(self.installed.values()),
            input_owners={r["real_path"]: r["owner"] for r in self.objects},
        ))
        return save(links / "link.json", dict(
            argv0="ld", args=["-o", "name,with,commas", "local.o", "@args"],
            cwd=f"/var/tmp/portage/{target}/work", flavor="bfd", exit=0, depfile=True,
            output="name,with,commas", output_kind="dyn", output_sha256="e" * 64, output_size=7,
            inputs=[dict(path="local.o", size=3, sha256="b" * 64), *map(captured, self.objects)],
            response_files=[dict(path="args", size=9, sha256="d" * 64)],
        ))

    def scan(self, *targets, release=True):
        draft, inventory = owners.scan(self.args.captures, targets or [TARGET])
        draft["release_matches"] = sorted(r["sha256"] for r in self.objects) if release else []
        draft["snapshot"] = sha(json.dumps([draft, inventory], sort_keys=True).encode())
        save(self.args.draft, draft)
        write_csv(self.args.candidates, rows(draft))
        return draft

    def reject(self, error):
        with self.assertRaisesRegex(ValueError, error):
            bind.stage(self.args)
        self.assertFalse(self.args.out.exists())

    def test_supplement_preserves_terms_without_decisions(self):
        a = self.args
        self.assertEqual(bind.stage(a), 0)
        evidence = load(a.out / "evidence.json")
        self.assertEqual(evidence["packages"], {})
        self.assertIs(evidence["review_required"], True)
        self.assertEqual(set(evidence["owners"]), {PAM, CRYPT})
        for cpv, owner in evidence["owners"].items():
            self.assertIs(owner.pop("redistributable"), False)
            self.assertEqual(owner, load(a.work / "evidence.json")["owners"][cpv])
        self.assertEqual(load(a.out / "base-recipes.json"), sorted(
            load(a.work / "base-recipes.json"), key=lambda r: r["cpv"]))
        report = load(a.out / "gaps.json")
        self.assertTrue(report["whole_snapshot_checked"])
        for name in ("evidence.json", "base-recipes.json"):
            path = a.out / name
            self.assertEqual(report["supplement_sha256"][name], sha(path.read_bytes()))
            self.assertEqual(path.stat().st_mode & 0o777, 0o600)
        pam = report["owners"][PAM]
        self.assertTrue(pam["builds"][TARGET]["missing_restrict"])
        self.assertEqual(pam["inputs"][0]["path"], "//usr/lib64/libpam.so")
        self.assertFalse(pam["inputs"][0]["store_checked"])
        self.assertEqual(pam["inputs"][0]["capture_sha256"], sha(self.link.read_bytes()))
        self.assertEqual(a.out.stat().st_mode & 0o777, 0o700)
        with self.assertRaisesRegex(ValueError, "new --out"):
            bind.stage(a)

    def test_selection_and_duplicate_records(self):
        row, = rows(load(self.args.draft))
        for bad in [[], [row, row], [row[:-1]], [[*row[:3], "../x.json", "x"]],
                    [["test/consumer", *row[1:]]], [[row[0], "a" * 23, *row[2:]]]]:
            write_csv(self.args.candidates, bad)
            with self.subTest(bad=bad):
                self.reject("selection|field count")
        write_csv(self.args.candidates, [row], bind.HEADER[::-1])
        self.reject("expected cpv")
        for index, value in [(1, "0" * 24), (2, "a" * 64), (4, "wrong")]:
            other = row.copy()
            other[index] = value
            write_csv(self.args.candidates, [other])
            self.reject("selection|SHA-256")
        write_csv(self.args.candidates, [row])
        shutil.copyfile(self.link, self.link.with_name("more.json"))
        self.reject("duplicate record")

    def test_stale_private_files_and_unsafe_sibling(self):
        for path in (self.link, self.vdb, self.package / "effective.json"):
            old = path.read_bytes()
            path.write_bytes(old + b" ")
            self.reject("SHA-256")
            path.write_bytes(old)
        (self.package / "status").write_text("1")
        self.reject("failed build")
        (self.package / "status").write_text("0")
        self.link.with_name("probe.json").symlink_to(self.vdb)
        self.reject("unsafe file")

    def test_build_and_terms_checked_after_redrafting(self):
        path = self.package / "effective.json"
        before = load(path)
        for values, reason in [
            (dict(cpv=SECOND), "target"), (dict(base_tar_sha256="1" * 64), "base"),
            (dict(CFLAGS="-O0 -g -O2"), "non-debug CFLAGS"),
            (dict(CXXFLAGS="-O0 -g -g0"), "non-debug CXXFLAGS"),
            (dict(CFLAGS="-O0 -g -ggdb0"), "non-debug CFLAGS"),
            (dict(USE=None), "terms"), (dict(LICENSE=""), "terms"),
            (dict(RESTRICT="x? ( fetch )"), "terms"),
        ]:
            save(path, dict(before, **values))
            self.scan()
            with self.subTest(values=values):
                self.reject(reason)

    def test_modified_extractor_outputs(self):
        for name in [*bind.PINS, "sources/COPYING"]:
            path = self.args.work / name
            original = path.read_bytes()
            path.write_bytes(original + b" ")
            self.reject("SHA-256")
            path.write_bytes(original)

    def test_forged_draft(self):
        original = load(self.args.draft)
        for field, value in [("role", "test"), ("input_owners", {}), ("evidence", {}),
                             ("inputs", {}), ("owners_reviewed", True), ("record", "other.json")]:
            edited = deepcopy(original)
            case, = edited["packages"][TARGET]["candidates"].values()
            case[field] = value
            save(self.args.draft, edited)
            self.reject("stale candidate")
        save(self.args.draft, dict(original, snapshot="0" * 64))
        self.reject("snapshot")
        self.args.draft.write_text('{"packages":{},"packages":{}}')
        self.reject("duplicate key")
        original["packages"][TARGET]["approved"] = {"case": {}}
        save(self.args.draft, original)
        self.reject("unedited")

    def test_subset_rechecks_observations_and_ignores_unselected(self):
        other = self.add(SECOND)
        draft = self.scan(TARGET, SECOND)
        write_csv(self.args.candidates, [r for r in rows(draft) if r[0] == TARGET])
        other.parents[2].rename(self.root / "unavailable")
        data = bind.join(self.args)
        self.assertFalse(data["gaps"]["whole_snapshot_checked"])
        self.assertEqual(set(data["gaps"]["targets"]), {TARGET})
        for key in ("redistributable", "restrictions_reviewed", "notices_reviewed"):
            edited = deepcopy(draft)
            edited["owners"][PAM][key] = True
            save(self.args.draft, edited)
            self.reject("reviewed owner")
        draft["owners"][PAM]["observations"][TARGET]["restrict"] = ""
        save(self.args.draft, draft)
        self.reject("stale")

    def test_fresh_draft_wrong_target_or_link(self):
        good = load(self.link)
        for update in (dict(cpv=SECOND), dict(cwd=f"/var/tmp/portage/{TARGET}0/work"),
                       dict(env={"PF": "other-1"}), dict(case_id="f" * 24),
                       dict(env={"LANG": 10}), dict(root_symlinks=[]),
                       dict(inputs=2 * good["inputs"]), dict(input_owners={}), dict(response_files=[]),
                       dict(args=["-o", "wrong"], response_files=[]),
                       dict(inputs=[dict(good["inputs"][1], owner=CRYPT)])):
            save(self.link, dict(good, **update))
            self.scan()
            self.reject("CPV|selection|duplicate input|conflicting owners|invalid input|"
                        "response files|output argument|environment|root symlinks")

    def test_installed_build_and_terms(self):
        original = load(self.vdb)
        for key in (*self.installed[PAM], "RESTRICT", "CHOST", "IUSE", "KEYWORDS",
                    "LDFLAGS", "repository", "FFLAGS", "EAPI", "contents_sha256",
                    "ebuild_sha256", "installed_ebuild_sha256", "build_environment_sha256"):
            if key == "cpv":
                continue
            data = deepcopy(original)
            data["packages"][0][key] = "flag? ( bindist )" if key == "RESTRICT" else "different"
            save(self.vdb, data)
            self.scan()
            with self.subTest(field=key):
                result = bind.join(self.args)
                self.assertEqual(set(result["evidence"]["owners"]), {CRYPT})
                self.assertIn(key, result["gaps"]["owners"][PAM]["builds"][TARGET]["differences"])
        for key in ("USE", "BINPKGMD5", "BUILD_ID", "BUILD_TIME", "SLOT", "LICENSE"):
            data = deepcopy(original)
            del data["packages"][0][key]
            save(self.vdb, data)
            self.scan()
            self.assertNotIn(PAM, bind.join(self.args)["evidence"]["owners"])
        for value in ("", "fetch", "mirror", None, "absent"):
            data = deepcopy(original)
            if value == "absent":
                del data["packages"][1]["RESTRICT"]
            else:
                data["packages"][1]["RESTRICT"] = value
            save(self.vdb, data)
            self.scan()
            result = bind.join(self.args)
            self.assertEqual(set(result["evidence"]["owners"]), {PAM})
            self.assertIn("RESTRICT", result["gaps"]["owners"][CRYPT]["builds"][TARGET]["differences"])

    def test_no_fallback_by_cpv_path_basename_or_hash(self):
        original = load(self.link)
        for key, value in [("path", "/tmp/libpam.so"), ("path", "/usr/lib64/libpam.so"),
                           ("sha256", "5" * 64), ("size", 4), ("symlinks", []),
                           ("real", "/elsewhere"), ("real", None)]:
            record = deepcopy(original)
            record["inputs"][1][key] = value
            save(self.link, record)
            self.scan()
            with self.subTest(field=key):
                result = bind.join(self.args)
                self.assertEqual(set(result["evidence"]["owners"]), {CRYPT})
                self.assertTrue(result["gaps"]["owners"][PAM]["inputs"][0]["issues"])

    def test_conflicting_missing_and_wrong_version_claims(self):
        row = self.objects[0]
        vdb = load(self.vdb)
        for name in [row["real_path"], row["path"], row["symlinks"][0]["link"]]:
            data = deepcopy(vdb)
            data["input_owners"][name] = SECOND
            save(self.vdb, data)
            self.scan()
            self.assertNotIn(PAM, bind.join(self.args)["evidence"]["owners"])
        del vdb["input_owners"][row["real_path"]]
        save(self.vdb, vdb)
        self.scan()
        self.assertTrue(bind.join(self.args)["gaps"]["unresolved"])
        vdb["packages"][0]["cpv"] = vdb["input_owners"][row["path"]] = PAM + "-r1"
        save(self.vdb, vdb)
        self.scan()
        self.assertNotIn(PAM, bind.join(self.args)["evidence"]["owners"])

    def test_unresolved_claim_on_another_target_blocks_the_same_owner(self):
        link = self.add(SECOND)
        path = "/usr/lib/libcrypt.so"
        record = load(link)
        record["inputs"][2] = dict(path=path, size=1, sha256="7" * 64)
        save(link, record)
        vdb = link.parents[1] / "installed.json"
        inst = load(vdb)
        inst["packages"].pop()
        inst["input_owners"][path] = CRYPT
        save(vdb, inst)
        self.scan(TARGET, SECOND)
        result = bind.join(self.args)
        self.assertEqual(set(result["evidence"]["owners"]), {PAM})
        gap, = result["gaps"]["unresolved"]
        self.assertEqual(gap["owner_evidence"][path], CRYPT)

    def test_one_wrong_use_withholds_owner_across_targets(self):
        link = self.add(SECOND)
        rec = load(link)
        rec["inputs"][2]["sha256"] = "f" * 64
        save(link, rec)
        self.scan(TARGET, SECOND)
        self.assertEqual(bind.stage(self.args), 1)
        self.assertEqual(set(load(self.args.out / "evidence.json")["owners"]), {PAM})
        self.assertEqual([r["cpv"] for r in load(self.args.out / "base-recipes.json")], [PAM])
        crypt = load(self.args.out / "gaps.json")["owners"][CRYPT]
        self.assertEqual(crypt["status"], "withheld")
        self.assertEqual([i["target"] for i in crypt["inputs"] if i["issues"]], [SECOND])

    def test_response_file_is_not_a_shared_library(self):
        rec = load(self.link)
        rec["response_files"].append(rec["inputs"].pop(1))
        rec["args"].append("@" + rec["response_files"][-1]["path"])
        save(self.link, rec)
        self.scan()
        result = bind.join(self.args)
        self.assertNotIn(PAM, result["evidence"]["owners"])
        use, = result["gaps"]["owners"][PAM]["inputs"]
        self.assertEqual((use["group"], use["index"]), ("response_files", 1))

    def test_release_intersection_and_stores(self):
        self.scan(release=False)
        self.assertFalse(bind.join(self.args)["base_recipes"])
        self.scan()
        store = self.package / "store"
        for row, payload in zip(self.objects, [b"libpam", b"libcrypt"], strict=True):
            path = blob(store, row["sha256"], payload)
        result = bind.join(self.args)
        self.assertTrue(result["gaps"]["owners"][PAM]["inputs"][0]["store_checked"])
        # Streaming Zstandard frames can have a much larger decoding window
        # than the payload and omit their decompressed size, as in the packs.
        stream = zstandard.ZstdCompressor(level=6).compressobj()
        path.write_bytes(stream.compress(b"libcrypt") + stream.flush())
        bind.join(self.args)
        compress = zstandard.ZstdCompressor().compress
        frames = compress(b"lib") + compress(b"crypt")
        path.write_bytes(frames)
        bind.join(self.args)
        path.write_bytes(frames[:-1])
        self.reject("truncated")
        path.write_bytes(frames + compress(b"extra"))
        self.reject("extra frame")
        path.write_bytes(compress(b"wronglib"))
        self.reject("object bytes")

    def test_unselected_library_is_not_evidence(self):
        rec = load(self.link)
        rec["inputs"] = rec["inputs"][:1]
        rec["output"] = "other"
        rec["args"][1] = "other"
        save(self.link.with_name("other.json"), rec)
        draft = self.scan()
        write_csv(self.args.candidates, [r for r in rows(draft) if r[3] == "other.json"])
        self.assertEqual(bind.stage(self.args), 1)
        self.assertEqual(load(self.args.out / "evidence.json")["owners"], {})
        self.assertEqual(load(self.args.out / "base-recipes.json"), [])


@unittest.skipUnless(os.getenv("PAM_MIRROR"), "requires fetch.sh mirror")
class Public(unittest.TestCase):
    """Public bytes and paths in reconstructed, never approved, capture envelopes."""

    @classmethod
    def setUpClass(cls):
        from extract import extract
        from owner_paths import Base

        cls.mirror = Path(os.environ["PAM_MIRROR"]).resolve()
        root = Path(cls.enterClassContext(tempfile.TemporaryDirectory()))
        cls.work, cls.store = root / "work", root / "store"
        extract(cls.mirror, cls.work)
        _, _, proof = bind.pinned(cls.work)
        cls.inputs = proof["inputs"]
        cls.packages, cls.claims = [], {}
        with tarfile.open(cls.mirror / "base.tar", "r:") as archive:
            base = Base(archive)
            cls.other_abi = base.inspect("/usr/lib/libcrypt.so")
            for cpv in (PAM, CRYPT):
                fields = {}
                for key in ("LICENSE", "USE", "RESTRICT", "CFLAGS", "CXXFLAGS", "INHERITED",
                            "SLOT", "BUILD_ID", "BUILD_TIME", "BINPKGMD5", "CHOST", "repository", "EAPI",
                            "LDFLAGS", "IUSE", "KEYWORDS", "FFLAGS"):
                    member = base.members.get(f"/var/db/pkg/{cpv}/{key}")
                    if member:
                        fields[key] = archive.extractfile(member).read().decode().strip()
                cls.packages.append(dict(cpv=cpv, **fields))
            for row in cls.inputs:
                check = base.inspect(row["path"], item=captured(row))
                if check["owner"] != row["owner"]:
                    raise ValueError(check["issues"])
                cls.claims[row["real_path"]] = check["owner"]
                digest = row["sha256"]
                dest = cls.store / digest[:2] / (digest + ".zst")
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(cls.mirror / f"{row['offset']}.zst", dest)

    def setUp(self):
        root = self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.args = arguments(root)
        self.args.work, self.args.store = self.work, self.store
        self.targets = {}

    def record(self, target, name, flags, raw, extra=None):
        folder = self.args.captures / target.replace("/", "__")
        links = folder / "records/links-bfd"
        links.mkdir(parents=True, exist_ok=True)
        (folder / "status").write_text("0\n")
        save(folder / "effective.json", flags)
        self.targets[target] = flags
        save(links.parent / "installed.json", dict(target=target, packages=self.packages,
                                                  input_owners={**self.claims, **(extra or {})}))
        save(links / name, raw)

    def cli(self, expected):
        a = self.args
        cpvs = [x for target in self.targets for x in ("--cpv", target)]
        subprocess.run([sys.executable, "-B", DEBUG / "review_owners.py", "--captures", a.captures,
                        *cpvs, "--release-objects", self.mirror / "root/objects.parquet",
                        "--out", a.draft], check=True)
        draft = load(a.draft)
        write_csv(a.candidates, rows(draft))
        options = [x for k, path in vars(a).items() for x in ("--" + k, path)]
        result = subprocess.run([sys.executable, "-B", HERE / "bind35.py", *options],
                                capture_output=True)
        self.assertEqual(result.returncode, expected, result.stderr)
        self.assertFalse(result.stdout)
        return draft, load(a.out / "evidence.json"), load(a.out / "gaps.json")

    def test_all_paths_and_notice_reader(self):
        self.assertEqual(len(self.inputs), 13)
        self.record(TARGET, "all.json", dict(LICENSE="MIT", USE="", RESTRICT=""), dict(
            argv0="ld", args=["-o", "demo"], cwd=f"/var/tmp/portage/{TARGET}/work",
            exit=0, flavor="bfd", depfile=True, output="demo", output_kind="exec",
            output_size=1, output_sha256="f" * 64, inputs=list(map(captured, self.inputs)),
        ))
        draft, evidence, gaps = self.cli(0)
        self.assertEqual(set(evidence["owners"]), {PAM, CRYPT})
        self.assertEqual(evidence["packages"], {})
        for cpv, count in [(PAM, 8), (CRYPT, 5)]:
            uses = gaps["owners"][cpv]["inputs"]
            self.assertEqual(len(uses), count)
            self.assertTrue(all(x["store_checked"] and not x["issues"] for x in uses))
        # Only this synthetic consumer supplies the review reader's selection key.
        digest, case = next(iter(draft["packages"][TARGET]["candidates"].items()))
        evidence["packages"][TARGET] = {"approved": {digest: {"input_owners": case["input_owners"]}}}
        recipes = save(self.root / "recipes.json", [dict(cpv=TARGET, effective=self.targets[TARGET])])
        result = subprocess.run([
            sys.executable, "-B", DEBUG / "review_notices.py",
            "--recipes", recipes, "--base-recipes", self.args.out / "base-recipes.json",
            "--sources", self.work / "sources", "--captures", self.args.captures,
            "--evidence", save(self.root / "test-only.json", evidence),
            "--out", self.root / "stage",
        ], capture_output=True)
        self.assertEqual(result.returncode, 1, result.stderr)
        report = parse(result.stdout)
        self.assertEqual(set(report["uncovered"]), {TARGET})
        self.assertTrue(all(i.startswith(TARGET + ":") for i in report["issues"]))
        self.assertTrue(all(o["redistributable"] is False for o in report["owners"].values()))
        self.assertIn(b"ALTERNATIVELY", (self.root / "stage/notices/sys-libs__pam-1.7.2.txt").read_bytes())
        self.assertIn(b"waived all", (self.root / "stage/notices/sys-libs__libxcrypt-4.5.2-r1.txt").read_bytes())

    def test_nonshared_libcrypt_in_the_same_link(self):
        import duckdb

        with duckdb.connect(config={"threads": 2}) as db:
            pairs = db.execute("""
                WITH link AS (SELECT unnest(inputs) AS i FROM read_parquet(?)
                              WHERE case_id = '688f0673f13b2635cdf79e52')
                SELECT i, o.shared FROM link JOIN read_parquet(?) o ON i.sha256 = o.sha256
                WHERE i.owner IN (?, ?) AND i.size = o.size
            """, [str(self.mirror / "root/invocations.parquet"),
                  str(self.mirror / "root/objects.parquet"), PAM, CRYPT]).fetchall()
        self.assertEqual(sorted(flag for _, flag in pairs), [False, True, True])
        claims, inputs = {}, []
        for item, shared in pairs:
            if not shared:
                self.assertEqual(item["path"], "/usr/lib/libcrypt.so")
                self.assertTrue(item["sha256"].startswith("a24274b7"))
                self.assertEqual(self.other_abi["base_owner"], CRYPT)
                self.assertEqual(self.other_abi["base"]["sha256"], item["sha256"])
                self.assertEqual(self.other_abi["real"], item["real_path"])
            claims[item["real_path"]] = item["owner"]
            inputs.append(captured(dict(item, symlinks=parse(item["symlinks"]))))
        self.record(TARGET, "mixed.json", dict(LICENSE="MIT", USE="", RESTRICT=""), dict(
            argv0="ld", args=["-o", "mixed"], cwd=f"/var/tmp/portage/{TARGET}/work",
            exit=0, flavor="bfd", depfile=True, output="mixed", output_kind="exec",
            output_size=1, output_sha256="f" * 64, inputs=inputs,
        ), claims)
        _, evidence, gaps = self.cli(1)
        self.assertEqual(set(evidence["owners"]), {PAM})
        self.assertEqual([i["path"] for i in gaps["owners"][CRYPT]["inputs"] if i["issues"]],
                         ["/usr/lib/libcrypt.so"])

    def debug_store(self, folder, pins):
        # This shard counts sharing within the shard. Membership in the
        # root shared set is checked independently by extract.py.
        pack = "data/pack-00000.tar"
        for name in ("objects.parquet", "provenance.json", "recipes.json", pack):
            self.assertEqual(sha((folder / name).read_bytes()), pins[name])
        provenance = load(folder / "provenance.json")
        proof = load(self.work / "ownership.json")
        self.assertEqual(provenance["base_tar_sha256"], proof["base_tar_sha256"])
        self.assertEqual(provenance["source_release"], proof["sources"])
        pilot = load(self.mirror / "pilot/provenance.json")
        self.assertEqual(provenance["release_files"]["objects.parquet"],
                         pilot["release_files"]["objects.parquet"])
        recipes = {r["cpv"]: r for r in load(folder / "recipes.json")}
        for row in load(self.work / "base-recipes.json"):
            cpv = row["cpv"]
            self.assertEqual(recipes[cpv]["installed_ebuild_sha256"], row["ebuild_sha256"])
            for field in ("license", "use"):
                self.assertEqual(recipes[cpv][field], row["flags"][field.upper()])
            archives = [a for a in provenance["archives"] if a["cpv"] == cpv]
            self.assertEqual(archives, [dict(a, cpv=cpv, license=recipes[cpv]["license"])
                                        for a in row["archives"]])

        self.args.store = self.root / "debug-store"
        objects = owners.pq.ParquetFile(folder / "objects.parquet").read().to_pylist()
        index = owners.unique((o["sha256"], o) for o in objects)
        with tarfile.open(folder / pack, "r:") as archive:
            for digest, r in {i["sha256"]: i for i in self.inputs}.items():
                obj = index[digest]
                self.assertTrue(obj["release_match"])
                self.assertEqual(obj["owners"], [r["owner"]])
                self.assertEqual((obj["size"], obj["pack"]), (r["size"], pack))
                self.assertEqual(obj["member"], digest + ".zst")
                member = archive.getmember(obj["member"])
                self.assertTrue(member.isfile())
                self.assertEqual((member.offset_data, member.size),
                                 (obj["offset"], obj["stored_size"]))
                path = self.args.store / digest[:2] / obj["member"]
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(archive.extractfile(member).read())

    @unittest.skipUnless(os.getenv("PAM_DEBUG_LINKS"), "requires public debug tables and pack")
    def test_pilot_negative_and_public_debug_positives(self):
        cases = {}
        for folder, manifest, targets in [
            (self.mirror / "pilot", "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd",
             {"app-admin/fetchlog-1.6", "app-admin/genromfs-0.5.7"}),
            (Path(os.environ["PAM_DEBUG_LINKS"]),
             "e32c2e9c765993f51531310f8653cfc55591dbd2386d97cf2b64628cd99a5e4d",
             {"sys-process/fcron-3.4.1", "sys-apps/policycoreutils-3.11"}),
        ]:
            sums = bind.notices.checked(folder, "SHA256SUMS", manifest)
            pins = dict(line.split("  ")[::-1] for line in sums.decode().splitlines())

            if folder != self.mirror / "pilot":
                self.debug_store(folder, pins)
            tables = {}
            for name in ("packages.parquet", "invocations.parquet"):
                self.assertEqual(sha((folder / name).read_bytes()), pins[name])
                tables[name] = owners.pq.ParquetFile(folder / name).read().to_pylist()
            packages = {p["cpv"]: p for p in tables["packages.parquet"]}
            for r in tables["invocations.parquet"]:
                target = r["cpv"]
                if target not in targets:
                    continue
                hits = [i for i in r["inputs"] if i["owner"] in bind.BUILD]
                if folder == self.mirror / "pilot":
                    self.assertFalse(hits)
                elif not hits:
                    continue
                pkg = packages[target]
                self.assertTrue(pkg["build_ok"] and pkg["bfd_exit"] == 0)
                flags = {k.upper(): pkg[k] for k in ("license", "use", "restrict", "cflags", "cxxflags")}
                raw = {k: r[k] for k in ("argv0", "args", "cwd", "flavor", "exit", "output",
                                         "output_kind", "output_size", "output_sha256", "case_id")}
                raw.update(env=parse(r["env"]), inputs=[], depfile=True)
                for i in r["inputs"]:
                    self.assertFalse(i["response_file"])
                    entry = dict(path=i["path"], size=i["size"], sha256=i["sha256"])
                    if i["real_path"]:
                        entry.update(real=i["real_path"], symlinks=parse(i["symlinks"]))
                    raw["inputs"].append(entry)
                cases[r["case_id"]] = [(i["owner"], i["path"], i["sha256"]) for i in hits]
                self.record(target, r["case_id"] + ".json", flags, raw)
        draft, _, report = self.cli(0)
        self.assertEqual({r[1] for r in rows(draft)}, set(cases))
        self.assertEqual(len(cases), 10)
        actual = {cid: [] for cid in cases}
        for cpv, count in [(PAM, 11), (CRYPT, 5)]:
            info = report["owners"][cpv]
            self.assertEqual(info["status"], "matched")
            self.assertEqual(len(info["inputs"]), count)
            for use in info["inputs"]:
                self.assertTrue(use["store_checked"])
                actual[use["case_id"]].append((cpv, use["path"], use["sha256"]))
        for cid, paths in cases.items():
            self.assertCountEqual(actual[cid], paths)

        # The same installed packages are present in both pilot inventories.
        # They cannot yield a supplement without a selected shared input.
        pilot = [r for r in rows(draft) if not cases[r[1]]]
        self.assertEqual(len(pilot), 2)
        write_csv(self.args.candidates, pilot)
        self.args.out = self.root / "pilot-only"
        self.assertEqual(bind.stage(self.args), 1)
        self.assertEqual(load(self.args.out / "evidence.json")["owners"], {})


if __name__ == "__main__":
    unittest.main()
