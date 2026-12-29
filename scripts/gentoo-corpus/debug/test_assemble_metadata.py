"""Offline assembly tests, with optional local public pilot round trip."""

import json
import os
import shutil
import tempfile
import unittest
from argparse import Namespace
from pathlib import Path

import assemble_metadata as a
import review_metadata as m
import review_notices as n
import validate as v
from test_validate_shard import manifest


def save(root, files):
    for name, data in files.items():
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    return {name: m.digest(data) for name, data in files.items()}


class Assembly(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        self.meta, self.stage, self.out = root / "meta", root / "draft", root / "public"
        self.cpv = cpv = "test/example-1"
        self.expression = expr = "|| ( GPL-3+ libstdc++ )"
        self.flags = {
            "CFLAGS": "-pipe -O0 -g",
            "CXXFLAGS": "-g -O0 -Wall",
            "RESTRICT": "",
            "LICENSE": expr,
            "USE": "",
            "LDFLAGS": "",
        }
        self.files = files = dict.fromkeys(a.PUBLIC, b"fixture")
        files["build/packages"] = cpv.encode()
        files["root-symlinks.json"] = m.encode(v.ROOT_LINKS)
        files["base-recipes.json"] = b"[]"
        self.pins = dict(
            v.PINS,
            template_revision=m.REVISION,
            flags="See effective CFLAGS and CXXFLAGS in recipes.json and build/compile.sh",
            build_sha256={k: m.digest(files[k]) for k in a.BUILD},
        )
        self.update()

        def source(name, data):
            return {"path": name, "sha256": save(root, {name: data})[name]}

        record = source(
            "test__example-1/records/links-bfd/link.json",
            m.encode({"inputs": [{"path": "x.o", "sha256": "a" * 64}]}),
        )
        owner = {
            "license": expr,
            "upstream": [source("COPYING", b"upstream")],
            "texts": {k: source(k, b"first\r\nlast\n") for k in ("GPL-3", "libstdc++")},
            "exceptions": ["private evidence"],
        }
        approved = {record["sha256"]: {"input_owners": {"x.o": cpv}}}
        evidence = root / "evidence"
        evidence.write_bytes(
            m.encode(
                {"owners": {cpv: owner}, "packages": {cpv: {"approved": approved}}}
            )
        )
        self.draft = n.review(
            Namespace(
                recipes=self.meta / "recipes.json",
                base_recipes=self.meta / "base-recipes.json",
                captures=root,
                sources=root,
                evidence=evidence,
                out=self.stage,
                public_part=None,
            )
        )
        self.assertEqual(self.draft["issues"], [])

    def update(self):
        self.files["recipes.json"] = m.encode(
            [{"cpv": self.cpv, "effective": self.flags}]
        )
        self.files["provenance.json"] = m.encode(self.pins)
        self.hashes = save(self.meta, self.files)

    def assemble(self):
        return a.assemble(self.meta, self.hashes, self.stage, self.draft, self.out)

    def reject(self):
        with self.assertRaises(ValueError):
            self.assemble()
        self.assertFalse(self.out.exists())

    def test_review_to_public(self):
        hashes = self.assemble()
        self.assertEqual(hashes.keys(), a.PUBLIC | self.draft["files"].keys())
        for name, digest in hashes.items():
            data = (self.out / name).read_bytes()
            self.assertEqual(m.digest(data), digest)
            self.assertNotIn(b"private evidence", data)
            if name not in ("provenance.json", "LICENSES.md"):
                self.assertEqual(digest, (self.hashes | self.draft["files"])[name])
        pins = json.loads((self.out / "provenance.json").read_bytes())
        self.assertIn("-O0 -g", pins.pop("flags"))
        self.assertEqual(pins, v.PINS)
        legal = (self.out / "LICENSES.md").read_text()
        self.assertIn("&#124;&#124;", legal)
        self.assertIn(f"| {self.cpv} | {self.expression} |", legal.splitlines())
        self.assertIn(v.PINS["tree"], legal)
        self.assertIs(self.draft["owners"][self.cpv]["redistributable"], False)
        with self.assertRaises(ValueError):
            self.assemble()

    def test_draft(self):
        for key, value in [
            ("issues", ["missing"]),
            ("uncovered", {"x": []}),
            ("review_required", False),
            ("owners", {}),
        ]:
            old = self.draft[key]
            self.draft[key] = value
            self.reject()
            self.draft[key] = old
        self.draft["owners"][self.cpv]["redistributable"] = True
        self.reject()

    def test_flags_and_pins(self):
        for value in ("-O2 -O0 -g", "-O0 -g3", "-O0 -g0 -g"):
            self.flags["CXXFLAGS"] = value
            self.update()
            self.reject()
        self.flags["CXXFLAGS"] = "-O0 -g"
        self.pins["tree"] = "0" * 40
        self.update()
        self.reject()
        self.pins["tree"] = v.PINS["tree"]
        self.files["build/run.sh"] = b"changed"
        self.update()
        self.reject()

    def test_missing_or_modified_text(self):
        name = "notices/libstdc++.txt"
        (self.stage / name).write_bytes(b"first")
        self.reject()
        del self.draft["files"][name]
        self.draft["owners"][self.cpv]["notices"].remove(name)
        self.reject()

    def test_paths(self):
        self.draft["files"]["notices/../evidence"] = "0" * 64
        self.reject()
        del self.draft["files"]["notices/../evidence"]
        path = self.meta / "build/run.sh"
        path.unlink()
        path.symlink_to("capture.sh")
        self.reject()


def pilot_reviews(root, pilot, sources, meta, stage):
    # Synthetic review inputs exercise the wire formats only. No original
    # capture records, installed RESTRICT evidence or approvals are available.
    targets = v.index(n.decode((pilot / "recipes.json").read_bytes()))
    installed = v.index(n.decode((pilot / "base-recipes.json").read_bytes()))
    cases = v.index(v.table(pilot, "invocations"))
    packages, owners = {}, {}
    for cpv, row in targets.items():
        folder = root / cpv.replace("/", "__")
        inputs = cases[cpv]["inputs"]
        record = m.encode({"inputs": inputs})
        save(
            folder,
            {
                "records/links-bfd/test.json": record,
                "status": b"0",
                "build.ns": b"1",
                "effective.json": m.encode(row["effective"]),
            },
        )
        review = {"input_owners": {item["path"]: item["owner"] for item in inputs}}
        packages[cpv] = {"cp": cases[cpv]["cp"], "approved": {m.digest(record): review}}
    selection = root / "selection"
    selection.write_bytes(
        m.encode({"packages": packages, "owners": list(targets | installed)})
    )
    recipes = pilot / "recipes.json"
    files = m.stage(
        Namespace(
            template=Path(os.environ["ASSEMBLY_TEMPLATE"]),
            build=pilot / "build",
            review=selection,
            captures=root,
            source_index=sources,
            recipes=[(v.file_hash(recipes), recipes)],
            base_recipes=[],
            release_packages=None,
            tree=Path(os.environ["ASSEMBLY_TREE"]),
            distfiles=root,
        )
    )
    hashes = save(meta, files)
    for cpv, row in (targets | installed).items():
        expression = row["effective" if cpv in targets else "flags"]["LICENSE"]
        key = cpv.replace("/", "__")
        # Preserve the entire concatenated upstream section as one byte string.
        data = (pilot / "notices" / (key + ".txt")).read_bytes()
        _, _, name, body = data.split(b"\n\n", 3)
        path = key + "/" + name.decode()
        upstream = {"path": path, "sha256": save(root, {path: body})[path]}
        texts = {}
        for term in expression.split():
            if term in ("||", "(", ")"):
                continue
            token = term if term.endswith("++") else term.removesuffix("+")
            name = f"notices/{token}.txt"
            digest = save(root, {name: (pilot / name).read_bytes()})[name]
            texts[token] = {"path": name, "sha256": digest}
        owners[cpv] = {
            "license": expression,
            "restrict": "",
            "upstream": [upstream],
            "texts": texts,
        }
    evidence = root / "evidence"
    evidence.write_bytes(m.encode({"packages": packages, "owners": owners}))
    draft = n.review(
        Namespace(
            recipes=meta / "recipes.json",
            base_recipes=meta / "base-recipes.json",
            captures=root,
            sources=root,
            evidence=evidence,
            out=stage,
            public_part=None,
        )
    )
    return hashes, draft


@unittest.skipUnless(os.getenv("ASSEMBLY_PILOT"), "needs local public pilot inputs")
class Pilot(unittest.TestCase):
    def test_public(self):
        pilot = Path(os.environ["ASSEMBLY_PILOT"])
        sources = Path(os.environ["ASSEMBLY_SOURCES"])
        sha = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
        counts = v.validate(pilot, sha, sources)
        self.assertEqual(
            counts, {"packages": 2, "cases": 2, "objects": 20, "direct": 2}
        )
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            meta, stage = root / "meta", root / "stage"
            hashes, draft = pilot_reviews(root, pilot, sources, meta, stage)
            out = root / "assembled"
            files = a.assemble(
                meta,
                hashes,
                stage,
                draft,
                out,
                "See build/capture.sh for the fetchlog MAKEFLAGS override.",
            )
            expected = {
                p.relative_to(pilot).as_posix() for p in (pilot / "notices").iterdir()
            }
            self.assertEqual(files.keys(), a.PUBLIC | expected | {"LICENSES.md"})
            for name in expected:
                self.assertEqual(files[name], v.file_hash(pilot / name))
            shard = root / "copy"
            shutil.copytree(pilot, shard)
            shutil.copytree(out, shard, dirs_exist_ok=True)
            manifest(shard)
            self.assertEqual(v.validate(shard, release_sources=sources), counts)


if __name__ == "__main__":
    unittest.main()
