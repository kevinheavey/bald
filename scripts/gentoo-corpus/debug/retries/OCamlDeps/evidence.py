"""Screen successful offline retries. Never execute a captured input."""
import json
from pathlib import Path
import sys
import tarfile
import tempfile
from types import SimpleNamespace

from retry import HERE, LOCK

sys.path.insert(0, str(HERE.parents[1]))
sys.path.insert(0, str(HERE.parents[2]))
import check_capture as gate
import replay


def archives(recipe, effective, observed):
    expected = [recipe["archive"]["file"]]
    gate.require(effective["A"].split() == observed.split() == expected, "archive mismatch")
    gate.require(effective["USE"].split() == recipe["use"].split(), "USE mismatch")


def unpack(raw, root):
    with tarfile.open(raw) as src:
        for member in src:
            if member.isdir():
                continue
            path = Path(member.name)
            gate.require(member.isfile() and not path.is_absolute() and ".." not in path.parts,
                         "unsafe capture entry")
            dest = root / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            with dest.open("xb") as f:
                f.write(src.extractfile(member).read())


def screen(dest, work):
    cpv = dest.name.replace("__", "/")
    recipe = LOCK["packages"][cpv]
    root = work / "capture"
    unpack(dest / "raw.tar", root)
    flags = gate.metadata(root, cpv, dict(CFLAGS=gate.DEFAULT, CXXFLAGS=gate.DEFAULT,
                                          LDFLAGS=recipe["ldflags"]))
    effective = json.loads((root / "effective.json").read_bytes())
    archives(recipe, effective, (root / "archives").read_text())
    installed = json.loads((root / "records/installed.json").read_bytes())
    gate.require(installed["target_distfiles"] == effective["A"].split(), "collector A mismatch")
    packages = {row["cpv"]: row for row in installed["packages"]}
    gate.require(len(packages) == 304 + len(recipe["dependencies"]), "unexpected VDB size")
    for key in recipe["dependencies"]:
        dep = LOCK["objects"][key]
        gate.require(packages[key]["USE"] == dep["use"] and
                     packages[key]["BINPKGMD5"] == dep["archive_md5"], f"wrong dependency {key}")
    args = SimpleNamespace(store=root / "store", scratch=work)
    cache, producers, links = {}, {}, []
    for path in sorted((root / "records/links-bfd").glob("*.json")):
        rec = json.loads(path.read_bytes())
        link = dict(output=rec["output"], case=gate.case_id(rec))
        reason = gate.classify(rec, cpv)
        if not reason:
            try:
                link["direct"] = gate.inspect_inputs(replay, args, rec, cache, producers)
            except ValueError as exc:
                reason = str(exc)
                if not reason.startswith(("missing or malformed DWARF", "non-debug DWARF",
                                          "no direct debug objects")):
                    raise
        link["excluded"] = reason
        links.append(link)
    return dict(cpv=cpv, flags=flags, archives=effective["A"], links=links, objects=producers)


def main(dest):
    with tempfile.TemporaryDirectory() as tmp:
        report = screen(dest, Path(tmp).resolve())
    (dest / "evidence.json").write_text(json.dumps(report, indent=2) + "\n")
    links = report["links"]
    print(report["cpv"], len(links), "links,", sum(not r["excluded"] for r in links), "candidates")


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        main(Path(arg))
