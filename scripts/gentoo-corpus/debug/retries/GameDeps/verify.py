"""Check successful game links and their direct compilation units, without execution."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from check_capture import DEFAULT, LDFLAGS, classify, dwarf, regular, require


def metadata(root, plan):
    cpv = plan["cpv"]
    require(regular(root, "status").read_text().strip() == "0", "compile failed")
    installed = json.loads(regular(root, "records/installed.json").read_bytes())
    require(installed["target"] == cpv, "target mismatch")
    packages = {p["cpv"]: p for p in installed["packages"]}
    for name, dep in (plan["base"] | plan["objects"]).items():
        p = packages[name]
        require(p["BINPKGMD5"] == dep["md5"] and set(p["USE"].split()) == set(dep["use"].split()),
                f"wrong provider {name}")
    effective = json.loads(regular(root, "effective.json").read_bytes())
    archives = sorted(a["file"] for a in plan["archives"])
    require(archives and sorted(effective["A"].split()) == archives
            and sorted(regular(root, "archives").read_text().split()) == archives, "archive mismatch")
    require(set(effective["USE"].split()) == set(plan["use"].split()), "USE mismatch")
    require(effective["LDFLAGS"].split() == LDFLAGS.split(), "LDFLAGS mismatch")
    for key in ("CFLAGS", "CXXFLAGS"):
        flags = effective[key].split()
        expected = DEFAULT.split()
        if key != "CFLAGS" or not cpv.startswith("games-puzzle/amoebax-"):
            expected.extend(plan.get("compat", "").split())
        if cpv == "games-emulation/gnuboy-1.0.3-r4":
            expected.append("-fno-strict-aliasing")
        if key == "CFLAGS":
            if cpv == "games-strategy/dopewars-1.6.2-r1":
                expected.append("-std=gnu17")
            if cpv == "games-emulation/gngb-20060309-r2":
                expected.append("-std=gnu89")
        require(flags == expected, f"unexpected {key}: {flags}")


def inspect(root, digest):
    require(re.fullmatch("[a-f0-9]{64}", digest), "bad digest")
    blob = regular(root, f"store/{digest[:2]}/{digest}.zst")
    with tempfile.NamedTemporaryFile() as obj:
        subprocess.run(["zstd", "-dc", blob], stdout=obj, check=True)
        obj.seek(0)
        require(hashlib.file_digest(obj, "sha256").hexdigest() == digest, "corrupt input")
        return dwarf(obj.name)[1]


def verify(root, plan):
    metadata(root, plan)
    cpv = plan["cpv"]
    game = re.split("-[0-9]", cpv.split("/")[1], 1)[0]
    required = {"maelstrom": {"Maelstrom", "Maelstrom-netd"}, "xbomber": {"bomber", "matcher"},
                "generator": {"generator-sdl"}, "gnuboy": {"sdlgnuboy"}}.get(game, {game})
    outputs = {}
    producers = {}
    for file in sorted((root / "records/links-bfd").glob("*.json")):
        record = json.loads(regular(root, file.relative_to(root)).read_bytes())
        name = Path(record["output"]).name
        if name not in required or classify(record, cpv):
            continue
        direct = {}
        for item in record["inputs"]:
            path = Path(item["path"])
            if path.suffix == ".o" and (not path.is_absolute() or str(path).startswith(("/var/tmp/", "/tmp/"))):
                digest = item["sha256"]
                if digest not in producers:
                    producers[digest] = inspect(root, digest)
                direct[str(path)] = digest
        require(direct, f"missing direct inputs for {name}")
        outputs[name] = dict(sha256=record["output_sha256"], objects=direct, record=file.name)
    require(required == outputs.keys(), f"missing links {required - outputs.keys()}")
    return dict(cpv=cpv, links=outputs, producers=producers)


if __name__ == "__main__":
    directory = Path(sys.argv[2]).resolve()
    result = verify(directory, json.loads(Path(sys.argv[1]).read_bytes()))
    if "--json" in sys.argv:
        print(json.dumps(result, sort_keys=True))
    else:
        print(result["cpv"], sorted(result["links"]), len(result["producers"]), "verified direct objects")
