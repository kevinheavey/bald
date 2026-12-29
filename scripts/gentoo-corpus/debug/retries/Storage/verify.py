"""Inspect raw Storage records and DWARF without replaying or running outputs."""
import json
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace

from retry import FLAGS, HERE, LOCK

sys.path.insert(0, str(HERE.parents[1]))
sys.path.insert(0, str(HERE.parents[2]))
import check_capture as gate
import replay

# Extracted from the corresponding locked GPKG image archives.
LIBRARIES = {
    "sys-libs/db-5.3.28-r11": "f957e8ddbb6482f019cc9268f0c5ef1fe2a15b40a811a9dc08081aeb4f2b5c75",
    "dev-db/tokyocabinet-1.4.48-r3": "99f721360dc961f35a5507a00ef997305a8a7da5cb8b0d2daed14ce6ca5979dd",
}
OUTPUTS = {
    "dev-db/libiodbc-3.52.15-r1": {"libiodbc.so.2.1.30", "libiodbcinst.so.2.1.30",
                                   "iodbctest", "iodbctestw"},
    "mail-filter/spamprobe-1.4d-r3": {"spamprobe"},
    "sys-apps/duc-1.4.5": {"duc"},
}


def check_metadata(root, cpv):
    recipe = LOCK[cpv]
    status = gate.regular(root, "status").read_text().strip()
    installed = json.loads(gate.regular(root, "records/installed.json").read_bytes())
    gate.require(status == "0" and installed["target"] == cpv, "wrong target or failed compile")
    effective = json.loads(gate.regular(root, "effective.json").read_bytes())
    archives = gate.regular(root, "archives").read_text().strip()
    gate.require(archives == effective["A"] == recipe["archive"]["file"], "wrong compile A")
    use = set(recipe["release_use"].split())
    if cpv.startswith("mail-filter/"):
        use.add("berkdb")
    gate.require(set(effective["USE"].split()) == use, "wrong target USE")
    gate.require(effective["LDFLAGS"] == gate.LDFLAGS, "wrong linker flags")
    for key in ("CFLAGS", "CXXFLAGS"):
        gate.require(effective[key] == FLAGS[cpv], f"wrong {key}")
    if dep := recipe.get("binary"):
        package, = [p for p in installed["packages"] if p["cpv"] == dep["cpv"]]
        gate.require(package["BINPKGMD5"] == dep["md5"] and
                     set(package["USE"].split()) == set(dep["use"].split()), "wrong binary")
    return effective, installed["input_owners"]


def verify(root, cpv):
    effective, owners = check_metadata(root, cpv)
    links = root / "records/links-bfd"
    objects, outputs, excluded, cache = {}, {}, {}, {}
    with tempfile.TemporaryDirectory() as tmp:
        args = SimpleNamespace(store=root / "store", scratch=Path(tmp))
        for file in sorted(links.glob("*.json")):
            record = json.loads(gate.regular(root, file.relative_to(root)).read_bytes())
            if reason := gate.classify(record, cpv):
                excluded[file.name] = reason
                continue
            gate.require(record["env"]["EBUILD_PHASE"] == "compile", "unexpected phase")
            name = Path(record["output"]).name
            gate.require(name in OUTPUTS[cpv] and name not in outputs, f"unexpected output {name}")
            direct = gate.inspect_inputs(replay, args, record, cache, objects)
            if dep := LOCK[cpv].get("binary"):
                gate.require(any(item["sha256"] == LIBRARIES[dep["cpv"]] and
                                 owners.get(item.get(key)) == dep["cpv"]
                                 for item in record["inputs"] for key in ("path", "real")),
                             "missing binary dependency in final link")
            if name == "duc":
                gate.require(any(owners.get(item["path"]) == "sys-libs/ncurses-6.5_p20251220"
                                 for item in record["inputs"]), "missing base ncurses")
            outputs[name] = dict(record=file.name, sha256=record["output_sha256"], direct=direct)
    gate.require(outputs.keys() == OUTPUTS[cpv], f"missing outputs {OUTPUTS[cpv] - outputs.keys()}")
    for obj in objects.values():
        for producer in obj["producers"]:
            gate.require("-g" in producer.split(), "missing explicit -g in producer")
    return dict(cpv=cpv, replay="not run", effective=effective, outputs=outputs,
                objects=objects, excluded=excluded)


if __name__ == "__main__":
    cpv, path = sys.argv[1:]
    root = Path(path).resolve(strict=True)
    report = verify(root, cpv)
    with (root / "storage.json").open("x") as out:
        json.dump(report, out, indent=2, sort_keys=True)
    print(cpv, len(report["outputs"]), "raw links,", len(report["objects"]),
          "direct objects,", len(report["excluded"]), "excluded")
