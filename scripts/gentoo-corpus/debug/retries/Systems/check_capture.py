"""Inspect raw final link inputs. This does not run a replay."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from retry import LOCK

CRON = "app-admin/cronlocker-0.5.0"
SYNC = "app-admin/lsyncd-2.3.1"
PROXY = "sys-apps/ucspi-proxy-1.1-r1"
TARGETS = {
    SYNC: {"lsyncd"},
    PROXY: {"ucspi-proxy" + suffix for suffix in ("", "-http-xlate", "-imap", "-log", "-pop3")},
    CRON: {"cronlocker"},
}


def check_producer(line):
    tokens = line.split()
    opts = [t for t in tokens if t.startswith("-O")]
    if opts != ["-O0"] or "-g" not in tokens or "-g0" in tokens:
        raise ValueError(f"unexpected producer: {line}")


def producers(root, digest):
    if not re.fullmatch("[0-9a-f]{64}", digest):
        raise ValueError("invalid object digest")
    blob = root / "store" / digest[:2] / (digest + ".zst")
    with tempfile.NamedTemporaryFile() as f:
        subprocess.run(["zstd", "-dc", blob], check=True, stdout=f)
        f.seek(0)
        if hashlib.file_digest(f, "sha256").hexdigest() != digest:
            raise ValueError(f"corrupt input {digest}")
        info = subprocess.check_output(
            ["readelf", "-wN", "-wi", "--dwarf-depth=1", f.name], text=True, errors="replace"
        )
    result = []
    for unit in info.split("DW_TAG_compile_unit")[1:]:
        producer = re.search(r"DW_AT_producer\s*:\s*(.+)", unit)
        name = re.search(r"DW_AT_name\s*:\s*(.+)", unit)
        if not producer or not name:
            raise ValueError(f"incomplete DWARF in {digest}")
        result.append((name[1], producer[1]))
    return result


def expected_inputs(cpv, target):
    if cpv == SYNC:
        return {name + ".c.o" for name in ("lsyncd", "defaults", "runner", "inotify")}
    if cpv == CRON:
        return {"go.o", *(f"{i:06}.o" for i in range(21))}
    kind = target.removeprefix("ucspi-proxy").lstrip("-") or "null"
    names = {target + ".o", kind + "-filter.o", "ucspi-proxy.a"}
    if kind in ("imap", "pop3"):
        names.update(("relay-filter.o", "auth-lib.o"))
    return names


def check_units(cpv, path, units):
    if not units:
        raise ValueError(f"missing producer in {path}")
    if cpv == CRON and path == "go.o":
        main = [line for name, line in units if name == "main"]
        if not main or not all(line.startswith("Go cmd/compile go1.27.4; -N -l ") for line in main):
            raise ValueError("Go main lacks -N -l")
        for name, line in units:
            if line.startswith("Go cmd/compile go1.27.4; -N -l "):
                continue
            # Go forces optimization for parts of its runtime even with all=-N.
            if not ((name == "runtime" or name.startswith("internal/"))
                    and line.startswith("Go cmd/compile go1.27.4; -l ")):
                raise ValueError(f"unexpected Go producer for {name}: {line}")
        return
    if cpv == CRON and path == "000008.o":
        if len(units) != 1 or "gcc_amd64.S" not in units[0][0] or "GNU AS" not in units[0][1]:
            raise ValueError("unexpected assembly input")
        return
    if path == "ucspi-proxy.a" and len(units) != 3:
        raise ValueError("incomplete archive producers")
    for _, line in units:
        check_producer(line)


def inspect_links(cpv, records, read):
    selected = {}
    evidence = {}
    for record in records:
        env = record["env"]
        if (record["exit"] or not record.get("output_sha256")
                or env.get("EBUILD_PHASE") != "compile"
                or f"{env.get('CATEGORY')}/{env.get('PF')}" != cpv):
            continue
        target = Path(record["output"]).name
        if cpv == CRON:
            if not re.fullmatch(rf"/var/tmp/portage/{re.escape(cpv)}/temp/go-build[0-9]+/b001/exe/a\.out",
                                record["output"]):
                continue
            target = "cronlocker"
        if target not in TARGETS[cpv]:
            continue
        if target in selected:
            raise ValueError(f"duplicate {target}")
        inputs = {}
        for item in record["inputs"]:
            path = Path(item["path"])
            if path.suffix not in {".o", ".a"}:
                continue
            if path.is_absolute() and not path.is_relative_to(Path("/var/tmp/portage") / cpv):
                continue
            digest = item["sha256"]
            if path.name in inputs:
                raise ValueError(f"duplicate input {path.name}")
            inputs[path.name] = digest
            if digest not in evidence:
                evidence[digest] = read(digest)
            check_units(cpv, path.name, evidence[digest])
        if inputs.keys() != expected_inputs(cpv, target):
            raise ValueError(f"wrong objects for {target}: {sorted(inputs)}")
        selected[target] = {"output": record["output_sha256"], "inputs": inputs}
    if selected.keys() != TARGETS[cpv]:
        raise ValueError(f"missing links: {TARGETS[cpv] - selected.keys()}")
    return {"cpv": cpv, "raw_links": selected, "producers": evidence}


def verify(root):
    cpv = json.loads((root / "retry.json").read_text())["source"]["cpv"]
    recipe = LOCK["packages"][cpv]
    effective = json.loads((root / "effective.json").read_text())
    flags = "-O0 -g -pipe"
    if effective["CFLAGS"] != flags + (" -std=gnu17" if cpv == PROXY else "") or effective["CXXFLAGS"] != flags:
        raise ValueError("wrong effective debug flags")
    archive = Path(recipe["source"]["file"]).name
    if effective["A"] != archive or (root / "archives").read_text().strip() != archive:
        raise ValueError("wrong compile archive list")
    if (root / "status").read_text().strip() != "0":
        raise ValueError("compile failed")
    if set(effective["USE"].split()) != set(recipe["use"].split()):
        raise ValueError(f"wrong USE: {effective['USE']}")
    installed = json.loads((root / "records/installed.json").read_text())
    packages = {p["cpv"]: p for p in installed["packages"]}
    for name in recipe["dependencies"]:
        dep = LOCK["objects"][name]
        if (packages[name]["BINPKGMD5"] != dep["md5"]
                or set(packages[name]["USE"].split()) != set(dep["use"].split())):
            raise ValueError(f"wrong dependency: {name}")
    if cpv == CRON and "cp $WORK/b001/exe/a.out cronlocker" not in (root / "build.log").read_text().splitlines():
        raise ValueError("missing Go output copy")
    records = [json.loads(path.read_text()) for path in (root / "records/links-bfd").glob("*.json")]
    return inspect_links(cpv, records, lambda digest: producers(root, digest))


if __name__ == "__main__":
    for directory in sys.argv[1:]:
        print(json.dumps(verify(Path(directory)), indent=2))
