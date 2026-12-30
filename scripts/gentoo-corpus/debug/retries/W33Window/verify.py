"""Verify the compile capture and inspect the linked files in the offline worker."""
from collections import Counter
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from types import SimpleNamespace

import check_capture as gate
import replay


def settings(root, plan):
    recipe = plan["recipe"]
    cpv = recipe["cpv"]
    gate.metadata(root, cpv, dict(CFLAGS=gate.DEFAULT, CXXFLAGS=gate.DEFAULT, LDFLAGS=gate.LDFLAGS))
    effective = json.loads(gate.regular(root, "effective.json").read_bytes())
    gate.require(effective["CHOST"] == "x86_64-pc-linux-gnu", "wrong CHOST")
    archive, = recipe["archives"]
    observed = gate.regular(root, "archives").read_text().splitlines()
    gate.require(observed and all(line.split() == [archive["file"]] for line in observed)
                 and effective["A"].split() == [archive["file"]], "wrong compile A")
    gate.require(sorted(effective["USE"].split()) == sorted(plan["use"].split()), "wrong USE")
    installed = json.loads(gate.regular(root, "records/installed.json").read_bytes())
    packages = {p["cpv"]: p for p in installed["packages"]}
    for name, dep in (plan["base_tools"] | plan["providers"]).items():
        actual = packages[name]
        gate.require(actual["BINPKGMD5"] == dep["BINPKGMD5"] and actual["SLOT"] == dep["SLOT"]
                     and actual["BUILD_TIME"] == dep["BUILD_TIME"]
                     and sorted(actual["USE"].split()) == sorted(dep["USE"].split()),
                     f"wrong provider {name}")
    for name, use in plan["support"].items():
        gate.require(sorted(packages[name]["USE"].split()) == sorted(use.split()), f"wrong USE for {name}")
    return effective


def select(root, cpv, outputs):
    links, excluded = {}, {}
    for path in sorted((root / "records/links-bfd").glob("*.json")):
        row = json.loads(gate.regular(root, path.relative_to(root)).read_bytes())
        reason = gate.classify(row, cpv)
        if reason == "configure probe":
            excluded[path.name] = reason
            continue
        gate.require(reason is None, f"{path.name}: {reason}")
        name = Path(row["output"]).name
        gate.require(row["env"].get("EBUILD_PHASE") == "compile" and name not in links,
                     f"unexpected phase or duplicate output {name}")
        links[name] = (path.name, row)
    gate.require(links and sorted(links) == outputs, f"wrong final links {sorted(links)}")
    return links, excluded


# Identify the individual compilation units, including prebuilt system code
# pulled in by ld. Get the three attributes from the CU DIE, never its children.
def unit_ids(path):
    proc = subprocess.run(["readelf", "-W", "-S", "-wi", "-wN", "--dwarf-depth=1", path],
                          capture_output=True, check=True, timeout=60, text=True)
    info = re.search(r"\]\s+\.debug_info\s+PROGBITS\s+\w+\s+\w+\s+([\da-fA-F]+)", proc.stdout)
    chunks = proc.stdout.split("(DW_TAG_compile_unit)")[1:]
    gate.require(not proc.stderr and info and int(info[1], 16) and chunks
                 and len(chunks) == proc.stdout.count("Compilation Unit @ offset"),
                 "missing or malformed compilation units")
    units = []
    for chunk in chunks:
        attrs = re.findall(r"DW_AT_(name|comp_dir|producer)\s*:\s*(?:\([^\n]*?\):?\s*)*([^\n]+)", chunk)
        row = dict(attrs)
        gate.require(len(attrs) == len(row) == 3, "ambiguous compilation unit")
        units.append((row["name"], row["comp_dir"], row["producer"]))
    return int(info[1], 16), units


def target_units(path, producers):
    # gate.dwarf has already checked every producer's last -O and debug switches.
    _, units = unit_ids(path)
    gate.require([p for _, _, p in units] == producers and all("-g" in p.split() for p in producers),
                 "missing literal -g or inconsistent producer")
    return units


def members(archive, scratch):
    """Check even the unselected rcfile.o. The remaining members must all link."""
    with archive.open("rb") as f:
        gate.require(f.read(8) == b"!<arch>\n", "expected an ordinary archive")
    names = subprocess.check_output(["ar", "t", archive], text=True).splitlines()
    gate.require(len(names) == len(set(names)), "ambiguous archive members")
    result, included = {}, []
    for name in names:
        gate.require(re.fullmatch(r"[\w+][\w.+-]*\.o", name), "unexpected member name")
        obj = scratch / "member.o"
        with obj.open("wb") as out:
            subprocess.run(["ar", "p", archive, name], stdout=out, check=True)
        length, producers = gate.dwarf(obj)
        units = target_units(obj, producers)
        selected = name != "rcfile.o"
        if selected:
            included.extend(units)
        result[name] = dict(sha256=replay.sha256(obj), debug_info_bytes=length,
                            producers=producers, linked=selected)
    return result, included


WEATHER = "x11-plugins/wmweather+-2.18-r1"
LIBC = "/usr/lib64/libc_nonshared.a"
LIBC_SHA = "c238b263af7146a7b99debbb442461e08a202d49a1698b7ac4047d10556de924"
ATEXIT_SHA = "5523c1a80662cacb4fc254bcf53b0c3cd943b638799989a9f619ea222271a8e0"


def glibc_unit(row, scratch):
    # Only wmweather+ calls atexit. Match the exact base member, including its
    # GCC 15 -O2 producer. A directory name alone cannot establish ownership.
    gate.require([i["sha256"] for i in row["inputs"] if i["path"] == LIBC] == [LIBC_SHA],
                 "wrong libc_nonshared.a")
    obj = scratch / "atexit.oS"
    with obj.open("wb") as out:
        subprocess.run(["ar", "p", scratch / LIBC_SHA, obj.name], check=True, stdout=out)
    gate.require(replay.sha256(obj) == ATEXIT_SHA, "wrong glibc member")
    _, (unit,) = unit_ids(obj)
    return unit


def match_units(expected, system, final):
    gate.require(Counter(expected + system) == Counter(final), "unmatched final compilation units")
    return [producer for name, directory, producer in final if (name, directory, producer) not in system]


def verify(root, plan, distfiles, *, capture=False):
    effective = settings(root, plan)
    cpv = plan["recipe"]["cpv"]
    archive, = plan["recipe"]["archives"]
    dist = gate.regular(distfiles, archive["file"])
    gate.require(replay.sha256(dist) == archive["sha256"], "wrong distfile SHA-256")
    links, excluded = select(root, cpv, plan["outputs"])
    objects, cache, results = {}, {}, []
    work = Path("/var/tmp/portage", cpv, "work")
    if capture:
        (root / "final").mkdir()
    with tempfile.TemporaryDirectory() as tmp:
        args = SimpleNamespace(scratch=Path(tmp), store=root / "store")
        for name, (record, row) in links.items():
            if capture:
                built = Path(row["cwd"], row["output"]).resolve(strict=True)
                gate.require(built.is_relative_to(work) and built.name == name, "wrong output path")
                shutil.copyfile(built, root / "final" / name)
            elf = gate.regular(root, "final/" + name)
            gate.require(replay.sha256(elf) == row["output_sha256"] and
                         elf.stat().st_size == row["output_size"], f"wrong final ELF {name}")
            direct = gate.inspect_inputs(replay, args, row, cache, objects)
            expected, archives, system = [], {}, []
            for item in direct:
                digest = item["sha256"]
                expected.extend(target_units(args.scratch / digest, objects[digest]["producers"]))
            if cpv == WEATHER:
                for item in row["inputs"]:
                    path = Path(row["cwd"], item["path"])
                    if path.suffix == ".a" and path.is_relative_to(work):
                        result, included = members(args.scratch / item["sha256"], args.scratch)
                        archives[item["path"]] = result
                        expected.extend(included)
                system.append(glibc_unit(row, args.scratch))
            length, units = unit_ids(elf)
            producers = match_units(expected, system, units)
            external = [dict(file=f, directory=d, producer=p, archive=LIBC, sha256=LIBC_SHA,
                             member="atexit.oS", member_sha256=ATEXIT_SHA) for f, d, p in system]
            results.append(dict(output=name, record=record, sha256=row["output_sha256"],
                                direct_objects=direct, archives=archives, system=external,
                                producers=producers,
                                debug_info_bytes=length))
    return dict(cpv=cpv, effective=effective, links=results, excluded=excluded, objects=objects)


if __name__ == "__main__":
    root = Path("/corpus")
    evidence = verify(root, json.loads(Path("/seed/plan.json").read_bytes()),
                      Path("/var/cache/distfiles"), capture=True)
    with (root / "evidence.json").open("x") as f:
        json.dump(evidence, f, indent=2, sort_keys=True)
    print(evidence["cpv"], evidence["effective"]["A"], len(evidence["links"]), "links,",
          len(evidence["objects"]), "direct objects")
