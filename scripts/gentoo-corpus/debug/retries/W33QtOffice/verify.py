"""Verify the compile, provider identities, GNU links and DWARF without running outputs."""
from collections import Counter
import json
from pathlib import Path
import re
import sys
import tempfile
from types import SimpleNamespace

from elftools.elf.elffile import ELFFile

from stage import DEBUG, FOCUS, PDF, PLANS, QDIR, QPS, SUPPORT, TARGETS, VYM, check
import check_capture as gate
from check_capture import regular, require
import producer_gate
sys.path.insert(0, str(DEBUG.parent))
import replay


# Only final links count here. Build tools and incidental installed packages
# cannot stand in for the target libraries.
REQUIRED = {
    FOCUS: {"app-text/hunspell-1.7.2-r1", "dev-qt/qtmultimedia-6.11.3"},
    PDF: {"app-text/poppler-26.09.0", "dev-qt/qtsvg-6.11.3", "media-libs/libglvnd-1.7.0"},
    QDIR: {"dev-qt/qt5compat-6.11.3"},
    QPS: {"lxqt-base/liblxqt-2.4.0", "dev-libs/libqtxdg-4.4.0",
          "kde-frameworks/kwindowsystem-6.31.0", "x11-libs/libX11-1.8.14"},
    VYM: {"dev-qt/qtdeclarative-6.11.3", "dev-qt/qtsvg-6.11.3"},
}


def metadata(plan, root):
    cpv = plan["recipe"]["cpv"]
    gate.metadata(root, cpv, dict(CFLAGS=gate.DEFAULT, CXXFLAGS=gate.DEFAULT, LDFLAGS=gate.LDFLAGS))
    effective = json.loads(regular(root, "effective.json").read_bytes())
    require(effective["CHOST"] == "x86_64-pc-linux-gnu", "unexpected CHOST")
    archives = regular(root, "archives").read_text().split()
    locked = plan["recipe"]["archives"]
    require(archives == effective["A"].split() == [a["file"] for a in locked], "compile A mismatch")
    checksums = "".join(f"{a['sha256']}  {a['file']}\n" for a in locked)
    require(regular(root, "archives.sha256").read_text() == checksums, "archive SHA-256 mismatch")
    require(set(effective["USE"].split()) == set(plan["use"].split()), "target USE mismatch")
    installed = json.loads(regular(root, "records/installed.json").read_bytes())
    require(installed["target_distfiles"] == archives, "Portage archive mismatch")
    packages = {row["cpv"]: row for row in installed["packages"]}
    require(len(packages) == len(installed["packages"]), "duplicate installed package")
    if cpv == QPS:
        for name in SUPPORT:
            require(set(packages[name]["USE"].split()) == set(plan["support"][name]["use"].split()),
                    f"wrong build dependency {name}")
    for name, provider in plan["providers"].items():
        pkg = packages[name]
        require(all(pkg[k] == provider[k] for k in ("BINPKGMD5", "BUILD_TIME", "SLOT"))
                and set(pkg["USE"].split()) == set(provider["USE"].split()), f"wrong provider {name}")
    return effective, installed["input_owners"]


def check_producer(value):
    producer_gate.check_producer(value)
    levels = [flag for flag in value.split() if re.fullmatch(r"-g(?:gdb)?[0-3]?", flag)]
    require(levels[-1] == "-g", f"expected final -g, got {levels[-1]}")


def direct_producers(cpv, direct, objects):
    producers, macros = [], []
    for item in direct:
        for value in objects[item["sha256"]]["producers"]:
            check_producer(value)
            require(re.match(r"GNU C\+\+(17|20) 16\.2\.1 20260926 ", value),
                    f"unexpected compiler {value}")
            producers.append(value)
            if "-g3" in value.split():
                macros.append(item["path"])
    wanted = ["CMakeFiles/vym.dir/src/version.cpp.o"] if cpv == VYM else []
    require(macros == wanted, f"unexpected -g3 inputs {macros}")
    return producers


def final_elf(path, record, expected):
    require(path.stat().st_size == record["output_size"] and replay.sha256(path) == record["output_sha256"],
            "wrong final ELF")
    with path.open("rb") as stream:
        elf = ELFFile(stream)
        kind = {"exec": "ET_EXEC", "dyn": "ET_DYN"}[record["output_kind"]]
        require(elf["e_type"] == kind and elf["e_machine"] == "EM_X86_64"
                and elf.elfclass == 64 and elf.little_endian, "wrong ELF kind")
        executable = any(seg["p_type"] == "PT_INTERP" for seg in elf.iter_segments())
        require(executable != path.name.endswith(".so"), "wrong program or plugin type")
        sections = [s for s in elf.iter_sections() if s.name == ".debug_info"]
        require(len(sections) == 1 and sections[0]["sh_type"] == "SHT_PROGBITS"
                and sections[0].data_size, "empty or ambiguous final .debug_info")
        if any("-g3" in p.split() for p in expected):
            macro = elf.get_section_by_name(".debug_macro")
            require(macro and macro.data_size, "empty final .debug_macro")
        producers = []
        for cu in elf.get_dwarf_info(follow_links=False).iter_CUs():
            top = cu.get_top_DIE()
            abbrev = cu.get_abbrev_table().get_abbrev(top.abbrev_code)
            require(top.tag == "DW_TAG_compile_unit"
                    and sum(name == "DW_AT_producer" for name, _ in abbrev.iter_attr_specs()) == 1,
                    "wrong unit kind or ambiguous producer")
            producer = top.attributes["DW_AT_producer"].value.decode()
            check_producer(producer)
            producers.append(producer)
    require(producers and Counter(producers) == Counter(expected), "final producers differ from inputs")
    return dict(debug_info_bytes=sections[0].data_size, units=len(producers), producers=Counter(producers))


def select(root, cpv):
    links, excluded = {}, {}
    for path in sorted((root / "records/links-bfd").glob("*.json")):
        record = json.loads(regular(root, path.relative_to(root)).read_bytes())
        reason = gate.classify(record, cpv)
        if not reason and cpv == FOCUS and record["output"] == "resources/symbols/generate":
            reason = "build helper for optional symbols target"
        if reason:
            excluded[path.name] = dict(reason=reason, output=record["output"], exit=record["exit"])
            continue
        name = Path(record["output"]).name
        require(record["env"]["EBUILD_PHASE"] == "compile", "unexpected link phase")
        require(name in TARGETS[cpv] and name not in links, f"unexpected or duplicate link {name}")
        links[name] = (path.name, record)
    missing = set(TARGETS[cpv]) - links.keys()
    require(not missing, f"missing final links {sorted(missing)}")
    return links, excluded


def verify(plan, root):
    cpv = plan["recipe"]["cpv"]
    effective, owners = metadata(plan, root)
    records, excluded = select(root, cpv)
    links, cache, objects = {}, {}, {}
    with tempfile.TemporaryDirectory() as scratch:
        args = SimpleNamespace(scratch=Path(scratch), store=root / "store")
        for name, (file, record) in records.items():
            direct = gate.inspect_inputs(replay, args, record, cache, objects)
            expected = direct_producers(cpv, direct, objects)
            final = final_elf(regular(root, "final/" + name), record, expected)
            used = {owners.get(i.get("real", i["path"])) for i in record["inputs"]}
            links[name] = dict(record=file, case_id=gate.case_id(record), sha256=record["output_sha256"],
                               providers=sorted(plan["providers"].keys() & used),
                               direct_objects=direct, **final)
    missing = REQUIRED[cpv] | {"dev-qt/qtbase-6.11.3-r2"}
    for link in links.values():
        missing.difference_update(link["providers"])
    require(not missing, f"missing final link providers {sorted(missing)}")
    archives = {a["file"]: a["sha256"] for a in plan["recipe"]["archives"]}
    return dict(cpv=cpv, effective=effective, archives=archives,
                links=links, objects=objects, excluded=excluded)


if __name__ == "__main__":
    path = Path(sys.argv[1])
    plan = json.loads(path.read_bytes())
    check(path, PLANS[plan["recipe"]["cpv"]])
    report = verify(plan, Path(sys.argv[2]).resolve())
    print(json.dumps(report, indent=2, sort_keys=True))
