"""Compare the older Expat debug target with the release without assigning roles."""

import io
import posixpath
from pathlib import Path

from elftools.elf.elffile import ELFFile

import role_evidence
from base_evidence import require, sha
from expat_index import member, query
from expat_installed import LIB, elf_info
from expat_sources import CPV, PF, ROOT
from review_notices import decode, unique

PART = ROOT + "gentoo-debug/pilot-20261228/libraries/"
SUM = "1855283525422cca1a4cb7dda2da7edbfc2b3834df152107b0d99818d029e3c5"


def unit(raw, obj, files):
    elf = ELFFile(io.BytesIO(raw))
    require(
        elf["e_type"] == "ET_REL"
        and elf["e_machine"] == "EM_X86_64"
        and obj["dwarf"]
        and elf.get_section_by_name(".debug_info").data_size == obj["debug_info_bytes"],
        "debug object mismatch",
    )
    dwarf = elf.get_dwarf_info()
    [cu] = dwarf.iter_CUs()
    attrs = cu.get_top_DIE().attributes
    producer = attrs["DW_AT_producer"].value.decode()
    require(cu["version"] == 5 and {"-O0", "-g"} <= set(producer.split()), "debug producer")
    # Gentoo copies the source to a sibling directory ending in w for XML_UNICODE.
    prefix = f"/var/tmp/portage/{CPV}/work/"

    def original(path):
        root, _, name = posixpath.normpath(path).removeprefix(prefix).partition("/")
        require(root in (PF, PF + "w") and name in files, f"unmapped compilation path {path}")
        return name

    path = attrs["DW_AT_name"].value.decode()
    src = original(path)
    table = dwarf.line_program_for_CU(cu)
    local = set()
    for item in table["file_entry"]:
        folder = table["include_directory"][item.dir_index].decode()
        file = posixpath.join(folder, item.name.decode())
        if file.startswith(prefix):
            local.add(original(file))
    require(src in local, "compilation unit absent from line table")
    return dict(
        source=src,
        wide=path.startswith(prefix + PF + "w/"),
        producer=producer,
        line_members={name: sha(files[name]) for name in sorted(local)},
    )


def debug_target(release, pins, dist, files, target, links):
    manifest = release.file(PART, "SHA256SUMS", SUM)
    release.hashes[PART] = unique(
        line.split("  ", 1)[::-1] for line in manifest.read_text().splitlines()
    )

    def rows(table, columns="*", predicate="cpv=?"):
        path = release.file(PART, table + ".parquet")
        return query(path, f"SELECT {columns} FROM read_parquet(?) WHERE {predicate}", CPV)

    provenance = decode(release.file(PART, "provenance.json").read_bytes())
    require(
        all(
            provenance[key] == pins[key]
            for key in (
                "tree",
                "tree_archive_sha256",
                "base_tar_sha256",
                "linker_sha256",
                "profile",
            )
        ),
        "different debug base or tree",
    )
    [package] = rows("packages")
    require(
        rows("sources") == [dict(dist, cpv=CPV, license="MIT")]
        and package["ebuild_sha256"] == target["ebuild_sha256"]
        and package["source_sha256"] == dist["sha256"]
        and package["tree_commit"] == pins["tree"]
        and package["build_ok"]
        and package["configuration"] == "debug"
        and package["bfd_exit"] == 0
        and all(package[k] == target["flags"][k.upper()] for k in ("license", "restrict", "use"))
        and release.hashes[PART]["notices/" + PF + "-COPYING.txt"] == sha(files["COPYING"]),
        "debug source or package mismatch",
    )
    cases = rows(
        "invocations",
        "cpv,case_id,cwd,output,output_kind,exit,role,flavor,inputs,output_sha256,output_build_id",
    )
    wanted = {CPV: {Path(c["output"]).name for c in cases}}
    exact = role_evidence.release_index((dict(r, cpv=CPV) for r in links), wanted)
    hints = []
    inputs = set()
    for case in sorted(cases, key=lambda c: c["case_id"]):
        require(case["flavor"] == "bfd" and case["exit"] == 0, "unexpected debug link")
        local = unique((i["path"], i["sha256"]) for i in case.pop("inputs") if i["owner"] == CPV)
        inputs.update(local.values())
        case["published_role"] = case.pop("role")
        hints.append(dict(role_evidence.suggest(case, exact, {}), local_inputs=local))
    require(len(cases) == package["cases"], "incomplete debug cases")
    pack = "data/pack-00000.tar"
    data = release.file(PART, pack).read_bytes()
    objects = unique(
        (r["sha256"], r) for r in rows("objects", predicate="list_contains(owners, ?)")
    )
    require(objects.keys() == inputs, "incomplete debug objects")
    units = {}
    [link] = [c for c in cases if c["output"] == ".libs/" + Path(LIB).name]
    for digest, row in objects.items():
        require(row["pack"] == pack and row["member"] == digest + ".zst", "wrong debug pack")
        raw = member(row, data, 0)
        if row["direct_object"]:
            units[digest] = unit(raw, row, files)
        else:
            require(
                digest == link["output_sha256"]
                and elf_info(raw)["build_id"] == link["output_build_id"],
                "unexpected local DSO",
            )
    return dict(
        part=PART,
        manifest_sha256=SUM,
        pack_sha256=sha(data),
        package=package,
        release=provenance["release"],
        source_release=provenance["source_release"],
        hints=hints,
        units=units,
    )
