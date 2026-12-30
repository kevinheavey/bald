"""Corroborate the published GNU ld rows without changing their roles."""

import posixpath
import re
from pathlib import Path

import pyarrow.parquet as pq

import role_evidence
from producer_gate import check_producer
from review_owners import dataset, parse, require, sha, unique
from shared_inputs.Flex.recover_flex import SOURCE, TREE
from shared_inputs.W36Bg.bg_installed import (
    DEP, LIB, REAL, STATIC, defined, elf, pack_object, static_libraries,
)
from shared_inputs.W36Bg.bg_release import BCRON, KEYS, TARGET, uses
from shared_inputs.W36Bg.bg_sources import CPV, DIST, EBUILD, LICENSE, USE, rows

CONSUMER = "sys-process/bcron-0.11"


def debug_part(release, base, source, flags, data):
    (dist,) = rows(release, base, "sources")
    (terms,) = rows(release, base, "licenses")
    original = source["source"]
    require(dist == dict(original, file=DIST, url=SOURCE + original["file"])
            and terms["license"] == LICENSE and terms["license_variants"] == [LICENSE]
            and "input" in terms["uses"], "debug source mismatch")
    (recipe,) = [r for r in parse(release.file(base, "recipes.json").read_bytes())
                 if r["cpv"] == CPV]
    tree = source["files"]
    require(recipe["ebuild_sha256"] == tree[EBUILD] and recipe["license"] == LICENSE,
            "debug recipe mismatch")
    if base == TARGET:
        (pkg,) = rows(release, base, "packages")
        require(pkg["build_ok"] and pkg["cases"] == 7 and pkg["bfd_exit"] == 0
                and pkg["cflags"] == pkg["cxxflags"] == "-O0 -g -pipe" and pkg["use"] == USE
                and pkg["license"] == LICENSE and pkg["restrict"] == ""
                and pkg["source_sha256"] == dist["sha256"] and pkg["tree_commit"] == TREE
                and recipe["archives"] == [DIST]
                and recipe["ebuild"] == f"https://github.com/gentoo/gentoo/blob/{TREE}/" + EBUILD[7:]
                and {k: v.strip() for k, v in recipe["flags"].items()} == {
                    "CFLAGS": pkg["cflags"], "CXXFLAGS": pkg["cxxflags"], "RESTRICT": "",
                    **{k: flags[k] for k in ("LICENSE", "INHERITED", "CHOST", "USE", "LDFLAGS")},
                }
                and recipe["manifest_sha256"] == source["tree_manifest_sha256"]
                and recipe["eclasses"] == {k: v for k, v in tree.items() if "/eclass/" in k}
                and {r["path"]: r["sha256"] for r in recipe["recipe_files"]}
                == {k: v for k, v in tree.items() if "/files/" in k}, "target recipe mismatch")
    else:
        (pkg,) = rows(release, base, "packages", CONSUMER)
        effective = parse(release.file(base, "effective.json").read_bytes())[CONSUMER]["effective"]
        roots = parse(release.file(base, "root-symlinks.json").read_bytes())
        require(pkg["build_ok"] and pkg["cases"] == 6 and pkg["bfd_exit"] == 0
                and pkg["tree_commit"] == TREE and pkg["cflags"] == pkg["cxxflags"] == "-O0 -g -pipe"
                and all(effective[k] == pkg[k.lower()] for k in (
                    "CFLAGS", "CXXFLAGS", "LDFLAGS", "LICENSE", "RESTRICT", "USE"
                )) and {"link": "/lib64", "target": "usr/lib64"} in roots, "bcron debug metadata")
        expected = {k.removeprefix("gentoo/"): v for k, v in tree.items()
                    if not k.endswith("metadata.xml")}
        expected["dev-libs/bglibs/Manifest"] = source["tree_manifest_sha256"]
        require(recipe["role"] == "linked input" and recipe["use"] == USE
                and recipe["ebuild"] == EBUILD[7:]
                and recipe["tree"] == TREE and recipe["checksums"] == expected
                and all(flags[k] == v for k, v in recipe["build"].items()), "bcron recipe mismatch")

    pack = "data/pack-00000.tar"
    buf = release.file(base, pack).read_bytes()
    objs = pq.read_table(release.file(base, "objects.parquet")).to_pylist()
    entries = unique((o["sha256"], o) for o in objs if CPV in o["owners"])
    blobs = {}
    for key, obj in entries.items():
        require(obj["owners"] == [CPV] and obj["pack"] == pack and obj["member"] == key + ".zst"
                and obj["release_match"] == (base == BCRON), "unexpected debug object")
        blobs[key] = pack_object(buf, obj)
        if base == BCRON:
            require(key in (LIB, STATIC) and blobs[key] == data[key], "bcron release mismatch")
    links = rows(release, base, "invocations", CPV if base == TARGET else CONSUMER)
    observed = {i["sha256"] for r in links for i in r["inputs"] if i["owner"] == CPV}
    require(observed == entries.keys() and all(
        r["exit"] == 0 and r["replay_status"] == "identical" and r["flavor"] == "bfd"
        and r["role"] == "build-internal" and r["configuration"] == "debug" for r in links
    ), "unexpected debug cases")
    for row in links:
        # case_id combines the input and response-file lists and sorts them.
        # Parquet already combines the two lists. Preserve the public key even
        # when these exported fields cannot reproduce the original identity.
        restored = dataset.case_id(dict(row, env=parse(row["env"])))
        row["restored_case_id"] = restored
        row["case_id_matches"] = restored == row["case_id"]
    return links, entries, blobs


def role_hint(row, index):
    case = {key: row[key] for key in role_evidence.COLUMNS}
    # suggest() receives only the candidate's identity and output information.
    # The published debug role is never an input to its own suggestion.
    return role_evidence.suggest(case, index, {})


def rules(files):
    make = files["Makefile"].decode().splitlines()
    libraries = {}
    for line in make:
        if ".la: makeshlib " in line:
            name, objects = line.split(".la: makeshlib ", 1)
            libraries[name] = [n.removesuffix(".lo") + ".o" for n in objects.split()]
    require(len(libraries["libbg"]) == 354 and b"l:::755::libbg.la" in files["INSTHIER"]
            and b"libbg-cli.a:.libs/libbg-cli.a" in files["INSTHIER"], "unexpected install rules")
    return libraries


def unit(path, optimized, debug, entry, sources, cwd):
    name = path.replace("/.libs/", "/").removesuffix(".o") + ".c"
    rel = elf(optimized, "rel")
    filenames = [s.name for s in rel.get_section_by_name(".symtab").iter_symbols()
                 if s["st_info"]["type"] == "STT_FILE"]
    require(filenames == [Path(name).name], f"STT_FILE mismatch {path}")
    obj = elf(debug, "rel")
    section = obj.get_section_by_name(".debug_info")
    # g09's index gives the uncompressed size. sh_size is the compressed size.
    require(entry["direct_object"] and entry["dwarf"] and section
            and len(section.data()) == entry["debug_info_bytes"], f"bad debug size {path}")
    (cu,) = obj.get_dwarf_info(follow_links=False).iter_CUs()
    die = cu.get_top_DIE()
    producer = die.attributes["DW_AT_producer"].value.decode()
    check_producer(producer)
    require(die.attributes["DW_AT_name"].value.decode() == name
            and die.attributes["DW_AT_comp_dir"].value.decode() == cwd, f"DWARF source mismatch {path}")
    member = sources["members"].get(name)
    result = dict(source=name, member_sha256=member["sha256"] if member else None,
                  release_sha256=sha(optimized), debug_sha256=sha(debug),
                  debug_info_bytes=len(section.data()), stored_debug_info_bytes=section["sh_size"],
                  producer=producer)
    if member:
        patched = sources["patched_sha256"].get(name, member["sha256"])
        result["prepared_sha256"] = sources["prepared_sha256"].get(name, patched)
    if name == "crypto/surfrand.c":
        result["defines"] = defined(rel)
        require(result["defines"] == defined(obj), "different surfrand symbols")
    return result


def installer_archives(row, data, target, libraries):
    """Check both archive names and the repeated absolute CLI operand."""
    uses = []
    blobs = {}
    for index, item in enumerate(row["inputs"]):
        if not item["path"].endswith(".a") or item["owner"] not in ("", CPV):
            continue
        path, key = item["path"], item["sha256"]
        name = Path(path).name
        require(posixpath.normpath(posixpath.join(row["cwd"], path))
                == row["cwd"] + "/.libs/" + name and not item["response_file"]
                and not item["real_path"] and parse(item["symlinks"]) == []
                and len(data[key]) == item["size"] and blobs.setdefault(name, data[key]) == data[key],
                "installer archive mismatch")
        uses.append(dict(index=index, path=path, sha256=key, size=item["size"]))
    require([Path(i["path"]).name for i in uses] == ["libbg-cli.a", "libbg.a", "libbg-cli.a"],
            "unexpected installer archive set")
    rules = {k: libraries[k] for k in ("libbg", "libbg-cli")}
    checked = static_libraries(blobs, rules, target["elfs"][REAL]["surfrand"])
    for name, info in checked.items():
        ref = target["archives"]["/usr/lib64/bglibs/" + name]
        require(info["members"] == ref["members"] and all(
            obj["defines"] == ref["evidence"][n]["defines"] for n, obj in info["evidence"].items()
        ), "installer archive evidence differs")
    return dict(uses=uses, members={k: v["evidence"] for k, v in checked.items()})


def target_roles(products, runtime, target, debug, data, sources, files, libraries):
    links, entries, blobs = debug
    installed = unique((r["case_id"], r["path"]) for r in runtime["outputs"])
    require(set(installed.values()) == target["elfs"].keys(), "runtime output coverage")
    roles, units = {}, {}
    for row in links:
        output = row["output"]
        matches = [r for r in products if (r["cwd"], r["output"]) == (row["cwd"], output)]
        (compile_link,) = [r for r in matches if r["ebuild_phase"] == "compile"]
        records = []
        for link in sorted(matches, key=lambda r: r["ebuild_phase"]):
            record = {k: link[k] for k in KEYS}
            path = installed.get(link["case_id"])
            if path:
                require(link["role"] == "shipped" and target["elfs"][path]["build_id"]
                        == link["output_build_id"], "installed build ID mismatch")
            require(link["output_sha256"] == compile_link["output_sha256"], "relink mismatch")
            if output == "bg-installer":
                record["archives"] = installer_archives(link, data, target, libraries)
            records.append(dict(record, installed_path=path))
        record = {k: row[k] for k in KEYS}
        record.update(release=records, decision=None, restored_case_id=row["restored_case_id"],
                      case_id_matches=row["case_id_matches"])
        if output == "bg-installer":
            record["archives"] = installer_archives(row, blobs, target, libraries)
        roles[output] = record
        inputs = [i for i in row["inputs"] if i["owner"] == CPV and i["path"].endswith(".o")]
        raw = [i for i in compile_link["inputs"] if not i["owner"] and i["path"].endswith(".o")]
        paths = [i["path"] for i in inputs]
        require(paths == [i["path"] for i in raw] and len(paths) == row["direct_objects"]
                == row["with_debug_info"], "direct objects differ")
        if output.startswith(".libs/"):
            stem = Path(output).name.split(".so.")[0]
            require([n.replace("/.libs/", "/") for n in paths] == libraries[stem],
                    "Makefile disagrees with link order")
        for old, new in zip(raw, inputs, strict=True):
            name, key = new["path"], new["sha256"]
            # g09 leaves the nested DWARF fields null. Verify the unique object
            # index and actual bytes, as well as the aggregate counters above.
            require(len(data[old["sha256"]]) == old["size"] and len(blobs[key]) == new["size"]
                    and all(not inp["response_file"] and not inp["real_path"]
                            and parse(inp["symlinks"]) == [] for inp in (old, new)),
                    "direct object size or path mismatch")
            units[name] = unit(name, data[old["sha256"]], blobs[key], entries[key], sources, row["cwd"])
        record["objects"] = paths
    require(len(roles) == 7 and len(units) == 385 and len(entries) == 387
            and {r["case_id"] for role in roles.values() for r in role["release"]
                 if r["installed_path"]} == installed.keys(), "incomplete target coverage")
    generated = [u["source"] for u in units.values() if not u["member_sha256"]]
    require(len(generated) == 6 and all(
        re.fullmatch(r"crc/crc\w+_table\.c", n)
        and n + ": crc-gentab\n\t./crc-gentab " in files["Makefile"].decode() for n in generated
    ), "unexpected generated files")
    return roles, units


def compare(release, pins, dependency, source, files, pieces, consumers, paths, data):
    flags = dependency["flags"]
    (binary,) = [r for r in pins[BCRON]["binary_inputs"] if r["cpv"] == CPV]
    require(binary["sha256"] == DEP and binary["slot"] == flags["SLOT"] and binary["use"] == USE,
            "bcron binary reference")
    bcron, entries, _ = debug_part(release, BCRON, source, flags, data)
    require(len(bcron) == 6 and entries.keys() == {LIB, STATIC}, "bcron debug coverage")
    matches = []
    for row in sorted(bcron, key=lambda r: r["case_id"]):
        (old,) = [r for r in consumers.values() if r["cpv"] == CONSUMER
                  and (r["cwd"], r["output"]) == (row["cwd"], row["output"])]
        matched = uses(row, paths)
        require(sorted(r["path"] for r in matched) == sorted(r["path"] for r in old["uses"])
                and old["installed_path"], "bcron paths differ")
        matches.append(dict({k: row[k] for k in KEYS}, uses=matched,
                            release_case=old["case_id"], decision=None,
                            restored_case_id=row["restored_case_id"],
                            case_id_matches=row["case_id_matches"]))
    copying = release.file(BCRON, "notices/bglibs-2.04-r5-COPYING.txt").read_bytes()
    require(copying == files["COPYING"], "bcron COPYING mismatch")
    notice = release.file(TARGET, "notices/bglibs-2.04.tar.gz.txt").read_bytes()
    blocks = re.split(rb"(?m)^--- bglibs-2.04/(.+?) ---\n", notice)
    require(len(blocks) == 291 and not blocks[0], "unexpected g09 notices")
    for name, block in zip(blocks[1::2], blocks[2::2], strict=True):
        require(block.strip() and any(block.strip() in b for n, b in pieces.items()
                                     if n.startswith(name.decode() + ".")), "missing g09 notice")
    return matches
