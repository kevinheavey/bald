"""Join full-build links to the target and dependency images at the pinned revision."""

from collections import Counter
from pathlib import Path

import pyarrow.compute as pc
import pyarrow.parquet as pq
from nxml_inputs import (
    CPV,
    DEPENDENCY,
    LIB,
    LIB_SHA,
    MRSS,
    REAL,
    SONAME,
    TAIL,
    TREE,
    USE,
    objects,
    parse,
    require,
    rows,
    unique,
    validate,
)
from nxml_installed import (
    LINKS,
    allocated,
    dynamic,
    file_symbols,
    gpkg,
    installation,
    installed_elf,
)
from nxml_sources import LICENSE
from review_owners import dataset

PACKAGES = (CPV, MRSS, TAIL)
MRSS_PATH = "/usr/lib64/libmrss.so.0.19.4"
CASE_FIELDS = [
    "cpv",
    "case_id",
    "origin",
    "flavor",
    "machine",
    "cwd",
    "output",
    "role",
    "exit",
    "output_build_id",
    "output_kind",
    "output_sha256",
    "output_size",
]


def cases(cache):
    """Search all inputs, including responses and unowned build-local uses."""
    index = pq.ParquetFile(cache / "invocations.parquet")
    for batch in index.iter_batches(4096, columns=CASE_FIELDS + ["args", "inputs"]):
        groups = batch.column("inputs")
        items = pc.list_flatten(groups)
        hit = pc.or_kleene(
            pc.equal(items.field("owner"), CPV), pc.equal(items.field("sha256"), LIB_SHA)
        )
        for name in ("path", "real_path", "symlinks"):
            hit = pc.or_kleene(hit, pc.match_substring(items.field(name), "libnxml.so"))
        occurrences = Counter(pc.list_parent_indices(groups).filter(hit).to_pylist())
        own = pc.indices_nonzero(pc.equal(batch.column("cpv"), CPV)).to_pylist()
        selected = sorted(set(own) | occurrences.keys())
        if selected:
            for i, case in zip(selected, batch.take(selected).to_pylist(), strict=True):
                # Do not lose an extra alias or response in a selected case.
                expected = case["cpv"] != CPV or case["role"] == "test"
                require(occurrences[i] == int(expected), "unexpected libnxml occurrence count")
                yield case


def metadata(cache):
    packages = validate.index(rows(cache, "packages", PACKAGES))
    [license_row] = rows(cache, "licenses")
    require(
        license_row
        == {
            "cpv": CPV,
            "license": LICENSE,
            "license_variants": [LICENSE],
            "uses": ["input", "runtime", "target"],
        },
        "release licenses",
    )
    require(
        packages[CPV]["restrict"] == ""
        and packages[CPV]["slot"] == "0"
        and packages[CPV]["iuse"] == "doc examples",
        "release build fields",
    )
    snapshots = {}
    for cpv, pkg in packages.items():
        require(
            pkg["build_ok"] and pkg["lld_exit"] == 0 and pkg["tree_commit"] == TREE,
            f"release build: {cpv}",
        )
        deps = unique(parse(pkg.pop("dependencies")))
        snapshots[cpv] = deps[CPV]

    # Check the reverse dependency index too. A USE-equivalent substitution
    # would not establish the binary identity needed here.
    runtime = validate.index(rows(cache, "runtime", PACKAGES))
    rollup = pq.ParquetFile(cache / "runtime.parquet")
    deps = unique(
        (r["cpv"], dep)
        for batch in rollup.iter_batches(columns=["cpv", "dependencies"])
        for r in batch.to_pylist()
        for dep in r["dependencies"]
        if dep["cpv"] == CPV
    )
    expected = {"cpv": CPV, "sha256": DEPENDENCY, "use": USE}
    require(deps == {MRSS: expected, TAIL: expected}, "unexpected libnxml dependencies")
    for row in runtime.values():
        require(
            row["base_sha256"] == validate.PINS["base_tar_sha256"]
            and not row["equal_use_substitutions"]
            and not row["unpublished_outputs"]
            and len(row["target_binpkgs"]) == len(row["outputs"]) == 1,
            "runtime coverage",
        )
    return packages[CPV], license_row, snapshots, runtime


def match_package(snapshot, record):
    flags = record["flags"]
    require(
        snapshot == {key: flags.get(key) for key in ("BUILD_TIME", "USE", "SLOT", "BINPKGMD5")},
        "installed package snapshot mismatch",
    )


def input_at(case, path):
    [obj] = [
        dict(item, index=i, symlinks=parse(item["symlinks"]))
        for i, item in enumerate(case["inputs"])
        if item["path"] == path
    ]
    require(obj["response_file"] is False, f"unexpected response file: {path}")
    return obj


def source_objects(case, names, blobs):
    result = []
    for name in names:
        path = (".libs/" if name.startswith("src/") else "") + Path(name).stem + ".o"
        record = input_at(case, path)
        data = blobs[record["sha256"]]
        require(
            not record["owner"]
            and record["size"] == len(data)
            and path in case["args"]
            and file_symbols(data) == [Path(name).name],
            f"source filename: {name}",
        )
        result.append(dict(source=name, **record))
    require(
        [i["path"] for i in case["inputs"] if not i["owner"] and i["path"].endswith(".o")]
        == [r["path"] for r in result],
        "unaccounted object",
    )
    return result


def installed_role(runtime, links, info):
    [placement] = runtime["outputs"]
    case = links[placement["case_id"]]
    require(
        case["cpv"] == runtime["cpv"]
        and placement["path"] == info["path"]
        and Path(case["output"]).name == Path(info["path"]).name
        and case["role"] == "shipped"
        and case["output_kind"] == "dyn"
        and case["output_build_id"] == info["build_id"],
        "runtime placement mismatch",
    )
    return case


def target_roles(cases, shipped, rules, blobs, image):
    require(
        Counter(c["role"] for c in cases) == {"shipped": 1, "test": 3, "configure-probe": 10},
        "libnxml release cases",
    )
    require(
        sorted(Path(c["output"]).name for c in cases if c["role"] == "test")
        == sorted(rules["noinst_PROGRAMS"]),
        "missing or duplicate noinst program",
    )
    linked = blobs[shipped["output_sha256"]]
    preinstall = dynamic(linked)
    allocated_sections = allocated(linked)
    require(
        len(linked) == shipped["output_size"]
        and preinstall["build_id"] == shipped["output_build_id"]
        and preinstall["soname"] == SONAME
        and file_symbols(linked, "ET_DYN") == rules["library"]
        and allocated_sections == allocated(image)
        and linked != image,
        "pre-install ELF mismatch",
    )
    source = [f"src/{name}" for name in rules["library"]]
    result = []
    for case in cases:
        row = {k: case[k] for k in CASE_FIELDS}
        require(dataset.link_role(case, {preinstall["build_id"]}) == row["role"], "release role")
        if case is shipped:
            row["objects"] = source_objects(case, source, blobs)
        elif row["role"] == "test":
            name = Path(case["output"]).name
            row["objects"] = source_objects(case, ["test/" + name + ".c"], blobs)
            item = input_at(case, "../src/.libs/libnxml.so")
            actual = Path(shipped["cwd"]) / shipped["output"]
            require(
                name in rules["noinst_PROGRAMS"]
                and not item["owner"]
                and item["sha256"] == preinstall["sha256"]
                and item["size"] == len(linked)
                and Path(item["real_path"]) == actual
                and item["symlinks"]
                == [{"link": str(actual.with_name("libnxml.so")), "target": actual.name}],
                f"build-local link: {name}",
            )
            row["local_library"] = item
        result.append(row)
    return {
        "cases": result,
        "preinstall": preinstall,
        "matching_alloc_sections": len(allocated_sections),
    }


def consumers(runtime, links, blobs, library):
    """Verify placement and distinguish a link operand from DT_NEEDED."""
    result = {}
    for cpv in (MRSS, TAIL):
        run = runtime[cpv]
        [digest] = run["target_binpkgs"]
        meta, img = gpkg(blobs[digest], cpv)
        path = run["outputs"][0]["path"]
        info = installed_elf(meta, img, path)
        case = installed_role(run, links, info)
        result[cpv] = {"case_id": case["case_id"], "gpkg_sha256": digest, "installed": info}
    mrss, tail = result[MRSS]["installed"], result[TAIL]["installed"]
    [dep] = [d for d in runtime[TAIL]["dependencies"] if d["cpv"] == MRSS]
    meta, img = gpkg(blobs[dep["sha256"]], MRSS, "2")
    via = installed_elf(meta, img, MRSS_PATH)
    item = input_at(links[result[TAIL]["case_id"]], "/usr/lib64/libmrss.so")
    require(
        item["owner"] == MRSS
        and item["sha256"] == via["sha256"]
        and blobs[item["sha256"]] == img[MRSS_PATH]
        and mrss["soname"] == via["soname"] == "libmrss.so.0"
        and via["soname"] in tail["needed"]
        and SONAME not in tail["needed"]
        and not tail["nxml_imports"]
        and all(
            SONAME in f["needed"]
            and f["nxml_imports"]
            and set(f["nxml_imports"]) <= set(library["exports"])
            for f in (mrss, via)
        ),
        "consumer dependency mismatch",
    )
    result[TAIL]["via"] = {"gpkg_sha256": dep["sha256"], "installed": via}
    return result


def recover(cache, files, ebuild, rules):
    package, license_row, snapshots, runtime = metadata(cache)
    links = validate.index(list(cases(cache)), "case_id")
    own, uses = [], []
    wanted = {DEPENDENCY, LIB_SHA}
    for run in runtime.values():
        wanted.update(run["target_binpkgs"])
        wanted.update(d["sha256"] for d in run["dependencies"])
    for case in links.values():
        require(
            case["origin"] == "full-build"
            and case["exit"] == 0
            and case["machine"] == "x86-64"
            and case["flavor"] == "lld",
            "link identity",
        )
        if case["cpv"] == CPV:
            own.append(case)
            if case["role"] != "configure-probe":
                wanted.update(i["sha256"] for i in case["inputs"] if not i["owner"])
            continue
        obj = input_at(case, LIB)
        require(
            case["cpv"] in (MRSS, TAIL)
            and "-lnxml" in case["args"]
            and obj["sha256"] == LIB_SHA
            and obj["owner"] == CPV
            and obj["real_path"] == REAL
            and obj["symlinks"] == [{"link": LIB, "target": LINKS[LIB]}],
            "installed alias",
        )
        uses.append(dict(**{k: case[k] for k in CASE_FIELDS}, input=obj, argument="-lnxml"))
        if case["cpv"] == TAIL:
            wanted.add(input_at(case, "/usr/lib64/libmrss.so")["sha256"])

    index, blobs = objects(cache, wanted)
    [gpkg_sha] = runtime[CPV]["target_binpkgs"]
    dependency, library = installation(blobs[DEPENDENCY], package, files, ebuild, True)
    target, image = installation(blobs[gpkg_sha], package, files, ebuild, False)
    for cpv, snapshot in snapshots.items():
        match_package(snapshot, target if cpv == CPV else dependency)
    require(
        library == blobs[LIB_SHA]
        and all(row["input"]["size"] == len(library) for row in uses)
        and Counter((row["cpv"], row["role"]) for row in uses)
        == {(MRSS, "shipped"): 1, (MRSS, "test"): 4, (TAIL, "shipped"): 1}
        and all(
            index[k]["packages"] == 2 and index[k]["shared"] is False for k in (LIB_SHA, DEPENDENCY)
        )
        and target["metadata"] == dependency["metadata"]
        and target["elf"]["exports"] == dependency["elf"]["exports"],
        "release library mismatch",
    )
    shipped = installed_role(runtime[CPV], links, target["elf"])
    roles = target_roles(own, shipped, rules, blobs, image)
    clients = consumers(runtime, links, blobs, dependency["elf"])
    return {
        "package": package,
        "licenses": license_row,
        "snapshots": snapshots,
        "objects": index,
        "rules": rules,
        "dependency": dependency,
        "target": target,
        "roles": roles,
        "uses": uses,
        "consumers": clients,
    }
