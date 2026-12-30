"""Rebuild inputs.json from the six pinned, public release tables (optional)."""
import argparse
import json
import os
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import retry_plan as release
from check_capture import DEFAULT, LDFLAGS, regular, require
from retries.WindowDeps.retry import fetch

TARGETS = (
    "app-admin/gtkdiskfree-2.0.4_p20200224-r3",
    "x11-misc/cbatticon-1.6.13",
    "x11-misc/gigolo-0.6.0-r1",
    "x11-misc/notification-daemon-3.20.0-r1",
    "x11-misc/obconf-2.0.4_p20150213-r2",
)
# Private egl/gl requirements and ObConf's -lSM -lICE are absent from runtime.
GL_PROVIDER = "media-libs/libglvnd-1.7.0"
OPENBOX_LIBS = ("x11-libs/libSM-1.2.6", "x11-libs/libICE-1.1.2")
DONOR = "app-accessibility/kontrast-26.08.3"
BUILT = ("x11-base/xorg-proto-2025.1", "x11-misc/shared-mime-info-2.5.1",
         "dev-python/docutils-0.23", "dev-util/gdbus-codegen-2.88.4")
HUB = "https://huggingface.co/datasets/kheavey/gentoo-linker-corpus"


def audit_link(link, actual):
    # GCC gives its resolution file a fresh six-character suffix on each run.
    def arguments(row):
        return [re.sub(r"(?<=/temp/)cc[A-Za-z0-9]{6}\.res$", "cc######.res", a)
                for a in row["args"]]

    def system(row):
        return {(os.path.normpath(i["path"]), i["sha256"], i["size"]) for i in row["inputs"]
                if i["path"].startswith("/")}

    require(all(link[key] == actual[key] for key in ("cwd", "output", "output_kind"))
            and arguments(link) == arguments(actual), "release link command differs")
    # The newer capture also records indirect libraries and ld.so.conf files.
    expected = system(link)
    require(expected and expected <= system(actual), "missing or changed release system input")
    return len(expected)


def audit_capture(out, link):
    cpv = link["cpv"]
    seed = cpv.replace("/", "__")
    proof = json.loads(regular(out, f"evidence/{seed}.json").read_bytes())
    name = proof["link"]["record"]
    require(Path(name).name == name, "invalid record filename")
    actual = json.loads(regular(out, f"recaptured/{seed}/records/links-bfd/{name}").read_bytes())
    require(proof["cpv"] == cpv and proof["link"]["sha256"] == actual["output_sha256"]
            == proof["replay_sha256"], "replay evidence mismatch")
    count = audit_link(link, actual)
    print(f"{cpv} matched release command and {count} system inputs", file=sys.stderr)


def generate(root, online=False, audit=None):
    import pyarrow.parquet as pq

    def rows(name, key="cpv", values=TARGETS, columns=None):
        file = name + ".parquet"
        base = ("-sources/resolve/" + release.SOURCES if name in ("configurations", "sources")
                else "/resolve/" + release.REVISION)
        path = fetch(root / file, f"{HUB}{base}/{file}", release.DIGESTS[file], online)
        return pq.read_table(path, filters=[(key, "in", list(values))], columns=columns).to_pylist()

    def index(data, key="cpv", wanted=TARGETS):
        require(sorted(row[key] for row in data) == sorted(wanted), f"missing or duplicate {key}")
        return {row[key]: row for row in data}

    names = (*TARGETS, DONOR)
    packages = index(rows("packages", values=names), wanted=names)
    runtime = index(rows("runtime", values=names), wanted=names)
    donor = runtime.pop(DONOR)
    extra = (GL_PROVIDER, *OPENBOX_LIBS)
    images = index([d for d in donor["dependencies"] if d["cpv"] in extra], wanted=extra)
    donor_snapshot = dict(json.loads(packages[DONOR]["dependencies"]))
    archives = index(rows("sources"))
    configs = index([r for r in rows("configurations") if r["use"] == packages[r["cpv"]]["use"]])
    columns = ["cpv", "case_id", "origin", "role", "exit", "ebuild_phase", "output", "args"]
    if audit:
        columns.extend(["inputs", "cwd", "output_kind"])
    links = index([r for r in rows("invocations", columns=columns)
                   if r["origin"] == "full-build" and r["role"] == "shipped" and r["exit"] == 0])
    base = release.DIGESTS["base.tar"]
    require(donor["base_sha256"] == base and not donor["equal_use_substitutions"], "unusable donor")
    digests = {base, *(d["sha256"] for d in images.values()),
               *(d["sha256"] for r in runtime.values() for d in r["dependencies"])}
    objects = index(rows("objects", "sha256", digests), "sha256", digests)

    def location(digest):
        return {key: objects[digest][key] for key in ("sha256", "pack", "offset", "stored_size")}

    targets, groups, built = {}, {}, {}
    for cpv in TARGETS:
        pkg, run, cfg, src, link = (data[cpv] for data in (packages, runtime, configs, archives, links))
        require(pkg["tree_commit"] == release.TREE and pkg["build_ok"] and not pkg["restrict"]
                and pkg["ldflags"] == LDFLAGS and pkg["cflags"] == pkg["cxxflags"]
                and pkg["cflags"].startswith("-O2 -pipe"), f"unexpected release flags for {cpv}")
        require(run["base_sha256"] == base and not run["equal_use_substitutions"], cpv)
        require(cfg["files"] == [src["file"]] and not cfg["base_recipe"], cpv)
        output, = run["outputs"]
        require(link["ebuild_phase"] == "compile" and output["case_id"] == link["case_id"]
                and Path(output["path"]).name == Path(link["output"]).name, cpv)
        if audit:
            audit_capture(audit, link)
        group = "openbox" if pkg["cp"] == "x11-misc/obconf" else "gtk"
        targets[cpv] = dict(group=group, use=pkg["use"], archive=src["file"], sha256=src["sha256"],
                            ebuild=cfg["ebuild"].removeprefix("gentoo/"),
                            ebuild_sha256=cfg["ebuild_sha256"], output=link["output"],
                            objects=sorted(a for a in link["args"] if a.endswith(".o") and not a.startswith("/")),
                            flags=pkg["cflags"].replace("-O2 -pipe", DEFAULT, 1))
        snapshot = dict(json.loads(pkg["dependencies"]))
        additions = [GL_PROVIDER]
        if group == "openbox":
            require({"-lSM", "-lICE"}.issubset(link["args"]), "unexpected Openbox link")
            additions.extend(OPENBOX_LIBS)
        for name in additions:
            require(snapshot[name] == donor_snapshot[name], f"wrong donor identity for {name}")
        for name in BUILT:
            use = snapshot[name]["USE"]
            require(built.setdefault(name, use) == use, name)
        deps = {}
        for d in run["dependencies"] + [images[name] for name in additions]:
            name = d["cpv"]
            meta = snapshot[name]
            require(name not in deps and meta["USE"] == d["use"] and meta["BINPKGMD5"], name)
            deps[name] = dict(location(d["sha256"]), md5=meta["BINPKGMD5"], use=d["use"],
                              slot=meta["SLOT"], build_time=meta["BUILD_TIME"])
        require(groups.setdefault(group, deps) == deps, f"different {group} variants")
    common = {k: v for k, v in groups["gtk"].items() if groups["openbox"].get(k) == v}
    for deps in groups.values():
        for key in common:
            del deps[key]
    return dict(revision=release.REVISION, sources=release.SOURCES, pilot=release.PILOT,
                tree=release.TREE, base=location(base), targets=targets, common=common, **groups, built=built)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tables", type=Path)
    parser.add_argument("--fetch", action="store_true")
    parser.add_argument("--audit", type=Path, help="also compare a completed five-target run")
    args = parser.parse_args()
    args.tables.mkdir(parents=True, exist_ok=True)
    lock = generate(args.tables, args.fetch, args.audit.resolve() if args.audit else None)
    print(json.dumps(lock, indent=2, sort_keys=True))
