"""Stage the four W33 Qt image builds from pinned public inputs, then work offline."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import shutil
import sys
import tarfile
import tempfile

import pyarrow.parquet as pq

HERE = Path(__file__).resolve().parent
DEBUG = HERE.parents[1]
sys.path.insert(0, str(DEBUG))
import sources
from check_capture import DEFAULT, LDFLAGS, LINKER, require
from retries.Qt import retry_qt as qt
from retries.WindowDeps.retry import fetch

URL = qt.ROOT + qt.REV + "/"
CONVERSEEN = "media-gfx/converseen-0.15.2.2"
PHOTOTONIC = "media-gfx/phototonic-3.3.0"
QIMGV = "media-gfx/qimgv-1.0.2_p20250721"
SCANTAILOR = "media-gfx/scantailor-advanced-1.0.19"
TARGETS = {
    CONVERSEEN: "converseen",
    PHOTOTONIC: "phototonic",
    QIMGV: "qimgv",
    SCANTAILOR: "scantailor",
}
# SHA-256 of each canonical retry.json, including all source files, provider
# identities and pack ranges, base tools, target USE and debug flags.
PLAN_SHA256 = {
    CONVERSEEN: "73935557b2af1975fbd41723b810f8284b4b74ebce0deba2ad0cdbccb47b4933",
    PHOTOTONIC: "4941c8057fe4dbde580e2d9aa0b96e4b9d6076f33e07b9a870599082b167394b",
    QIMGV: "08725b93bb8fe300ad3bf9aaa384d2a627948e2b77df9687b150c413945941c9",
    SCANTAILOR: "f0f18df0c453db2e97060d8034ede6c699e0a081800e461b5ec1ac69c1188496",
}
BASE_TOOLS = (
    "sys-devel/gcc-16.2.1_p20260926", "sys-devel/binutils-2.47", "sys-libs/glibc-2.43-r7",
    "sys-apps/portage-3.0.83-r1", "dev-build/cmake-4.3.6", "dev-build/ninja-1.13.2-r1",
    "dev-build/make-4.4.1-r102", "dev-util/pkgconf-3.0.7",
)
QTBASE = "dev-qt/qtbase-6.11.3-r2"
QTTOOLS = "dev-qt/qttools-6.11.3"
BOOST = "dev-libs/boost-1.91.0-r3"
# Build dependencies omitted from these targets' runtime roots. Recover their
# exact GPKGs via other roots in the same release.
XCA = "app-crypt/xca-2.9.0-r2"
CREATOR = "dev-qt/qt-creator-20.0.2"
LOGSTALGIA = "app-admin/logstalgia-1.1.4"
EXTRA = {
    CONVERSEEN: {QTTOOLS: XCA},
    PHOTOTONIC: {},
    QIMGV: {QTTOOLS: CREATOR},
    SCANTAILOR: {QTTOOLS: CREATOR, BOOST: LOGSTALGIA},
}
OPENGL_TOOLS = "e3db82cf2f4f4263c39dee3b44d3b577d332850f82fdeb7895d2cc504f2e54a8"


def locked_plan(plan):
    cpv = plan["recipe"]["cpv"]
    text = json.dumps(plan, indent=2, sort_keys=True) + "\n"
    require(hashlib.sha256(text.encode()).hexdigest() == PLAN_SHA256[cpv],
            f"retry plan mismatch for {cpv}")
    return text


def cxxflags(cpv):
    # Empty Qt moc sources otherwise produce objects with no .debug_info.
    return DEFAULT + " -g3" if cpv == CONVERSEEN else DEFAULT


def providers(cpv, build, roots):
    installed = dict(json.loads(build["dependencies"]))
    selected = roots[cpv].copy()
    changes = {}
    for name, donor in EXTRA[cpv].items():
        dep = roots[donor][name]
        wanted = installed[name]
        require(name not in selected and all(wanted[k] == dep[k] for k in ("USE", "SLOT")),
                f"wrong build dependency {name}")
        if name == QTTOOLS:
            require(selected[QTBASE]["sha256"] == roots[donor][QTBASE]["sha256"]
                    and "linguist" in dep["USE"].split(), "incompatible Qt tools")
        if dep["BINPKGMD5"] != wanted["BINPKGMD5"]:
            require(donor == CREATOR and name == QTTOOLS and dep["sha256"] == OPENGL_TOOLS,
                    f"unapproved binary substitution for {name}")
            changes[name] = wanted
        selected[name] = dep
    return selected, changes


def indexes(cache, pins, targets, online):
    hashes = {**pins["release_files"], "runtime.parquet": qt.RUNTIME}

    def rows(table, values, key="cpv"):
        name = table + ".parquet"
        path = fetch(cache / name, URL + name, hashes[name], online)
        data = pq.read_table(path, filters=[(key, "in", list(values))]).to_pylist()
        require(len(data) == len(values) and {r[key] for r in data} == values,
                f"missing or duplicate {table} row")
        return {r[key]: r for r in data}

    cpvs = set(targets).union(*(EXTRA[c].values() for c in targets))
    builds = rows("packages", cpvs)
    runtime = rows("runtime", cpvs)
    base = pins["base_tar_sha256"]
    digests = {d["sha256"] for row in runtime.values() for d in row["dependencies"]}
    objects = rows("objects", digests | {base}, "sha256")
    roots = {c: qt.join(builds[c], runtime[c], objects, pins) for c in cpvs}
    for c in targets:
        require(builds[c]["ldflags"] == LDFLAGS and
                [r["path"] for r in runtime[c]["outputs"]] == ["/usr/bin/" + TARGETS[c]],
                f"unexpected release link for {c}")
    return builds, roots, objects[base]


def stage_tree(tree, out, packages, recipes):
    prefixes = ("profiles/", "eclass/", "licenses/", "metadata/layout.conf",
                *(p + "/" for p in packages))
    with tarfile.open(tree, "r|gz") as tar:
        for member in tar:
            member.name = member.name.partition("/")[2]
            if member.name.startswith(prefixes):
                tar.extract(member, out / "tree", filter="data")
    for cpv, recipe in recipes.items():
        for name, digest in recipe["files"].items():
            path = out / "tree" / name
            if name.endswith("/Manifest"):
                # Git stores only DIST lines, the sources release uses thick Manifests.
                thick = out / "sources" / cpv / "tree" / name
                lines = thick.read_bytes().splitlines(keepends=True)
                require(path.read_bytes() == b"".join(s for s in lines if s.startswith(b"DIST ")),
                        f"wrong tree Manifest for {cpv}")
            else:
                qt.check(path, digest)


def prepare(cache, out, targets, online):
    cache.mkdir(parents=True, exist_ok=True)
    pilot = URL + qt.PILOT
    sums = fetch(cache / "SHA256SUMS", pilot + "SHA256SUMS", qt.SUMS, online)
    hashes = {n: h for h, n in map(str.split, sums.read_text().splitlines())}

    def helper(name):
        return fetch(cache / Path(name).name, pilot + name, hashes[name], online)

    pins = json.loads(helper("provenance.json").read_bytes())
    require(pins["sources"] == sources.REV and pins["linker_sha256"] == LINKER,
            "wrong source revision or linker")
    builds, roots, base = indexes(cache, pins, targets, online)
    fetch(cache / "base.tar", URL + base["pack"], base["sha256"], online, base)
    tree = fetch(cache / "tree.tgz", "https://codeload.github.com/gentoo/gentoo/tar.gz/"
                 + pins["tree"], pins["tree_archive_sha256"], online)
    shutil.copyfile(helper("build/filter.py"), out / "filter.py")
    scripts = [helper("build/" + name) for name in ("configure.sh", "compile.sh", "capture.sh")]
    for name, digest in pins["bald_scripts"].items():
        qt.check(DEBUG.parent / name, digest)
        scripts.append(DEBUG.parent / name)

    release = sources.Release(cache, not online)
    recipes, binaries, plans = {}, {}, {}
    packages = {builds[c]["cp"] for c in targets}
    for cpv in targets:
        dest = out / "sources" / cpv
        build = builds[cpv]
        release.stage(cpv, build["use"], dest)
        recipe = recipes[cpv] = json.loads((dest / "recipe.json").read_bytes())
        deps, changes = providers(cpv, build, roots)
        installed = dict(json.loads(build["dependencies"]))
        plans[cpv] = dict(recipe=recipe, use=build["use"], package_use=build["package_use"],
                          providers=deps, donors=EXTRA[cpv], replaced=changes,
                          tools={k: installed[k] for k in BASE_TOOLS},
                          flags=dict(CFLAGS=DEFAULT, CXXFLAGS=cxxflags(cpv), LDFLAGS=LDFLAGS),
                          release=qt.REV, pilot=qt.PILOT, tree=pins["tree"],
                          base=base["sha256"], linker=LINKER)
        binaries.update({d["sha256"]: d for d in deps.values()})
        packages.update(re.split(r"-[0-9]", n, 1)[0] for n in deps)

    with ThreadPoolExecutor(4) as pool:
        list(pool.map(lambda d: qt.binary(cache, d, online), binaries.values()))
    stage_tree(tree, out, packages, recipes)
    for cpv, plan in plans.items():
        seed = out / cpv.replace("/", "__")
        shutil.copytree(out / "sources" / cpv / "build", seed)
        for path in scripts:
            shutil.copyfile(path, seed / path.name)
        checks = [f"{LINKER}  /usr/x86_64-pc-linux-gnu/binutils-bin/2.47/ld.bfd"]
        for name, dep in plan["providers"].items():
            dst = seed / "binpkgs" / (name + ".gpkg.tar")
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(cache / dep["sha256"], dst)
            checks.append(f"{dep['sha256']}  /seed/binpkgs/{name}.gpkg.tar")
        (seed / "packages").write_text(cpv + "\n")
        for archive in plan["recipe"]["archives"]:
            checks.append(f"{archive['sha256']}  /var/cache/distfiles/{archive['file']}")
        (seed / "inputs.sha256").write_text("\n".join(checks) + "\n")
        (seed / "package.use").write_text(plan["package_use"])
        (seed / "target").write_text(TARGETS[cpv] + "\n")
        if cxxflags(cpv) != DEFAULT:
            (seed / "qt-images.conf").write_text(f'CXXFLAGS="{cxxflags(cpv)}"\n')
        (seed / "retry.json").write_text(locked_plan(plan))
        print(cpv, len(plan["providers"]), "binary providers", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("cpv", nargs="*")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--fetch", action="store_true")
    mode.add_argument("--stage", type=Path)
    args = parser.parse_args()
    targets = args.cpv or list(TARGETS)
    if len(set(targets)) != len(targets) or set(targets) - TARGETS.keys():
        parser.error("supply distinct exact W33 QtImages CPVs")
    if args.fetch:
        with tempfile.TemporaryDirectory() as tmp:
            prepare(args.cache, Path(tmp), targets, True)
    else:
        args.stage.mkdir()
        prepare(args.cache, args.stage, targets, False)
