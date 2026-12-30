"""Fetch public W35Screens inputs, or revalidate the same inputs offline."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import io
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
from urllib.error import HTTPError

import pyarrow.parquet as pq

HERE = Path(__file__).resolve().parent
DEBUG = HERE.parents[1]
sys.path.insert(0, str(DEBUG))
import retry_plan as release
import sources
from retries.WindowDeps.retry import check, fetch

URL = f"https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/{release.REVISION}/"
PILOT = URL + release.PILOT + "/"
SUMS = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
EOG = "media-gfx/eog-50.4"
EOM = "media-gfx/eom-1.28.1"
QT = "media-gfx/fotowall-1.0_p20241107"
SHOT = "media-gfx/gnome-screenshot-41.0-r1"
THUMB = "media-gfx/gthumb-3.12.12"
TARGETS = (EOG, EOM, QT, SHOT, THUMB)

# These providers aren't in the corresponding runtime rows. Only accept the
# binary with the target snapshot's USE and BINPKGMD5, even across jobs.
GL = "media-libs/libglvnd-1.7.0"
GI = "dev-libs/gobject-introspection-1.86.0-r1"
APPSTREAM = ("dev-libs/appstream-1.0.6", "dev-libs/libxmlb-0.3.28",
             "dev-libs/libyaml-0.2.5", "dev-libs/snowball-stemmer-3.1.1")
EXTRA = {EOG: (GL, GI), EOM: (GL, GI), THUMB: (GL, GI, *APPSTREAM), SHOT: (GL,)}

# The exact binhost files are absent from runtime.parquet. Pin both their
# own SHA-256 and the target snapshot's BINPKGMD5. For source-only tools
# build the exact ebuild under that snapshot's USE.
BINHOST = "https://distfiles.gentoo.org/releases/amd64/binpackages/23.0/x86-64/"
BINARIES = json.loads((HERE / "support.json").read_text())
PROTO = "x11-base/xorg-proto-2025.1"
GLIB_TOOLS = ("dev-python/docutils-0.23", "dev-util/glib-utils-2.88.4")
MIME = "x11-misc/shared-mime-info-2.5.1"
ITS = ("dev-python/cython-3.3.1", "dev-python/lxml-6.1.3", "dev-util/itstool-2.0.7_p20250326")
COMMON = "dev-libs/gobject-introspection-common-1.86.0"
SCHEMAS = "gnome-base/gsettings-desktop-schemas-50.1"
DESKTOP = ("app-text/iso-codes-4.20.1", "x11-misc/xkeyboard-config-2.48")
PYGMENTS = "dev-python/pygments-2.21.0"
SUPPORT = {
    EOG: (COMMON, SCHEMAS, *DESKTOP, *ITS),
    EOM: (COMMON, *ITS, "gnome-extra/yelp-xsl-49.0", "app-text/yelp-tools-42.1-r1",
          "mate-base/mate-common-1.28.0", "dev-util/gtk-doc-1.36.1"),
    THUMB: (COMMON, SCHEMAS, *ITS),
    SHOT: (),
}

# Files absent from the pinned source release. Verify size, SHA512 and
# BLAKE2B against the pinned tree's Manifest before handing to Portage.
UPSTREAM = {
    "pygments-2.21.0.tar.gz": "https://distfiles.gentoo.org/distfiles/7b/",
    "iso-codes-v4.20.1.tar.gz": "https://distfiles.gentoo.org/distfiles/d5/",
    "xkeyboard-config-2.48.tar.xz": "https://distfiles.gentoo.org/distfiles/af/",
    "xorgproto-2025.1.tar.xz": "https://xorg.freedesktop.org/archive/individual/proto/",
    "docutils-0.23.tar.gz": "https://files.pythonhosted.org/packages/source/d/docutils/",
    "cython-3.3.1.tar.gz": "https://files.pythonhosted.org/packages/source/c/cython/",
    "itstool-2.0.7_p20250326.tar.gz":
        "https://codeload.github.com/itstool/itstool/tar.gz/19f9580f27aa261ea383b395fdef7e153f3f9e6d",
    "itstool-2.0.7-switch-to-lxml.patch.xz": "https://dev.gentoo.org/~sam/distfiles/dev-util/itstool/",
    "yelp-xsl-49.0.tar.xz": "https://download.gnome.org/sources/yelp-xsl/49/",
    "yelp-tools-42.1.tar.xz": "https://download.gnome.org/sources/yelp-tools/42/",
    "mate-common-1.28.0.tar.xz": "https://distfiles.gentoo.org/distfiles/c5/",
}
# GLib and GI split their tools out into distinct Gentoo packages.
DIST = {
    PYGMENTS: ("pygments-2.21.0.tar.gz",),
    DESKTOP[0]: ("iso-codes-v4.20.1.tar.gz",),
    DESKTOP[1]: ("xkeyboard-config-2.48.tar.xz",),
    PROTO: ("xorgproto-2025.1.tar.xz",),
    GLIB_TOOLS[0]: ("docutils-0.23.tar.gz",),
    GLIB_TOOLS[1]: ("glib-2.88.4.tar.xz",),
    MIME: ("shared-mime-info-2.5.1.tar.bz2",),
    COMMON: ("gobject-introspection-1.86.0.tar.xz",),
    SCHEMAS: ("gsettings-desktop-schemas-50.1.tar.xz",),
    ITS[0]: ("cython-3.3.1.tar.gz",),
    ITS[1]: ("lxml-6.1.3.gh.tar.gz",),
    ITS[2]: ("itstool-2.0.7_p20250326.tar.gz", "itstool-2.0.7-switch-to-lxml.patch.xz"),
    "gnome-extra/yelp-xsl-49.0": ("yelp-xsl-49.0.tar.xz",),
    "app-text/yelp-tools-42.1-r1": ("yelp-tools-42.1.tar.xz",),
    "mate-base/mate-common-1.28.0": ("mate-common-1.28.0.tar.xz",),
    "dev-util/gtk-doc-1.36.1": ("gtk-doc-1.36.1.tar.xz",),
}


class SourceMirror(sources.Release):
    """Retry transient public mirror errors. Keep all of Release's hash and access checks."""

    def get(self, name, digest=None, size=None):
        for attempt in range(4):
            try:
                return super().get(name, digest, size)
            except ValueError as exc:
                cause = exc.__cause__
                if (self.offline or attempt == 3 or not isinstance(cause, HTTPError)
                        or cause.code not in (408, 429, 500, 502, 503, 504)):
                    raise
                print(f"Retrying {name} after HTTP {cause.code}", file=sys.stderr)
                time.sleep(2**attempt)


def cp(cpv):
    return re.split(r"-[0-9]", cpv, 1)[0]


def plan(cpv, builds, jobs):
    build = builds[cpv]
    if (build["tree_commit"] != release.TREE or build["deps_exit"] != 0 or not build["build_ok"]
            or build["restrict"] or jobs[cpv]["equal_use_substitutions"]):
        raise ValueError(f"unexpected release row for {cpv}")
    rows = json.loads(build["dependencies"])
    installed = dict(rows)
    if len(rows) != len(installed) or installed[cpv]["USE"] != build["use"]:
        raise ValueError(f"invalid installed snapshot for {cpv}")
    providers = {}

    def add(item, origin):
        name = item["cpv"]
        meta = installed[name]
        runtime = jobs[origin]
        if (runtime["base_sha256"] != release.DIGESTS["base.tar"] or name in providers
                or name in runtime["equal_use_substitutions"] or meta["USE"] != item["use"]
                or not meta["BINPKGMD5"] or not meta["BUILD_TIME"]):
            raise ValueError(f"{cpv}: unmatched dependency {name}")
        if origin != cpv and meta != dict(json.loads(builds[origin]["dependencies"]))[name]:
            raise ValueError(f"{name}: variant mismatch in {origin}")
        providers[name] = dict(meta, sha256=item["sha256"], origin=origin)

    for item in jobs[cpv]["dependencies"]:
        add(item, cpv)
    for name in EXTRA.get(cpv, ()):
        origin = QT if name == GL else "app-arch/file-roller-44.7"
        item, = [d for d in jobs[origin]["dependencies"] if d["cpv"] == name]
        add(item, origin)
    support = (PROTO,) if cpv == QT else (PROTO, *GLIB_TOOLS, MIME, *SUPPORT[cpv])
    return dict(cpv=cpv, use=build["use"], package_use=build["package_use"],
                providers=providers, support={d: installed[d] for d in support},
                snapshot=installed, shipped=[], tests=[])


def plans(packages, runtime, targets):
    def rows(path, columns):
        names = sorted({*targets, QT, "app-arch/file-roller-44.7"})
        table = pq.read_table(path, columns=["cpv", *columns], filters=[("cpv", "in", names)])
        return {r["cpv"]: r for r in table.to_pylist()}

    builds = rows(packages, ["dependencies", "tree_commit", "deps_exit", "build_ok", "restrict",
                             "use", "package_use"])
    jobs = rows(runtime, ["dependencies", "equal_use_substitutions", "base_sha256"])
    return {c: plan(c, builds, jobs) for c in targets}


def tree_subset(tree, destination, jobs):
    """Keep the selected ebuilds, patches and profiles. Never unpack on the host."""
    dirs = {cp(dep) for name, job in jobs.items() for dep in (name, *job["providers"], *job["support"])}
    shared = ("profiles/", "eclass/", "licenses/", "metadata/layout.conf")
    files = {}
    with tarfile.open(tree, "r|gz") as src, tarfile.open(destination, "w") as dst:
        for member in src:
            name = member.name.removeprefix("gentoo-" + release.TREE + "/")
            pkg = "/".join(name.split("/")[:2]) in dirs
            if not (pkg or name.startswith(shared)):
                continue
            member.name = name
            if member.isfile() and pkg:
                files[name] = src.extractfile(member).read()
                dst.addfile(member, io.BytesIO(files[name]))
            else:
                dst.addfile(member, src.extractfile(member) if member.isfile() else None)
    return files


def support_file(cache, mirror, manifest, name, online):
    line, = [s for s in manifest.decode().splitlines() if s.startswith("DIST " + name + " ")]
    _, _, size, *hashes = line.split()
    pins = dict(zip(hashes[::2], hashes[1::2], strict=True))
    if name in UPSTREAM:
        path = cache / name
        if online and not path.exists():
            url = UPSTREAM[name]
            part = cache / (name + ".part")
            subprocess.run(["curl", "-qfsSL", "--proto", "=https", "--retry", "3",
                            "--max-filesize", size, "-o", part, url + name if url.endswith("/") else url],
                           check=True)
            verify_dist(part, int(size), pins)
            part.replace(path)
    else:
        rel, = [f for f in mirror.hashes if f.startswith("distfiles/") and f.endswith("/" + name)]
        path = mirror.get(rel)
    verify_dist(path, int(size), pins)
    return path


def verify_dist(path, size, pins):
    for algo in ("BLAKE2B", "SHA512"):
        with path.open("rb") as stream:
            if path.stat().st_size != size or hashlib.file_digest(stream, algo.lower()).hexdigest() != pins[algo]:
                raise ValueError(f"{algo} mismatch for {path.name}")


def select_tools(job, source_tools):
    if source_tools:
        if job["cpv"] == EOM:
            # Meson checks for Pygments when configuring gtk-doc itself.
            job["support"][PYGMENTS] = job["snapshot"][PYGMENTS]
        return
    for name in sorted(job["support"].keys() & BINARIES.keys()):
        path, digest = BINARIES[name]
        meta = job["support"].pop(name)
        if name in job["providers"] or not meta["BINPKGMD5"] or not meta["BUILD_TIME"]:
            raise ValueError(f"unmatched tool {name}")
        job["providers"][name] = dict(meta, origin=BINHOST + path, sha256=digest)


def prepare(cache, out, targets, online, source_tools=False):
    cache.mkdir(parents=True, exist_ok=True)
    sums = fetch(cache / "SHA256SUMS", PILOT + "SHA256SUMS", SUMS, online)
    hashes = {name: h for h, name in map(str.split, sums.read_text().splitlines())}

    def helper(name):
        return fetch(cache / Path(name).name, PILOT + name, hashes[name], online)

    pins = json.loads(helper("provenance.json").read_bytes())
    if (pins["tree"] != release.TREE or pins["sources"] != sources.REV
            or pins["base_tar_sha256"] != release.DIGESTS["base.tar"]):
        raise ValueError("unexpected pilot provenance")
    helpers = [helper("build/" + n) for n in ("configure.sh", "compile.sh", "capture.sh")]
    for name, digest in pins["bald_scripts"].items():
        helpers.append(check(DEBUG.parent / name, digest))
    shutil.copyfile(helper("build/filter.py"), out / "filter.py")
    tree = fetch(cache / "tree.tgz", "https://codeload.github.com/gentoo/gentoo/tar.gz/" + pins["tree"],
                 pins["tree_archive_sha256"], online)

    def index(name):
        file = name + ".parquet"
        return fetch(cache / file, URL + file, release.DIGESTS[file], online)

    jobs = plans(index("packages"), index("runtime"), targets)
    links = pq.read_table(index("invocations"), columns=["cpv", "output", "role"], filters=[
        ("cpv", "in", targets), ("origin", "=", "full-build"), ("exit", "=", 0),
        ("role", "in", ["shipped", "test"])])
    for row in links.to_pylist():
        jobs[row["cpv"]]["shipped" if row["role"] == "shipped" else "tests"].append(row["output"])
    needed = {item["sha256"] for job in jobs.values() for item in job["providers"].values()}
    base = pins["base_tar_sha256"]
    objects = {row["sha256"]: row for row in pq.read_table(
        index("objects"), filters=[("sha256", "in", [base, *needed])]).to_pylist()}

    def blob(digest):
        obj = objects[digest]
        path = cache / ("base.tar" if digest == base else digest)
        return fetch(path, URL + obj["pack"], digest, online, obj)

    blob(base)
    with ThreadPoolExecutor(5) as pool:
        list(pool.map(blob, needed))
    for job in jobs.values():
        select_tools(job, source_tools)
        for item in job["providers"].values():
            if item["origin"].startswith(BINHOST):
                fetch(cache / item["sha256"], item["origin"], item["sha256"], online)
    files = tree_subset(tree, out / "tree.tar", jobs)
    mirror = SourceMirror(cache, offline=not online)
    for cpv, job in jobs.items():
        stage = out / "sources" / cpv
        mirror.stage(cpv, job["use"], stage)
        recipe = json.loads((stage / "recipe.json").read_text())
        for name in recipe["files"]:
            data = (stage / "tree" / name).read_bytes()
            if name.endswith("/Manifest"):
                data = b"".join(s for s in data.splitlines(True) if s.startswith(b"DIST "))
            if data != files[name]:
                raise ValueError(f"tree mismatch: {name}")
        seed = out / cpv.replace("/", "__")
        shutil.copytree(stage / "build", seed)
        for script in helpers:
            shutil.copyfile(script, seed / script.name)
        (seed / "package.use").write_text(job["package_use"])
        (seed / "target.sha256").write_text("".join(
            f"{row['sha256']}  {row['file']}\n" for row in recipe["archives"]))
        (seed / "packages").write_text(cpv + "\n")
        if cpv == SHOT:
            # Both X11-only files are empty with the pinned USE. Retain
            # macro debug information on these units without enabling X.
            path = seed / "compile.sh"
            text = path.read_text()
            pattern = 'debug) flags="-O0 -g -pipe"'
            if text.count(pattern) != 1:
                raise ValueError("unexpected pilot flags")
            path.write_text(text.replace(pattern, 'debug) flags="-O0 -g -pipe -g3"'))
        for name, item in job["providers"].items():
            path = cache / item["sha256"]
            check(path, item["sha256"], item["BINPKGMD5"])
            dest = seed / "binpkgs" / (name + ".gpkg.tar")
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, dest)
        phases = {"before": (PROTO, *GLIB_TOOLS, MIME), "after": (PYGMENTS, *SUPPORT.get(cpv, ()))}
        for phase, group in phases.items():
            (seed / phase).write_text("".join("=" + dep + "\n" for dep in group if dep in job["support"]))
        for name in job["support"]:
            manifest = files[cp(name) + "/Manifest"]
            for archive in DIST[name]:
                path = support_file(cache, mirror, manifest, archive, online)
                shutil.copyfile(path, seed / "distfiles" / archive)
        job.update(recipe=recipe, revision=release.REVISION, pilot=release.PILOT, tree=pins["tree"],
                   base=base, linker=pins["linker_sha256"])
        (seed / "retry.json").write_text(json.dumps(job, indent=2) + "\n")
        print(cpv, len(job["providers"]), "binaries,", len(job["support"]), "source dependencies,",
              len(job["shipped"]), "shipped links", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("targets", nargs="*")
    parser.add_argument("--source-tools", action="store_true",
                        help="rebuild support tools if pinned binhost packages have expired")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--fetch", action="store_true")
    mode.add_argument("--stage", type=Path)
    args = parser.parse_args()
    targets = args.targets or list(TARGETS)
    if len(set(targets)) != len(targets) or set(targets) - set(TARGETS):
        parser.error("expected distinct exact W35Screens CPVs")
    if args.fetch:
        with tempfile.TemporaryDirectory() as tmp:
            prepare(args.cache, Path(tmp), targets, True, args.source_tools)
    else:
        args.stage.mkdir()
        prepare(args.cache, args.stage, targets, False, args.source_tools)
