"""Generate offline inputs for the pinned public capture.sh, without running packages."""

import argparse
import hashlib
import json
from pathlib import Path
import shutil

import pyarrow.parquet as pq

PACKAGES = "5a1cf236ec31604aab5a8f4d89249a40b5620f6223e36fd30e1b3c2541c05c51"
TREE = "57dec8dc002a965c647f8d7acd4ffb459e7a31fc"
# SHA256 of Gentoo29Source's complete recipe.json (all configurations).
RECIPES = {
    "app-editors/leafpad-0.8.18.1-r1": "57449123fe7ae201e615ea8a9bdc7c9c2fc30bbdbe1df08859d203114c7de53d",
    "app-editors/zile-2.6.4": "a1efc90f29b29dd88759156e57e7f1c110e29e1575e0daaded61a6edace76d07",
    "app-misc/gnuit-4.9.5-r2": "420ac1b8369559408fa96f92e80d991331c92c81db92ea8617a83aa447874b53",
    "app-text/a2ps-4.15.7": "56823d3bfcfbf2bce05bd6c1bf1e547b12856d5a05e691b0341ceac4a964dd4f",
    "app-text/cpdf-2.8.1": "b0ad864a11f5acd7d2ec3a61562de3c40da2b48905f0e086499cc881cdd6b436",
    "app-text/uudeview-0.5.20-r4": "8e30d1ec3becf272caef31758d4236ed844905dc1b24a9a87c710235f6160d54",
}
AUTOTOOLS = "dev-build/autoconf dev-build/automake dev-build/libtool"
# Compile-time subset of the installed release snapshot. Exact versions and USE
# are resolved below. Keep the compiler workaround local to the target.
PLANS = {
    "app-editors/leafpad": ("dev-util/intltool sys-devel/gettext virtual/pkgconfig "
                            "virtual/libintl x11-libs/gtk+", "-emacs", ""),
    "app-editors/zile": ("dev-lang/perl sys-apps/help2man virtual/pkgconfig dev-lang/vala "
                         "dev-libs/glib dev-libs/libgee sys-libs/ncurses", "",
                         "-Wno-incompatible-pointer-types"),
    "app-misc/gnuit": (AUTOTOOLS + " sys-libs/ncurses", "", "-std=gnu17 -fpermissive"),
    "app-text/a2ps": (AUTOTOOLS + " app-alternatives/yacc dev-util/gperf sys-devel/gettext "
                      "virtual/libintl app-text/libpaper dev-libs/boehm-gc app-text/wdiff",
                      "nls -cjk -emacs -latex -static-libs -vanilla", ""),
    "app-text/cpdf": ("dev-lang/ocaml dev-ml/findlib dev-ml/camlpdf", "ocamlopt -doc", ""),
    "app-text/uudeview": (AUTOTOOLS, "", "-std=gnu17 -fpermissive"),
}


def check(path, digest):
    with path.open("rb") as file:
        if hashlib.file_digest(file, "sha256").hexdigest() != digest:
            raise ValueError(f"SHA256 mismatch: {path}")


def generate(packages, staged, cpv, out):
    check(packages, PACKAGES)
    # The release table is one row group with over a GiB of VDB snapshots.
    for batch in pq.ParquetFile(packages).iter_batches(batch_size=128):
        index = batch.column("cpv").index(cpv).as_py()
        if index >= 0:
            row, = batch.slice(index, 1).to_pylist()
            break
    else:
        raise ValueError(f"missing release CPV: {cpv}")
    if row["tree_commit"] != TREE or row["deps_exit"] != 0:
        raise ValueError("wrong release tree or failed dependency resolution")
    root = staged / cpv
    check(root / "recipe.json", RECIPES[cpv])
    recipe = json.loads((root / "recipe.json").read_text())
    config, = [c for c in recipe["configurations"] if c["use"] == row["use"]]
    checks = []
    for name, digest in recipe["files"].items():
        check(root / "tree" / name, digest)
        # The source mirror has full Manifests. The Git tree has only DIST.
        if name.endswith("/Manifest"):
            lines = (root / "tree" / name).read_bytes().splitlines(keepends=True)
            digest = hashlib.sha256(b"".join(x for x in lines if x.startswith(b"DIST "))).hexdigest()
        checks.append(f"{digest}  /var/db/repos/gentoo/{name}")
    archive, = recipe["archives"]
    source = root / "build/distfiles" / archive["file"]
    check(source, archive["sha256"])
    checks.append(f"{archive['sha256']}  /seed/distfiles/{source.name}")

    deps, use, extra = PLANS[row["cp"]]
    installed = dict(json.loads(row.pop("dependencies")))
    required = {}
    for cp in deps.split():
        match, = [key for key in installed if key.startswith(cp + "-")
                  and key[len(cp) + 1].isdigit()]
        required[match] = installed[match]
    plan = dict(release=row, configuration=config, archive=archive,
                dependencies=required, package_use=use, extra_cflags=extra,
                requested="-O0 -g -pipe")
    out.mkdir(parents=True)
    (out / "plan.json").write_text(json.dumps(plan, indent=2) + "\n")
    (out / "checks").write_text("\n".join(checks) + "\n")
    shutil.copyfile(source, out / source.name)
    shutil.copyfile(Path(__file__).with_name("capture_text.sh"), out / "capture_text.sh")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packages", type=Path)
    parser.add_argument("staged", type=Path)
    parser.add_argument("cpv", choices=RECIPES)
    parser.add_argument("out", type=Path)
    generate(**vars(parser.parse_args()))
