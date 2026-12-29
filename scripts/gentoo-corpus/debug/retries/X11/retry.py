"""Generate offline X11 retry bundles from Gentoo29Source staging and release rows."""

import argparse
import hashlib
import json
from pathlib import Path

import pyarrow.parquet as pq

HERE = Path(__file__).resolve().parent
RELEASE = "5a1cf236ec31604aab5a8f4d89249a40b5620f6223e36fd30e1b3c2541c05c51"
TREE = "57dec8dc002a965c647f8d7acd4ffb459e7a31fc"
OPAQUE = "files/curses-hexedit-0.9.7-ncurses-opaque.patch"
# pkg-config checks, release providers, disabled target options
X = "xorg-proto libX11"
RULES = {
    "app-editors/curses-hexedit": ("ncurses", "ncurses autoconf automake", ""),
    "app-text/pspresent": ("x11", X + " ghostscript-gpl", "-xinerama"),
    "x11-misc/grabc": ("x11", X, ""),
    "x11-misc/gxmessage": (
        "glib-2.0 gtk+-3.0 pango",
        "glib gtk+ pango intltool gettext freetype libglvnd cairo",
        "",
    ),
    "x11-plugins/astime": (
        "x11 xext xpm ice sm",
        X + " libXext libXpm libICE libSM autoconf automake",
        "-jpeg",
    ),
    "x11-plugins/wmcalc": ("x11 xext xpm", X + " libXext libXpm", ""),
}


def verify(path, digest):
    with path.open("rb") as stream:
        if hashlib.file_digest(stream, "sha256").hexdigest() != digest:
            raise ValueError(f"SHA256 mismatch: {path}")


def providers(row, names):
    deps = json.loads(row["dependencies"])
    selected = {}
    for name in ["pkgconf", *names.split()]:
        matches = [
            (k, v)
            for k, v in deps
            if k.split("/")[1].startswith(name + "-")
            and k.split("/")[1][len(name) + 1].isdigit()
        ]
        if len(matches) != 1:
            raise ValueError((row["cpv"], name, matches))
        selected.update(matches)
    return selected


def bundle(stage, out, row, digest):
    cpv, cp = row["cpv"], row["cp"]
    modules, names, options = RULES[cp]
    verify(stage / "recipe.json", digest)
    recipe = json.loads((stage / "recipe.json").read_text())
    if recipe["cpv"] != cpv or row["tree_commit"] != TREE:
        raise ValueError(cpv)
    (archive,) = recipe["archives"]
    inputs = {
        Path(k).relative_to(cp): (stage / "tree" / k, v)
        for k, v in recipe["files"].items()
    }
    dist = Path("distfiles") / archive["file"]
    inputs[dist] = (stage / "build" / dist, archive["sha256"])
    checks = []
    for name, (path, sha) in inputs.items():
        verify(path, sha)
        target = out / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(path.read_bytes())
        checks.append(f"{sha}  {name}\n")
    (out / "checksums").write_text("".join(checks))
    (out / "modules").write_text(modules + "\n")
    use = row["package_use"]
    if options:
        use += f"={cpv} {options}\n"
    (out / "package.use").write_text(use)
    extra = [OPAQUE] if cp == "app-editors/curses-hexedit" else []
    flags = "-O0 -g -pipe"
    if cp == "x11-plugins/astime":
        flags += " -g3 -fgnu89-inline"
    (out / "cflags").write_text(flags + "\n")
    plan = {
        "source": recipe,
        "release": {
            k: row[k]
            for k in (
                "tree_commit",
                "build_ok",
                "lld_exit",
                "bfd_exit",
                "use",
                "package_use",
                "cflags",
                "cxxflags",
                "ldflags",
                "license",
                "restrict",
            )
        },
        "providers": providers(row, names),
        "requested": {"CFLAGS": flags, "CXXFLAGS": "-O0 -g -pipe"},
        "user_patches": extra,
    }
    (out / "plan.json").write_text(json.dumps(plan, indent=2, sort_keys=True) + "\n")
    print(cpv, *plan["providers"], *extra)


def generate(stage, release, out):
    verify(release, RELEASE)
    cpvs = (HERE / "packages").read_text().splitlines()
    rows = pq.read_table(release, filters=[("cpv", "in", cpvs)]).to_pylist()
    if sorted(r["cpv"] for r in rows) != sorted(cpvs):
        raise ValueError("missing or duplicate release row")
    locks = {
        Path(path).parent.as_posix(): sha
        for sha, path in (
            line.split() for line in (HERE / "recipes.sha256").read_text().splitlines()
        )
    }
    out.mkdir()
    for row in rows:
        cpv = row["cpv"]
        bundle(stage / cpv, out / cpv, row, locks[cpv])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("stage", "release", "out"):
        parser.add_argument(key, type=Path)
    generate(**vars(parser.parse_args()))
