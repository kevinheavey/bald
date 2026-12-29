"""Generate offline /seed overlays for the recovery-20261229-b capture driver."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil

import pyarrow.parquet as pq

HERE = Path(__file__).resolve().parent
RELEASE = "ccdc15369331c3f30017552b19ee2e2250848f6e"
SOURCES = "d816a027f196fc4fa25e17e3fa50815deac0e394"
PACKAGES = "5a1cf236ec31604aab5a8f4d89249a40b5620f6223e36fd30e1b3c2541c05c51"
LINKS = "0034a69853a423494e2bcf6a69b27b3cbd75790d293f93db39f4fdecb870fbd5"
FLAGS = "-O0 -g -pipe -g3 -fno-eliminate-unused-debug-symbols -fno-eliminate-unused-debug-types"
LIBTOOL = "dev-build/libtool-2.5.4"
FROTZ = "games-engines/frotz-2.55-r1"
LOGSENTRY = "app-admin/logsentry-1.1.1-r3"
# recipe.json from Gentoo29Source c177c315. Each pins the complete file map.
PINS = {
    "app-admin/apachetop-0.23.2": "44a95dae0c49bf701a7cdbbe83fa4307d63105d43728e72711086020eac5f5b6",
    "app-admin/logsentry-1.1.1-r3": "75b818f342c9f74c019e12c3eb3cca2b5ffd46d4056cb6788bc65c97e9ee01c1",
    "app-admin/testdisk-7.2-r1": "ffa9a6e64ddab59708ed5f0f448fe28590ae49c4923e4e33a967ec2fb5be99c2",
    "app-misc/screen-4.9.1-r2": "78021b8b49099a0cb34631309b718162fabda3bb03bc14e91a5c778459db687a",
    "dev-build/libtool-2.5.4": "5ab66eb9f8c46c1da7c22b5e936d315a18c363e8fc8bc39eeaa14c7c898d1795",
    "games-engines/frotz-2.55-r1": "819059b155cba7e9595e53340d2edc90b90ab50f5bba63b22766c3fce9acbe2e",
    "sci-mathematics/lpsolve-5.5.2.14": "9000a48bffe44bec56fbe5ac1ecd1983f864ab53d256090e19f677f2fc5683b3",
}
DEPS = {
    "app-admin/apachetop-0.23.2": "ncurses readline libpcre2 pkgconf",
    LOGSENTRY: "mailx",
    "app-admin/testdisk-7.2-r1": "sudo util-linux e2fsprogs ncurses zlib",
    "app-misc/screen-4.9.1-r2": "ncurses pam",
    LIBTOOL: "gnuconfig autoconf automake",
    FROTZ: "ncurses pkgconf",
    "sci-mathematics/lpsolve-5.5.2.14": "",
}


def verify(path, expected):
    with path.open("rb") as stream:
        if hashlib.file_digest(stream, "sha256").hexdigest() != expected:
            raise ValueError(f"checksum mismatch: {path}")


def targets(cpv, links):
    phase = "install" if cpv == LOGSENTRY else "compile"
    if cpv == LIBTOOL:
        if not links or any(r["role"] != "configure-probe" for r in links):
            raise ValueError("unexpected libtool baseline")
        return [dict(phase=phase, role="build-internal",
                     path="libtool-2.5.4/libltdl/.libs/libltdl.so.7.3.3")]
    result = []
    for r in links:
        if r["role"] == "shipped" and r["ebuild_phase"] == phase and r["exit"] == 0:
            path = Path(r["cwd"], r["output"]).relative_to(Path("/var/tmp/portage", cpv, "work"))
            result.append(dict(phase=phase, role="shipped", path=str(path), case_id=r["case_id"]))
    if not result:
        raise ValueError(f"no shipped release target for {cpv}")
    return result


def generate(stage, out, row, links):
    cpv = row["cpv"]
    root = stage / cpv
    verify(root / "recipe.json", PINS[cpv])
    recipe = json.loads((root / "recipe.json").read_text())
    config, = recipe["configurations"]
    if (recipe["revision"] != SOURCES or config["cpv"] != cpv
            or set(config["use"].split()) != set(row["use"].split())):
        raise ValueError(f"source configuration mismatch: {cpv}")
    checks = []
    for name, digest in recipe["files"].items():
        verify(root / "tree" / name, digest)
        checks.append(f"{digest}  /var/db/repos/gentoo/{name}")
    archive, = recipe["archives"]
    dist = root / "build/distfiles" / archive["file"]
    verify(dist, archive["sha256"])
    checks.append(f"{archive['sha256']}  /var/cache/distfiles/{dist.name}")

    wanted = set(DEPS[cpv].split()) | {"gcc", "glibc", "binutils"}
    deps = {name: data for name, data in json.loads(row["dependencies"])
            if re.split(r"-[0-9]", name.split("/")[1], 1)[0] in wanted}
    if wanted - {re.split(r"-[0-9]", n.split("/")[1], 1)[0] for n in deps}:
        raise ValueError(f"incomplete release dependency evidence: {cpv}")
    use = [i.lstrip("+-") for i in row["iuse"].split()]
    switches = [i if i in row["use"].split() else "-" + i for i in use]
    plan = dict(release=RELEASE, sources=SOURCES, cpv=cpv, tree=row["tree_commit"],
                files=recipe["files"], archives=recipe["archives"], dependencies=deps,
                release_use=row["use"], release_ldflags=row["ldflags"],
                release_cflags=row["cflags"], release_cxxflags=row["cxxflags"],
                flags=FLAGS, targets=targets(cpv, links), release_links=links)
    seed = out / cpv
    (seed / "distfiles").mkdir(parents=True)
    shutil.copyfile(dist, seed / "distfiles" / dist.name)
    if cpv == FROTZ:
        patch = HERE / "frotz.patch"
        shutil.copyfile(patch, seed / patch.name)
        plan["patch_sha256"] = hashlib.sha256(patch.read_bytes()).hexdigest()
        checks.append(f"{plan['patch_sha256']}  /seed/frotz.patch")
    (seed / "retry.json").write_text(json.dumps(plan, indent=2, sort_keys=True) + "\n")
    (seed / "packages").write_text(cpv + "\n")
    (seed / "checks").write_text("\n".join(checks) + "\n")
    (seed / "use").write_text(" ".join(["=" + cpv, *switches]) + "\n" if use else "")
    ebuild = config["ebuild"].removeprefix("gentoo/")
    script = (HERE / "compile.sh").read_text().replace("@EBUILD@", ebuild).replace("@FLAGS@", FLAGS)
    (seed / "compile.sh").write_text(script)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stage", "packages", "links", "out"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    verify(args.packages, PACKAGES)
    verify(args.links, LINKS)
    filters = [("cpv", "in", list(PINS))]
    rows = pq.read_table(args.packages, filters=filters).to_pylist()
    columns = ["cpv", "case_id", "cwd", "output", "role", "ebuild_phase", "exit"]
    links = pq.read_table(args.links, columns=columns, filters=filters).to_pylist()
    if sorted(r["cpv"] for r in rows) != sorted(PINS):
        raise ValueError("expected one release record per CPV")
    args.out.mkdir()
    for row in rows:
        generate(args.stage, args.out, row, [r for r in links if r["cpv"] == row["cpv"]])


if __name__ == "__main__":
    main()
