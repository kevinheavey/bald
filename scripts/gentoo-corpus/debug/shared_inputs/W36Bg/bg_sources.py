"""Pinned bglibs source, patch and notice evidence. Never source an ebuild."""

import re
import subprocess
import tempfile
from pathlib import Path

import pyarrow.parquet as pq

from base_evidence import members
from pilot.part2.extract import check_manifest
from pilot.wave32part07.extract07 import scan
from review_owners import require, sha
from shared_inputs.Flex.recover_flex import PILOT, SOURCE, fetch

PF = "bglibs-2.04-r5"
CPV = "dev-libs/" + PF
PACKAGE = "bglibs-2.04"
FOLDER = "gentoo/dev-libs/bglibs/"
EBUILD = FOLDER + PF + ".ebuild"
ARCHIVE = "distfiles/b4/bglibs-2.04.tar.gz"
DIST = Path(ARCHIVE).name
UPSTREAM = "https://untroubled.org/bglibs/archive/" + DIST
LICENSE = "LGPL-2.1+"
USE = "abi_x86_64 amd64 elibc_glibc kernel_linux"
INHERITED = "toolchain-funcs flag-o-matic dot-a"
TEXTS = ("LGPL-2.1", "LGPL-2", "GPL-2")

# The existing scanner captures marked C and header comments, including interior
# blocks. Overrides select inclusive lines, keeping the extra credits as well.
SELECTION = {
    "root": PACKAGE,
    "inventory": "582d3a79be28102b42b9b344148ac7e2e64ceb94bbb561e79a211d33d3e5860a",
    "members": {
        "README": None, "COPYING": None, "ANNOUNCEMENT": None, "NEWS": None,
        "ChangeLog": [(3334, 3342), (4795, 4799)],
        "bglibs-2.04.spec": [(1, 11)],
        "bg-installer.1": [(116, 117)],
        "bg-installer.cli": [(133, 134)],
        "cli-generate.1": [(235, 236)],
        "include/sha1.h": [(1, 7)],
        "crypto/md4.c": [(1, 21), (182, 184)],
        "crypto/md5.c": [(1, 22), (237, 239)],
        "crypto/surf.c": [(1, 20), (28, 39), (99, 99)],
        "crypto/sha256.c": [(1, 17), (26, 26), (201, 202)],
        "crypto/sha384.c": [(1, 20), (76, 77)],
        "crypto/sha512.c": [(1, 20), (82, 82), (231, 232)],
        "net/dns_resolvconfrewrite.c": [(110, 127)],
        "crc-gentab.c": [(8, 12)],
        "crc/gcrc16rfl.c": [(17, 22)],
        "crc/gcrc32rfl.c": [(17, 24), (47, 47)],
        "crc/gcrc16fwd.c": [(16, 19)],
    },
}

NOTES = [
    "Resolve GPL-2+ in crypto/surfrand.c before redistribution. Both libbg DSOs "
    "export its functions. The Gentoo and README LGPL-2.1+ label, old NEWS "
    "license change and RPM spec GPL field do not settle the per-file terms.",
    "Check GPL-2+ in pwcmp/client.c, hex_encode.c and module.c separately. "
    "These belong to other installed archives.",
    "Retain the GNU Library GPL v2 or later headers, FSF, Drepper, Guenter and "
    "Plumb credits. Check the Matsumoto/Nishimura contact and reference language "
    "and Cokus request in misc/random.c. No mail was sent.",
    "Check the public-domain claims and modifications for Bernstein, djbdns, "
    "Reid and CDB, generated files, bundled docs and unmarked sources. "
    "Review contacts, source provision, modifications, static and dynamic "
    "relinking duties and dependencies. No linking exception assumed.",
    "HTML documentation ships even without USE=doc. The nine jquery.js notices "
    "include MIT, BSD and GPL terms. Check precise versions, complete texts "
    "and other generated documentation separately if distributing those files.",
]


def rows(release, base, table, cpv=CPV):
    path = release.file(base, table + ".parquet")
    return pq.read_table(path, filters=[("cpv", "=", cpv)]).to_pylist()


def patched(archive, patches):
    """Apply only the verified patch series to regular files in a scratch tree."""
    names = {n.decode() for patch in patches.values()
             for n in re.findall(rb"^--- a/([a-zA-Z0-9_./-]+)$", patch, re.M)}
    originals = members(archive, {PACKAGE + "/" + n for n in names})
    with tempfile.TemporaryDirectory() as tmp:
        for name in names:
            require(not Path(name).is_absolute() and ".." not in Path(name).parts, name)
            path = Path(tmp) / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(originals[PACKAGE + "/" + name])
        for name, patch in patches.items():
            result = subprocess.run(
                ["patch", "-p1", "--batch", "--forward", "--fuzz=0", "--no-backup-if-mismatch"],
                cwd=tmp, input=patch, capture_output=True,
            )
            require(result.returncode == 0, f"cannot apply {name}")
        return {name: (Path(tmp) / name).read_bytes() for name in sorted(names)}


def prepare(ebuild, files):
    """Reproduce the three literal src_prepare edits without running the recipe."""
    require(all(cmd in ebuild for cmd in (
        b"'/^all:/s|selftests||' Makefile", b"'/selftests/d' TARGETS",
        b"'s/#ifdef SELFTEST_MAIN/#ifdef UNDEFINED/'", b"-i net/resolve_ipv4addr.c",
    )), "unexpected src_prepare")
    name = "net/resolve_ipv4addr.c"
    edits = {
        "Makefile": re.sub(rb"(?m)^(all:.*)selftests", rb"\1", files["Makefile"]),
        "TARGETS": re.sub(rb"(?m)^.*selftests.*\n", b"", files["TARGETS"]),
        name: files[name].replace(b"#ifdef SELFTEST_MAIN", b"#ifdef UNDEFINED"),
    }
    require(all(files[n] != body for n, body in edits.items()), "unchanged src_prepare input")
    return edits


def source(release, tree, cross_check):
    (row,) = rows(release, SOURCE, "sources")
    configs = sorted(rows(release, SOURCE, "configurations"), key=lambda c: c["use"])
    require(
        row["file"] == ARCHIVE and row["license"] == LICENSE
        and [c["use"] for c in configs] == [USE, USE + " test"]
        and not rows(release, SOURCE, "variants") and not rows(release, SOURCE, "problems"),
        "unexpected source selection",
    )
    archive = release.file(SOURCE, ARCHIVE, row["sha256"])
    require(archive.stat().st_size == row["size"], "source size")
    files = {}

    def get(name, kind=None):
        path = release.file(SOURCE, name)
        data = path.read_bytes()
        files[name] = sha(data)
        if kind:
            check_manifest(manifest, kind, Path(name).name, data)
        return data

    manifest = get(FOLDER + "Manifest").decode()
    check_manifest(manifest, "DIST", DIST, archive.read_bytes())
    thin = "".join(line for line in manifest.splitlines(True) if line.startswith("DIST ")).encode()
    ebuild = get(EBUILD, "EBUILD")
    require(
        all(c["ebuild"] == EBUILD and c["ebuild_sha256"] == sha(ebuild)
            and c["files"] == [ARCHIVE] and c["base_recipe"] is False for c in configs)
        and f'LICENSE="{LICENSE}"' in ebuild.decode().splitlines(),
        "ebuild or archive disagreement",
    )
    get(FOLDER + "metadata.xml", "MISC")
    order = re.findall(r'"[$][{]FILESDIR[}]"/([\w.-]+\.patch)', ebuild.decode())
    patches = {n: get(FOLDER + "files/" + n, "AUX") for n in order}
    require(len(order) == 6 and sorted(patches) == sorted(
        line.split()[1] for line in manifest.splitlines() if line.startswith("AUX ")
    ), "incomplete patch list")
    eclasses = {name: get(f"gentoo/eclass/{name}.eclass") for name in INHERITED.split()}
    if cross_check:
        for url in [UPSTREAM, "https://distfiles.gentoo.org/" + ARCHIVE]:
            require(fetch(url) == archive.read_bytes(), f"upstream mismatch {url}")
        texts = {"gentoo/licenses/" + n: release.hashes[SOURCE]["gentoo/licenses/" + n]
                 for n in TEXTS}
        for name, digest in (files | texts).items():
            url = f"https://raw.githubusercontent.com/gentoo/gentoo/{tree}/" + name[7:]
            expected = sha(thin) if name.endswith("/Manifest") else digest
            require(sha(fetch(url)) == expected, f"tree mismatch {name}")

    inventory, pieces = scan(archive, SELECTION)
    changed = patched(archive, patches)
    # Only regular members are read. The source alias include/bglibs -> .
    # is never materialized or traversed.
    wanted = {"Makefile", "INSTHIER", "VERSION", "NEWS", "ANNOUNCEMENT", "README",
              "COPYING", "ChangeLog", "TODO", "doc/html/jquery.js", "LIBVERSION"}
    wanted.update(name for name in inventory if name.endswith(".h"))
    wanted.update(("TARGETS", "choose.sh"))
    for feature in re.findall(rb"\./choose [clr]+\s+(\w+)", changed["Makefile"]):
        wanted.update(f"sys/has{feature.decode()}.h{i}" for i in (0, 1))
    docs = members(archive, {PACKAGE + "/" + name for name in wanted})
    originals = {k.removeprefix(PACKAGE + "/"): v for k, v in docs.items()}
    require(originals["VERSION"] == b"bglibs 2.04\n" and originals["LIBVERSION"] == b"2:0:0\n",
            "version mismatch")
    # Keep the nine marked notices in the shipped documentation separate from
    # the sources that built the library. Do not stage any executable script.
    js = originals["doc/html/jquery.js"]
    comments = list(re.finditer(rb"/\*!.*?\*/", js, re.S))
    require(len(comments) == 9, "unexpected bundled documentation notices")
    for match in comments:
        pieces[f"doc/html/jquery.js.{match.start()}-{match.end()}.txt"] = match[0]
    pieces["Gentoo-" + PF + ".ebuild.txt"] = ebuild.split(b"\n\n", 1)[0] + b"\n"
    for name, data in eclasses.items():
        header, marker, _ = data.partition(b"# @SUPPORTED_EAPIS:")
        require(marker and b"GNU General Public License v2" in header, "unexpected eclass header")
        pieces["Gentoo-" + name + ".eclass.txt"] = header
    # Keep patch author lines with their provenance. Do not stage whole diffs.
    for name, data in patches.items():
        credits = re.findall(rb"^From: .+$", data, re.M)
        if credits:
            pieces["Gentoo-" + name + ".txt"] = b"\n".join(credits) + b"\n"
    edits = prepare(ebuild, originals | changed)
    prepared = originals | changed | edits
    for name in prepared.keys() & inventory.keys():
        for start, end, _ in inventory[name]["ranges"]:
            require(pieces[f"{name}.{start}-{end}.txt"] in prepared[name],
                    f"selected notice changed during preparation: {name}")
    detail = {
        "configurations": configs, "selected_use": USE, "source": row, "upstream": UPSTREAM,
        "files": files, "tree_manifest_sha256": sha(thin), "patch_order": order,
        "patched_sha256": {k: sha(v) for k, v in changed.items()},
        "prepared_sha256": {k: sha(v) for k, v in edits.items()},
        "jquery_sha256": sha(js),
        "members": inventory, "inventory_sha256": SELECTION["inventory"],
        "original_rules": {n: sha(originals[n]) for n in ("Makefile", "INSTHIER", "choose.sh", "TARGETS")},
    }
    return detail, prepared, pieces


def notices(release, pieces, out):
    def save(name, data):
        require(data.strip() and b"\0" not in data and Path(name).name == name, name)
        path = out / "W36Bg" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as stream:
            stream.write(data)
        return {"path": "W36Bg/" + name, "sha256": sha(data)}

    upstream = [save(n.replace("/", "__"), b) for n, b in sorted(pieces.items())]
    texts = {}
    for name in TEXTS:
        data = release.file(SOURCE, "gentoo/licenses/" + name).read_bytes()
        key = "notices/" + name + ".txt"
        if key in release.hashes[PILOT]:
            require(release.file(PILOT, key).read_bytes() == data, "pilot terms differ")
        texts[name] = save(name, data)
    return dict(license=LICENSE, restrict="", redistributable=False, upstream=upstream,
                texts=texts, exceptions=NOTES)
