"""Recover private Flex and Readline notice evidence from public release bytes."""

import argparse
import hashlib
import json
import subprocess
import tarfile
from pathlib import Path

import duckdb
import zstandard

FLEX = "sys-devel/flex-2.6.4-r6"
READLINE = "sys-libs/readline-8.3_p6-r1"
TREE = "57dec8dc002a965c647f8d7acd4ffb459e7a31fc"
HF = "https://huggingface.co/datasets/kheavey/gentoo-linker-corpus"
ROOT = HF + "/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e/"
PILOT = ROOT + "gentoo-debug/recovery-20261230/w001/part-01/"
SOURCE = HF + "-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394/"
GENTOO = f"https://raw.githubusercontent.com/gentoo/gentoo/{TREE}/sys-devel/flex/"
MANIFESTS = {
    ROOT: "15fcf78035ec77548649f4b21c7240e33208027383ad06aaa8165511c6765f02",
    PILOT: "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd",
    SOURCE: "4a59b7efeca172f5aa8ed7882ae812cd8c213084ab82fc4decba748fa8b1e7f3",
}
FLEX_FILES = {
    "Manifest": "1a444f81812f573f7a5e793cf41b9dcaf1db0804011b045cbc377e254650483b",
    "flex-2.6.4-r6.ebuild": "e7a127f61e9536579b03f14454d494040a324df04048f56e6ee79187936a313f",
    "files/flex-2.6.4-libobjdir.patch": "4654e3b9aa13e220b12b797335ed910b4c15ce553848ec2a54f728f0ca550110",
    "files/flex-2.6.4-fix-build-with-glibc2.26.patch": "daea2c95a45a7496ca9fca7cd7cb9a85b85b2633b9e4e313f25a0ddbc09af9cf",
    "files/flex-2.6.4-fix-apple-m1-crash-by-explicit-pointer-cast.patch": "2caaf3406c7ec62424e740911c026c156f05d2079daf48de2ebe7933a6d669b1",
    "files/flex-2.6.4-fix-malloc-prototype.patch": "36f8780afbb24533bdd6ebcc9ee18c893235ff8d1bf85020b25c7c6907903be0",
}
DIST = "https://distfiles.gentoo.org/distfiles/"
ARCHIVES = {
    "32/flex-2.6.4.tar.gz": "e87aae032bf07c26f85ac0ed3250998c37621d95f8bd748b31f15b33c45ee995",
    "e6/flex-2.6.4-autotools-regenerate.patch.xz": "41322c6454c9dd5c54676ddcac8e6ad124739c534f34893c32a503c72cc01b95",
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def fetch(url, byte_range=None):
    args = ["curl", "-qfsSL", "--retry", "3", "--proto", "=https"]
    if byte_range:
        args.extend(["--range", byte_range])
    return subprocess.check_output([*args, url])


class Release:
    def __init__(self, cache, offline):
        self.cache = cache
        self.offline = offline
        cache.mkdir(parents=True, exist_ok=True)
        self.hashes = {GENTOO: FLEX_FILES, DIST: ARCHIVES}
        for base, digest in MANIFESTS.items():
            manifest = self.file(base, "SHA256SUMS", digest)
            self.hashes[base] = dict(
                line.split("  ", 1)[::-1] for line in manifest.read_text().splitlines()
            )

    def file(self, base, name, digest=None):
        digest = digest or self.hashes[base][name]
        path = self.cache / digest
        if not path.exists() and not self.offline:
            data = fetch(base + name)
            if sha(data) != digest:
                raise ValueError(f"download mismatch: {name}")
            path.write_bytes(data)
        with path.open("rb") as stream:
            if hashlib.file_digest(stream, "sha256").hexdigest() != digest:
                raise ValueError(f"cache mismatch: {name}")
        return path

    def rows(self, base, name, query, params=()):
        path = self.file(base, name + ".parquet")
        return duckdb.execute(query, [str(path), *params]).fetchall()

    def verify_object(self, digest, size, pack, offset, stored):
        path = self.cache / (digest + ".zst")
        if not path.exists() and not self.offline:
            data = fetch(ROOT + pack, f"{offset}-{offset + stored - 1}")
        else:
            data = path.read_bytes()
        if len(data) != stored:
            raise ValueError(f"bad range length for {pack}")
        raw = zstandard.decompress(data, max_output_size=size)
        if len(raw) != size or sha(raw) != digest:
            raise ValueError(f"object mismatch: {digest}")
        if not path.exists():
            path.write_bytes(data)


def inputs(release):
    query = """
        SELECT i.owner, i.sha256, i.size, i.path, i.real_path, i.symlinks,
               i.response_file, count(*), min(case_id)
        FROM (SELECT case_id, unnest(inputs) AS i FROM read_parquet(?))
        WHERE i.owner IN (?, ?) GROUP BY ALL ORDER BY 1,2,4,5,6,7
    """
    if release.rows(PILOT, "invocations", query, (FLEX, READLINE)):
        raise ValueError("unexpected pilot ownership")
    objects = {}
    for owner, digest, size, path, real, links, response, count, case in release.rows(
        ROOT, "invocations", query, (FLEX, READLINE)
    ):
        identity = dict(owner=owner, size=size, installed_path=real or path)
        obj = objects.setdefault(digest, dict(**identity, aliases=[]))
        if any(obj[key] != value for key, value in identity.items()):
            raise ValueError(f"conflicting input: {digest}")
        obj["aliases"].append(
            dict(
                path=path,
                symlinks=json.loads(links),
                response_file=response,
                occurrences=count,
                example_case=case,
            )
        )
    if len(objects) != 3:
        raise ValueError("incomplete release input set")
    for digest, obj in objects.items():
        [(size, pack, offset, stored, packages)] = release.rows(
            ROOT,
            "objects",
            """SELECT size, pack, "offset", stored_size, packages
            FROM read_parquet(?) WHERE shared AND sha256=?""",
            (digest,),
        )
        if size != obj["size"]:
            raise ValueError("inconsistent object size")
        release.verify_object(digest, size, pack, offset, stored)
        obj.update(
            pack=ROOT + pack, offset=offset, stored_size=stored, packages=packages
        )
    return objects


def verify_distfile(manifest, name, path):
    data = path.read_bytes()
    expected = (
        f"DIST {Path(name).name} {len(data)} BLAKE2B {hashlib.blake2b(data).hexdigest()} "
        f"SHA512 {hashlib.sha512(data).hexdigest()}"
    )
    if expected not in manifest.read_text().splitlines():
        raise ValueError(f"Gentoo Manifest mismatch: {name}")


def provenance(release, cpv):
    [(license_name, restrict, use, tree)] = release.rows(
        ROOT,
        "packages",
        'SELECT license, "restrict", "use", tree_commit FROM read_parquet(?) WHERE cpv=?',
        (cpv,),
    )
    [(expression,)] = release.rows(
        ROOT,
        "licenses",
        "SELECT license FROM read_parquet(?) WHERE cpv=? AND list_contains(uses, 'input')",
        (cpv,),
    )
    if tree != TREE or expression != license_name:
        raise ValueError("inconsistent release package")
    configs = release.rows(
        SOURCE,
        "configurations",
        'SELECT "use", ebuild, ebuild_sha256, files FROM read_parquet(?) WHERE cpv=?',
        (cpv,),
    )
    archives = release.rows(
        SOURCE,
        "sources",
        "SELECT file, sha256, size, license FROM read_parquet(?) WHERE cpv=?",
        (cpv,),
    )
    files = []

    def add(base, name):
        path = release.file(base, name)
        files.append(dict(url=base + name, sha256=path.name, size=path.stat().st_size))
        return path

    if cpv == FLEX:
        if configs or archives:
            raise ValueError("unexpected Flex source records")
        for name in FLEX_FILES:
            add(GENTOO, name)
        for name in ARCHIVES:
            verify_distfile(release.file(GENTOO, "Manifest"), name, add(DIST, name))
        archive = "32/flex-2.6.4.tar.gz"
        base = DIST
    else:
        [(flags, ebuild, digest, names)] = configs
        if flags != use or add(SOURCE, ebuild).name != digest:
            raise ValueError("configuration mismatch")
        directory = "gentoo/sys-libs/readline/"
        manifest = add(SOURCE, directory + "Manifest")
        indexed = {name: (digest, size, lic) for name, digest, size, lic in archives}
        if set(indexed) != set(names):
            raise ValueError("archive selection mismatch")
        for name in names:
            path = add(SOURCE, name)
            verify_distfile(manifest, name, path)
            if indexed[name] != (path.name, path.stat().st_size, expression):
                raise ValueError("inconsistent source index")
        for patch in (
            "5.0-no_rpath",
            "7.0-headers",
            "8.0-headers",
            "8.3_p6-single-byte-prompt-reprint",
        ):
            add(SOURCE, directory + f"files/readline-{patch}.patch")
        archive = "distfiles/23/readline-8.3.tar.gz"
        base = SOURCE
    return dict(
        license=expression,
        restrict=restrict,
        use=use,
        tree=tree,
        files=files,
        archive=base + archive,
    ), release.file(base, archive)


def notices(release, out, cpv, recipe, archive):
    def save(name, data):
        path = out / name
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_bytes(data)
        return dict(path=name, sha256=sha(data))

    upstream = []
    with tarfile.open(archive, "r:gz") as tar:

        def include(name):
            upstream.append(save(name, tar.extractfile(name).read()))

        if cpv == FLEX:
            for name in ("COPYING", "AUTHORS", "src/libmain.c", "src/libyywrap.c"):
                include("flex-2.6.4/" + name)
            notes = [
                "Compare Gentoo FLEX advertising acknowledgement with upstream COPYING and runtime headers.",
                "The scanner skeleton permission concerns generated scanners. Do not extend it to libfl.a.",
            ]
        else:
            include("readline-8.3/COPYING")
            include("readline-8.3/README")
            for name in sorted(tar.getnames()):
                if name.count("/") == 1 and name.endswith((".c", ".h")):
                    data = tar.extractfile(name).read()
                    end = data.index(b"*/", data.index(b"Copyright")) + 2
                    upstream.append(save(name + ".header", data[:end]))
            notes = [
                "No linking exception identified. Check README Usage on shared and static linking, GPL versions and corresponding source."
            ]
    token = recipe["license"].removesuffix("+")
    name = "gentoo/licenses/" + token
    text = save(name, release.file(SOURCE, name).read_bytes())
    return dict(
        license=recipe["license"],
        restrict=recipe["restrict"],
        upstream=upstream,
        texts={token: text},
        exceptions=notes,
    )


def recover(cache, out, offline):
    duckdb.execute("SET threads=3")
    release = Release(cache, offline)
    objects = inputs(release)
    out.mkdir(parents=True)
    owners, recipes = {}, {}
    for cpv in (FLEX, READLINE):
        recipes[cpv], archive = provenance(release, cpv)
        owners[cpv] = notices(release, out, cpv, recipes[cpv], archive)
    report = dict(
        owners=owners,
        inputs=objects,
        provenance=recipes,
        manifests=MANIFESTS,
        review_required=True,
    )
    (out / "flex.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--offline", action="store_true")
    recover(**vars(parser.parse_args()))
