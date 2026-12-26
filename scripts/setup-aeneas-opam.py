"""Build a small local opam repository for the saved bald image."""

from pathlib import Path
import re
import shutil
import sys

# The OCaml 5.3.0 solution of src/aeneas.opam at the pinned opam-repository
# revision. Use opam's build instructions, except for Menhir's missing manual.
PACKAGES = """
backoff.0.1.1 base-bigarray.base base-domains.base base-effects.base base-nnp.base
base-threads.base base-unix.base calendar.3.0.0 conf-gmp.5 conf-pkg-config.5 cppo.1.8.0
domain-local-await.1.0.1 domainslib.0.5.2 dune.3.25.0 easy_logging.0.8.2 fmt.0.11.0 logs.0.10.0
menhir.20260209 menhirCST.20260209 menhirGLR.20260209 menhirLib.20260209 menhirSdk.20260209
mtime.2.2.0 multicore-magic.2.3.2 ocaml.5.3.0 ocaml-base-compiler.5.3.0 ocaml-compiler.5.3.0
ocaml-compiler-libs.v0.17.0 ocaml-config.3 ocaml-options-vanilla.1 ocamlbuild.0.16.1
ocamlfind.1.9.8 ocamlgraph.2.2.0 optint.0.3.1 ppx_derivers.1.2.1 ppx_deriving.6.2.0
ppx_deriving_hash.0.1.5 ppx_deriving_yojson.3.10.0 ppxlib.0.39.0 progress.0.5.0 re.1.14.0
result.1.5 saturn.1.0.0 sexplib0.v0.17.0 stdlib-shims.0.3.0 terminal.0.5.0 thread-table.1.0.0
topkg.1.1.1 uucp.18.0.0 uutf.1.0.4 visitors.20260520 yojson.3.0.0 zarith.1.14
""".split()

# Use upstream GitHub tags for erratique.ch and Debian's upstream source
# archives for gitlab.inria.fr. These have different archive checksums.
TAGS = {
    "fmt": "4fccf14cc680517ea4efb08a884a0c41577ccf051b74d212dabdd8a981d81d5f",
    "logs": "329f72256eff1c8e7547e76380abcfda0eeff122985b42a5fd8da69f8eee881c",
    "mtime": "fd40ca6b091d2ae774f1132615c9daf902a855c30f6c43d0ed9c3c7acdbfc08d",
    "topkg": "986b494968b346743bc505998f89af1cfcbeac446df0572ef82767468ead08c0",
    "uucp": "314f0a5be83105d5c2213fec787cc63e51f35fefddc554fea9d12ecae50a76c5",
    "uutf": "29efadd34bc54361b23883e0acc6f9fb7deafa7940fbd9689b34ea5faa573c0a",
}


def archive(name, version):
    debian = "https://deb.debian.org/debian/pool/main"
    if name.startswith("menhir"):
        return (f"{debian}/m/menhir/menhir_{version}+ds.orig.tar.xz",
                "f7f8535e1b95c693be8805bc6eaa624a3f4d0c1bbdfcdf5d76ae1e00e5147a80")
    if name == "visitors":
        return (f"{debian}/o/ocaml-visitors/ocaml-visitors_{version}.orig.tar.xz",
                "5ea307b0ceb92bf82faf9b456db57d0473ffb034cf1bfff71beafbd04e6735ac")
    if name in TAGS:
        return f"https://github.com/dbuenzli/{name}/archive/refs/tags/v{version}.tar.gz", TAGS[name]


def prepare(source, dest):
    dest.mkdir(exist_ok=True)
    (dest / "repo").write_text('opam-version: "2.0"\n')
    for package in PACKAGES:
        name, version = package.split(".", 1)
        path = Path("packages") / name / package
        shutil.copytree(source / path, dest / path, dirs_exist_ok=True)
        if replacement := archive(name, version):
            url, digest = replacement
            opam = dest / path / "opam"
            block = f'url {{\n  src: "{url}"\n  checksum: "sha256={digest}"\n}}'
            text, count = re.subn(r"^url \{.*?^\}", block, opam.read_text(), flags=re.M | re.S)
            if count != 1:
                raise ValueError(f"Expected one source for {package}")
            if name == "menhir":
                # Debian omits the generated PDF/HTML manual from its source tarball.
                text = text.replace("build: [", 'build: [\n  ["sed" "-i" "/^(include dune.manual)$/d" "doc/dune"]')
            opam.write_text(text)


if __name__ == "__main__":
    prepare(Path(sys.argv[1]), Path(sys.argv[2]))
