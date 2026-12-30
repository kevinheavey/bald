"""Stream the verified pilot base into docker import, excluding private key material."""

from pathlib import Path
import sys
import tarfile


EXCLUDE = ("corpus", "dev", "root", "home", "run", "tmp", "var/cache",
           "etc/portage/binrepos.conf")
# Signed Gentoo binpkgs need the public verification material only.
PUBLIC = {"etc/portage/gnupg/pubring.kbx", "etc/portage/gnupg/trustdb.gpg"}


def filtered(base, dest):
    with tarfile.open(base, "r|", bufsize=1 << 20) as src, tarfile.open(
            mode="w|", fileobj=dest, bufsize=1 << 20) as out:
        for entry in src:
            path = entry.name.removeprefix("./")
            if path == "var/db/repos/gentoo":
                break
            if path.startswith("etc/portage/gnupg/") and path not in PUBLIC:
                continue
            if any(path == d or path.startswith(d + "/") for d in EXCLUDE):
                continue
            out.addfile(entry, src.extractfile(entry) if entry.isreg() else None)


if __name__ == "__main__":
    filtered(Path(sys.argv[1]), sys.stdout.buffer)
