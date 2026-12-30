"""Stream the pilot's reference root without cached data or signing credentials."""
import sys
import tarfile

# recovery-20261230/w001/part-01/build/filter.py, additionally excluding
# Portage's signing material and account password files. Keep public keys.
SKIP = ("corpus/", "dev/", "root/", "home/", "run/", "tmp/", "var/cache/",
        "etc/portage/gnupg/private-keys-v1.d", "etc/portage/gnupg/openpgp-revocs.d",
        "etc/portage/gnupg/pass", "etc/portage/gnupg/mykeyid", "etc/shadow", "etc/gshadow")


def stream(base, output):
    with tarfile.open(base, "r|", bufsize=2**20) as src, \
            tarfile.open(fileobj=output, mode="w|", bufsize=2**20) as dest:
        for item in src:
            path = item.name.removeprefix("./")
            if path == "var/db/repos/gentoo":
                return
            if not path.startswith(SKIP):
                dest.addfile(item, src.extractfile(item) if item.isreg() else None)
    raise ValueError("missing base repository boundary")


if __name__ == "__main__":
    stream(sys.argv[1], sys.stdout.buffer)
