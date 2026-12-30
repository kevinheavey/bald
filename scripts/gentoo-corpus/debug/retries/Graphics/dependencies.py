"""Copy or fetch public dependency distfiles before the offline build."""

import argparse
import hashlib
from pathlib import Path
import subprocess


def stage(tree, job, cache, fetch=False):
    names = set(Path(__file__).with_name("distfiles.txt").read_text().splitlines())
    for path in (job / "ebuilds").read_text().splitlines():
        ebuild = tree / path
        if not ebuild.is_file():
            raise ValueError(path)
        manifest = ebuild.with_name("Manifest")
        if not manifest.exists():  # virtual packages
            continue
        for line in manifest.read_text().splitlines():
            if not line.startswith("DIST "):
                continue
            _, name, size, *pairs = line.split()
            if name not in names:
                continue
            hashes = dict(zip(pairs[::2], pairs[1::2], strict=True))
            src = cache / name
            if fetch and not src.exists():
                cache.mkdir(exist_ok=True, parents=True)
                bucket = hashlib.blake2b(name.encode()).hexdigest()[:2]
                url = f"https://distfiles.gentoo.org/distfiles/{bucket}/{name}"
                subprocess.run(["curl", "-qfsSL", "--retry", "2", "--remove-on-error",
                                url, "-o", str(src)], check=True)
            data = src.read_bytes()
            if (len(data) != int(size) or hashlib.blake2b(data).hexdigest() != hashes["BLAKE2B"]
                    or hashlib.sha512(data).hexdigest() != hashes["SHA512"]):
                raise ValueError(f"Manifest mismatch: {name}")
            (job / "seed/distfiles" / name).write_bytes(data)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tree", type=Path)
    parser.add_argument("job", type=Path)
    parser.add_argument("cache", type=Path)
    parser.add_argument("--fetch", action="store_true")
    args = parser.parse_args()
    stage(args.tree, args.job, args.cache, args.fetch)
