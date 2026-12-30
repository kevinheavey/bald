"""Independently compare public upstream releases to an offline W36Mnl extraction."""

import argparse
import json
import re
import subprocess
import tempfile
from pathlib import Path

from bind36 import EVIDENCE, recovered
from mnl_sources import CP, DIST, EBUILD, PACKAGE, PF, require, sha, wave

RAW = "https://raw.githubusercontent.com"
GENTOO = RAW + "/gentoo/gentoo/"
EARLIER = "348e09172f95b0ff3dc2334931e62a8c9ef4ef14"
LINUX = RAW + "/torvalds/linux/c1be5a5b1b355d40e6cf79cc979eb66dafa24ad1"
UPSTREAM = "https://www.netfilter.org/projects/libmnl/files"
MIRROR = "https://distfiles.gentoo.org/distfiles"
SIGNER = "37D964ACC04981C75500FB9BD55D978A8A1420E4"
KEY = "netfilter-gpg-0xD55D978A8A1420E4.txt"
HEADERS = {
    "netlink.h": "aeb823519a4b5ec745d35a896ea1b4b2fb88f3a55678ab87b6ee111902239db6",
    "socket.h": "50c66087f56d7dd27d5c24110376a91f6bc17d34654dcedc0d27aa276dda51fd",
    "netfilter/nfnetlink_conntrack.h": "4fba8adc1574dad78703faad9f57be8398cfc80b9d4169b7700a7b801876e357",
}


def signature(cache, key):
    # No personal keyring, agent, trust settings, or key retrieval.
    with tempfile.TemporaryDirectory() as home:
        ring = str(Path(home) / "netfilter.gpg")
        command = ["gpg", "--no-options", "--homedir", home, "--batch", "--no-autostart"]
        subprocess.run([*command, "--dearmor", "--output", ring], input=key, check=True)
        status = subprocess.check_output(
            [
                *command,
                "--no-default-keyring",
                "--keyring",
                ring,
                "--no-auto-key-retrieve",
                "--status-fd",
                "1",
                "--verify",
                cache / "upstream" / (DIST + ".sig"),
                cache / "upstream" / DIST,
            ],
            text=True,
        )
    require(
        re.findall(r"^\[GNUPG:\] VALIDSIG (\w+) (\S+)", status, re.MULTILINE)
        == [(SIGNER, "2022-04-05")]
        and "[GNUPG:] EXPKEYSIG " in status,
        "unexpected signature or key status",
    )
    return {"fingerprint": SIGNER, "date": "2022-04-05", "status": ["VALIDSIG", "EXPKEYSIG"]}


def check(work, cache, fetch):
    _, mapping = recovered(work.resolve(strict=True))
    pins = mapping["pins"]
    files = {}

    def read(folder, url, name, digest):
        data = wave.pilot.verified(cache / folder, url, name, digest, fetch)
        files[url + "/" + name] = digest
        return data

    archive = mapping["sources"]["archive"]
    data = read("upstream", UPSTREAM, DIST, archive["sha256"])
    mirror = read("mirror", MIRROR + "/30", DIST, archive["sha256"])
    require(data == mirror, "mirror differs")
    public = GENTOO + pins["tree"]
    old = GENTOO + EARLIER + "/" + CP
    current = public + "/" + CP
    manifest_pin = "69ae7aacd561cf85a29b83bef845228f22a235283e6fc007e6acbd9022e4f432"
    manifest = read("tree", current, "Manifest", manifest_pin)
    require(manifest == read("historical", old, "Manifest", manifest_pin), "DIST rows differ")
    for name in (EBUILD, "metadata.xml"):
        read("tree", current, name, pins["source_files"][PACKAGE + name])
    read("historical", old, EBUILD, mapping["installed"]["base"]["ebuild_sha256"])
    sig = read(
        "upstream",
        UPSTREAM,
        DIST + ".sig",
        "5b838ee2b10da2e23b95a665fe4831dc54c62376362f6de2bed8004d60ae2ffb",
    )
    wave.pilot.check_manifest(manifest.decode(), "DIST", DIST, data)
    wave.pilot.check_manifest(manifest.decode(), "DIST", DIST + ".sig", sig)
    keys = read(
        "keys",
        public + "/sec-keys/openpgp-keys-netfilter",
        "Manifest",
        "f5034c2bc741771e1507e21656bdc18514ea748c2a667a6451ee5bfb6be373f8",
    )
    key = read(
        "keys",
        MIRROR + "/b0",
        KEY,
        "b42f189ae001f4bcb3fab8333bca6d1ea5b89962d179ab09276791fd8fd67485",
    )
    wave.pilot.check_manifest(keys.decode(), "DIST", KEY, key)

    # Compare the bundled headers with Linux 3.9. Only the three guard lines
    # change for netlink.h and socket.h. Do not execute the Linux build tools.
    read(
        "linux",
        LINUX,
        "COPYING",
        "af8067302947c01fd9eee72befa54c7e3ef8a48fecde7fd71277f2290b2bf0f7",
    )
    read(
        "linux",
        LINUX,
        "scripts/headers_install.pl",
        "a73846449e6a3892e67df751cde6bfa79c6991d9c5c5e43a5e5c4046312efc23",
    )
    changes = {}
    for name, digest in HEADERS.items():
        raw = read("linux", LINUX, "include/uapi/linux/" + name, digest)
        compared, count = re.subn(
            rb"^(#ifndef |#define |#endif /\* )_UAPI", rb"\1", raw, flags=re.MULTILINE
        )
        path = PF + "/include/linux/" + name
        require(sha(compared) == mapping["sources"]["members"][path], f"header mismatch: {name}")
        changes[path] = count
    return {
        "evidence_sha256": EVIDENCE,
        "public_files": files,
        "signature": signature(cache, key),
        "removed_guard_prefixes": changes,
        "review_required": True,
        "limitations": [
            "Signing certificate expired. Check identity and trust separately.",
            "Matching bytes do not identify the build tree, header import history or license scope.",
        ],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true")
    parser.add_argument("work", type=Path)
    parser.add_argument("cache", type=Path)
    args = parser.parse_args()
    try:
        print(json.dumps(check(args.work, args.cache, args.fetch), indent=2, sort_keys=True))
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
