#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["zstandard"]
# ///
"""Find build-host details in the object store before publication.

Builds ran in containers on the build host's kernel, so a package that
records `uname -r` or `uname -v` (configure banners, Perl-style config
modules, Gentoo's linux-info eclass in a binpkg's saved environment) carries
the host's kernel release into its objects. This scans every stored object
for the host's kernel release and version, hostname, addresses and corpus
directory (STORE's parent): through zstd/xz/bzip2/gzip layers, tar and ar members, and
compressed ELF sections.

    scan-host-details.py STORE OUT

OUT/scanned.txt lists every object checked; OUT/hits.tsv has one line per
object, needle and location (`<sha>!member!member`). Reruns check only new
objects; a changed needle set starts over. build-dataset.py reads OUT and
refuses to publish an object that was not scanned or has a hit.
"""
from __future__ import annotations

import bz2
import gzip
import hashlib
import io
import lzma
import os
import re
import socket
import struct
import subprocess
import sys
import tarfile
import zlib
from multiprocessing import Pool
from pathlib import Path

import zstandard

CHUNK = 1 << 22


def set_needles(corpus: Path) -> dict[str, bytes]:
    """Name → bytes of every build-host detail that must not be published:
    kernel release and version, hostname, addresses, the corpus directory."""
    u = os.uname()
    found = {"kernel-release": u.release, "kernel-version": u.version.split()[0],
             "hostname": u.nodename, "hostname-short": u.nodename.split(".")[0],
             "corpus": str(corpus.resolve())}
    out = subprocess.run(["ip", "-o", "addr"], capture_output=True, text=True).stdout
    for n, ip in enumerate(re.findall(r"inet6? ([0-9a-f.:]+)/", out)):
        if ip not in ("127.0.0.1", "::1") and not ip.startswith("fe80"):
            found[f"address-{n}"] = ip
    NEEDLES.clear()
    NEEDLES.update({k: v.encode() for k, v in found.items() if len(v) >= 5})
    return NEEDLES


NEEDLES: dict[str, bytes] = {}


class Prefixed(io.RawIOBase):
    """HEAD followed by the rest of F, so a peeked header can be re-read."""

    def __init__(self, head: bytes, f):
        self.head, self.f = head, f

    def readable(self) -> bool:
        return True

    def readinto(self, b) -> int:
        if self.head:
            n = min(len(b), len(self.head))
            b[:n], self.head = self.head[:n], self.head[n:]
            return n
        data = self.f.read(len(b))
        b[:len(data)] = data
        return len(data)


def read_exact(f, n: int) -> bytes:
    out = b""
    while len(out) < n:
        c = f.read(n - len(out))
        if not c:
            break
        out += c
    return out


def search(data: bytes, name: str, hits: set) -> None:
    for k, v in NEEDLES.items():
        if v in data:
            hits.add((k, name))


def elf_sections(data: bytes, name: str, hits: set) -> None:
    """Search compressed ELF sections (SHF_COMPRESSED) after inflating them."""
    if len(data) < 52 or data[:4] != b"\x7fELF" or data[4] not in (1, 2) or data[5] not in (1, 2):
        return
    e = "<" if data[5] == 1 else ">"
    wide = data[4] == 2
    shoff, = struct.unpack_from(e + ("Q" if wide else "I"), data, 0x28 if wide else 0x20)
    shentsize, shnum = struct.unpack_from(e + "HH", data, 0x3A if wide else 0x2E)
    for i in range(shnum):
        o = shoff + i * shentsize
        if o + shentsize > len(data) or shentsize < (64 if wide else 40):
            return
        if wide:
            flags, = struct.unpack_from(e + "Q", data, o + 8)
            off, size = struct.unpack_from(e + "QQ", data, o + 24)
        else:
            flags, = struct.unpack_from(e + "I", data, o + 8)
            off, size = struct.unpack_from(e + "II", data, o + 16)
        hdr = 24 if wide else 12
        if not flags & 0x800 or off + size > len(data) or size < hdr:
            continue
        ch_type, = struct.unpack_from(e + "I", data, off)
        body = data[off + hdr:off + size]
        try:
            raw = zlib.decompress(body) if ch_type == 1 else \
                zstandard.ZstdDecompressor().decompressobj().decompress(body) if ch_type == 2 else b""
        except Exception:
            hits.add(("unreadable-compressed-section", name))
            continue
        search(raw, f"{name}!section{i}", hits)


def ar_members(data: bytes, name: str, hits: set, depth: int) -> None:
    pos = 8
    while pos + 60 <= len(data):
        hdr = data[pos:pos + 60]
        try:
            size = int(hdr[48:58].split()[0])
        except (ValueError, IndexError):
            return
        member = data[pos + 60:pos + 60 + size]
        walk(io.BytesIO(member), f"{name}!{hdr[:16].decode(errors='replace').strip()}", hits, depth + 1)
        pos += 60 + size + (size & 1)


def walk(f, name: str, hits: set, depth: int = 0) -> None:
    head = read_exact(f, 512)
    g = io.BufferedReader(Prefixed(head, f), CHUNK)
    if depth < 8:
        if head[:4] == b"\x28\xb5\x2f\xfd":
            return walk(zstandard.ZstdDecompressor().stream_reader(g), name, hits, depth + 1)
        if head[:6] == b"\xfd7zXZ\x00":
            return walk(lzma.LZMAFile(g), name, hits, depth + 1)
        if head[:3] == b"BZh":
            return walk(bz2.BZ2File(g), name, hits, depth + 1)
        if head[:2] == b"\x1f\x8b":
            return walk(gzip.GzipFile(fileobj=g), name, hits, depth + 1)
        if head[257:262] == b"ustar":
            with tarfile.open(fileobj=g, mode="r|") as t:
                for m in t:
                    if m.isfile():
                        walk(t.extractfile(m), f"{name}!{m.name}", hits, depth + 1)
            return
    if head[:8] == b"!<arch>\n" or head[:4] == b"\x7fELF":
        # Whole file: ar members and ELF section headers need random access.
        data = g.read()
        search(data, name, hits)
        if head[:8] == b"!<arch>\n":
            ar_members(data, name, hits, depth)
        else:
            elf_sections(data, name, hits)
        return
    tail = b""
    while True:
        c = g.read(CHUNK)
        if not c:
            break
        search(tail + c, name, hits)
        tail = c[-256:]


def scan_file(path: Path, label: str) -> set:
    hits: set = set()
    with open(path, "rb") as f:
        walk(zstandard.ZstdDecompressor().stream_reader(f), label, hits)
    return hits


def scan_bytes(data: bytes, label: str) -> set:
    hits: set = set()
    walk(io.BytesIO(data), label, hits)
    return hits


def scan_one(path: str):
    digest = Path(path).name[:-4]
    try:
        return digest, scan_file(Path(path), digest[:12])
    except Exception as e:  # unreadable objects are reported, never assumed clean
        return digest, {("error", f"{digest[:12]}: {type(e).__name__}: {str(e)[:80]}")}


def load(out: Path, corpus: Path) -> tuple[set[str], dict[str, set]]:
    """Scanned digests and digest → {(needle, location)} from a scan directory."""
    set_needles(corpus)
    stamp = out / "needles.sha256"
    if not stamp.exists() or stamp.read_text().strip() != needle_stamp():
        raise SystemExit(f"{out}: host-detail scan missing or made with other needles; rerun scan-host-details.py")
    scanned = set((out / "scanned.txt").read_text().split())
    hits: dict[str, set] = {}
    for line in (out / "hits.tsv").read_text().splitlines():
        d, k, loc = line.split("\t", 2)
        hits.setdefault(d, set()).add((k, loc))
    return scanned, hits


def needle_stamp() -> str:
    return hashlib.sha256(b"\0".join(sorted(NEEDLES.values()))).hexdigest()


def main() -> int:
    store, out = Path(sys.argv[1]), Path(sys.argv[2])
    set_needles(store.parent)
    out.mkdir(parents=True, exist_ok=True)
    stamp = out / "needles.sha256"
    if not stamp.exists() or stamp.read_text().strip() != needle_stamp():
        for f in ("scanned.txt", "hits.tsv"):
            (out / f).unlink(missing_ok=True)
        stamp.write_text(needle_stamp() + "\n")
    done = set((out / "scanned.txt").read_text().split()) if (out / "scanned.txt").exists() else set()
    todo = [str(p) for p in store.glob("*/*.zst") if p.name[:-4] not in done]
    print(f"{len(todo)} objects to scan ({len(done)} done)", flush=True)
    with open(out / "scanned.txt", "a") as sf, open(out / "hits.tsv", "a") as hf, \
            Pool(int(os.environ.get("JOBS", "32")), set_needles, (store.parent,)) as pool:
        for n, (digest, hits) in enumerate(pool.imap_unordered(scan_one, todo, chunksize=16), 1):
            for k, loc in sorted(hits):
                hf.write(f"{digest}\t{k}\t{loc}\n")
            hf.flush()
            sf.write(digest + "\n")
            if n % 50000 == 0:
                print(f"{n}/{len(todo)}", flush=True)
    print("done", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
