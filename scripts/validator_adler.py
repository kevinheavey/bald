"""Common pinned Adler-32 fixture and checksum oracle for freestanding links."""
import hashlib
import io
import tarfile
import zlib


# Debian zlib_1.3.dfsg+really1.3.1.orig.tar.gz
ZLIB_SHA256 = "60dd315c07f616887caa029408308a018ace66e3d142726a97db164b3b8f69fb"
LENGTHS = (0, 1, 15, 16, 17, 5551, 5552, 5553, 32_768)
PAYLOAD = bytes((i ^ (i >> 7)) & 255 for i in range(max(LENGTHS)))


def prepare(source, destination):
    data = source.read_bytes()
    if hashlib.sha256(data).hexdigest() != ZLIB_SHA256:
        raise ValueError("wrong zlib source archive")
    destination.mkdir()
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        for name in ("adler32.c", "zutil.h", "zlib.h", "zconf.h"):
            (destination / name).write_bytes(archive.extractfile("zlib-1.3.1/" + name).read())
    (destination / "payload").write_bytes(PAYLOAD)


def checksums(seed):
    return [zlib.adler32(PAYLOAD[:n], seed) for n in LENGTHS]
