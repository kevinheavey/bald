"""Read the dependency evidence published by the Linux static history fixture."""

import ctypes
import functools
import os
from pathlib import Path
import re
import struct
import subprocess


class Hash128(ctypes.Structure):
    _fields_ = [("low", ctypes.c_uint64), ("high", ctypes.c_uint64)]


# Independent of the linker's Rust implementation. The fixture has only
# small inputs, below both the archive-member and parallel hash thresholds.
xxh3 = ctypes.CDLL("libxxhash.so.0").XXH3_128bits
xxh3.argtypes = [ctypes.c_char_p, ctypes.c_size_t]
xxh3.restype = Hash128
MASK = (1 << 64) - 1


def fold(data):
    h = xxh3(data, len(data))
    return h.low ^ h.high


def checksum(data):
    h = fold(data)
    return (h ^ (h >> 32)) & 0xffffffff


def fnv(data, seed=0xcbf29ce484222325):
    for byte in data:
        seed = ((seed ^ byte) * 0x100000001b3) & MASK
    return seed


def rotate(word, n):
    return ((word << n) & MASK) | (word >> (64 - n))


@functools.cache
def linker_identity(linker):
    notes = subprocess.check_output(["readelf", "-n", linker], env=dict(os.environ, LC_ALL="C"))
    build = re.search(rb"Build ID: ([0-9a-f]+)", notes)
    if build:
        key = fnv(bytes.fromhex(build[1].decode())) | 1
        return key, (key, 0, 0)
    st = linker.stat()
    key = 0xcbf29ce484222325
    for word in (st.st_size, st.st_mtime_ns, st.st_ino, st.st_dev, st.st_ctime_ns):
        key = ((key ^ word) * 0x100000001b3) & MASK
    return key | 1, (st.st_size, *divmod(st.st_mtime_ns, 10**9))


def command_keys(work, argv, exe, script):
    # For this grammar no input path is normalized. A rename proof hashes
    # one marker per direct path. Script bytes belong to *both* commands.
    aux = 0x6c642e6c6c64  # ld.lld
    if script is not None:
        aux ^= rotate(fnv(script[0].encode()), 9) ^ fold(script[1])
    mask = next(line.split()[1] for line in Path("/proc/self/status").read_text().splitlines()
                if line.startswith("Umask:"))
    cwd = os.fsencode(work) + struct.pack("<I", int(mask, 8))
    st = work.stat()
    namespace = fnv(b"bald-cache-namespace\0" + struct.pack("<QQ", st.st_dev, st.st_ino) + b"cache")

    def key(rename):
        tokens = (b"\xff" if rename and arg.endswith((".o", ".a")) else arg.encode()
                  for arg in argv if arg not in ("--no-fork", "--stats"))
        h = fnv(b"".join(token + b"\0" for token in tokens) + struct.pack("<QQQ", *exe))
        h = fnv(cwd, h ^ aux)
        # Keys of a link with the incremental layout name it (RelinkHashes::with_layout).
        if "--incremental" in argv:
            h = fnv(b"\xffincremental", h)
        return max(1, fnv(struct.pack("<Q", namespace), max(1, h)))

    return key(False), key(True)


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def decode(notes):
    count, misses, direct_count, probes = struct.unpack_from("<IIII", notes)
    require(not misses and not probes, "unexpected dependency probes")
    pos = 16
    entries = {}
    direct = []
    for i in range(count + direct_count):
        length, = struct.unpack_from("<I", notes, pos)
        start = pos + (32 if i < count else 8)
        end = start + length
        require(start < end <= len(notes), "invalid note path")
        path = notes[start:end].decode()
        if i < count:
            require(path not in entries, "duplicate dependency note")
            entries[path] = struct.unpack_from("<IQQQ", notes, pos + 4)
        else:
            direct.append(path)
        pos = (end + 7) & ~7
    require(pos == len(notes), "trailing dependency notes")
    return entries, direct


def validate(work, argv, data, script):
    require(data[:8] == b"BALDHCF\0" and struct.unpack_from("<Q", data, 24)[0] == len(data),
            "invalid dependency cache header")
    start, length = struct.unpack_from("<QQ", data, 72)
    require(start >= 248 and length >= 16 and start + length <= len(data), "bad notes region")
    notes = data[start:start + length]
    require(checksum(notes) == struct.unpack_from("<I", data, 40)[0], "damaged dependency notes")
    entries, direct = decode(notes)
    inputs = [arg for arg in argv if arg.endswith((".o", ".a"))]
    require(set(inputs) == entries.keys(), "incomplete dependency set")
    # Some publications omit the optional positional rename list, which
    # makes decode_rename fail its count test for this nonempty command.
    require(not direct or direct == inputs, "wrong direct input positions")
    for path, (stamp, size, mtime, digest) in entries.items():
        source = work / path
        stat = source.stat()
        identity = (((stat.st_ino ^ rotate(stat.st_ctime_ns, 29)) * 0x9e3779b97f4a7c15) & MASK) >> 32
        require(size == stat.st_size < 4 << 20 and mtime == stat.st_mtime_ns and stamp in (0, identity),
                f"stale input metadata for {path}")
        require(digest == max(1, fold(source.read_bytes())), f"stale input content for {path}")
    program = work / "ld.lld"
    build, exe = linker_identity(program.resolve())
    # The file identifies the build, while argv[0]'s basename selects the
    # argument grammar. Fold the invoked name into the last identity word.
    exe = (*exe[:2], fnv(os.fsencode(program.name), exe[2]))
    require(struct.unpack_from("<Q", data, 104)[0] == build, "wrong linker identity")
    strict, rename = command_keys(work, argv, exe, script)
    require(struct.unpack_from("<Q", data, 32)[0] == strict, "stale command")
    require(struct.unpack_from("<Q", data, 112)[0] == rename, "stale rename command")
    return list(entries)


def controls(work, argv, data, script):
    # Replace a required path by an unrelated one, then corrupt only
    # the content hash. Recompute the note checksum so each independent
    # mutation reaches the dependency check. Never write to the cache.
    def reject(mutant, aux, reason):
        try:
            validate(work, argv, mutant, aux)
        except ValueError as err:
            if str(err) == reason:
                return
            raise
        raise ValueError(f"accepted mutation: {reason}")

    start, length = struct.unpack_from("<QQ", data, 72)
    count, = struct.unpack_from("<I", data, start)
    pos = start + 16
    for _ in range(count):
        size, = struct.unpack_from("<I", data, pos)
        end = pos + 32 + size
        path = data[pos + 32:end].decode()
        if path == "entry.o" or path.endswith(".a"):
            for field, reason in ((32, "incomplete dependency set"), (24, f"stale input content for {path}")):
                mutant = bytearray(data)
                mutant[pos + field] ^= 1
                struct.pack_into("<I", mutant, 40, checksum(bytes(mutant[start:start + length])))
                reject(bytes(mutant), script, reason)
        pos = (end + 7) & ~7
    if script:
        name, text = script
        changed = (name, text[:-3] + bytes([text[-3] ^ 1]) + text[-2:])
        reject(data, changed, "stale command")
        reject(data, None, "stale command")


def check_dependencies(work, argv):
    data = (work / "cache").read_bytes()
    script = None
    if "-T" in argv:
        name = argv[argv.index("-T") + 1]
        script = (name, (work / name).read_bytes())
    paths = validate(work, argv, data, script)
    controls(work, argv, data, script)
    return paths
