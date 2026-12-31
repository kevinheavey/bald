"""Independent syscall and object identity checks for the shared Linux rename helper."""
from dataclasses import dataclass, replace
import errno
import os
from pathlib import Path
import subprocess
import tempfile

INVALID = "invalid file name contained an unexpected NUL byte"


@dataclass(frozen=True)
class Case:
    source: bytes = b"src"
    dest: bytes = b"out"
    shape: str = "borrowed"
    error: int = 0
    kind: str = "regular"


def padded(path, length):
    # Grow just the spelling. All the intermediate names still fit NAME_MAX.
    if (length - len(path)) % 2:
        path = b".//" + path
    return b"./" * ((length - len(path)) // 2) + path


def cases():
    for shape in ("borrowed", "owned", "mixed", "os", "text", "buffers", "nested", "strings", "owned_os"):
        yield Case(shape=shape)
        yield Case(shape=shape, kind="injected", error=errno.EIO)
    for length in (255, 256, 383, 384, 385, 4094, 4095, 4096, 4097):
        code = errno.ENAMETOOLONG if length >= 4096 else 0
        yield Case(padded(b"src", length), error=code)
        yield Case(dest=padded(b"out", length), error=code)
        yield Case(padded(b"src", length), padded(b"out", length), "owned", code)
    yield Case(b"\xff", b"\xfe", "os")
    yield Case(b"\xff", b"\xfe", "owned_os")
    yield Case(b"new\nname", b"out", "text")
    yield Case(b"m" * 255, b"n" * 255)
    yield Case(b"m" * 256, error=errno.ENAMETOOLONG, kind="absent")
    yield Case(b"z", error=errno.ENOENT, kind="absent")
    yield Case(b"", error=errno.ENOENT, kind="absent")
    yield Case(dest=b"", error=errno.ENOENT, kind="empty")
    yield Case(b"", padded(b"out", 4096), error=errno.ENOENT, kind="absent")
    yield Case(padded(b"src", 4096), b"", error=errno.ENAMETOOLONG, kind="empty")
    yield Case(b"src\x00x", error=errno.EINVAL)
    yield Case(dest=b"out\x00", error=errno.EINVAL)
    yield Case(b"src\x00", padded(b"out", 4096), "mixed", errno.EINVAL)
    yield Case(padded(b"src", 4096), b"out\x00", "os", errno.EINVAL)
    yield Case(kind="directory", error=errno.EISDIR)
    for kind in ("peer", "linked", "new", "symlink"):
        yield Case(kind=kind)


def snapshot(root):
    result = {}
    for path in root.iterdir():
        st = path.lstat()
        value = os.readlink(path) if path.is_symlink() else None if path.is_dir() else path.read_bytes()
        result[path.name] = (st.st_dev, st.st_ino, st.st_mode, value)
    return result


def prepare(d, case):
    (d / "left").write_bytes(case.source)
    (d / "right").write_bytes(case.dest)
    a, b = (Path(os.fsdecode(raw.split(b"\0")[0])).name for raw in (case.source, case.dest))
    if case.kind != "absent":
        (d / a).write_bytes(b"new")
    if case.kind == "directory":
        (d / b).mkdir()
    elif case.kind == "symlink":
        (d / "untouched").write_bytes(b"other")
        (d / b).symlink_to("untouched")
    elif case.kind == "peer":
        (d / b).hardlink_to(d / a)
    elif case.kind not in ("empty", "new"):
        (d / b).write_bytes(b"old")
    if case.kind == "linked":
        (d / "hardlink").hardlink_to(d / b)
    expected = snapshot(d)
    if not case.error and case.kind != "peer":
        expected[b] = expected.pop(a)
    return expected


def trace(case, rattle):
    if b"\0" in case.source + case.dest or (rattle and max(len(case.source), len(case.dest)) >= 4096):
        return ""

    def quoted(path):
        # strace caps each decoded pathname at PATH_MAX - 1 even with -s8192.
        return '"' + "".join(f"\\x{b:02x}" for b in path[:4095]) + ('"...' if len(path) >= 4096 else '"')

    result = "0"
    if case.error:
        result = f"-1 {errno.errorcode[case.error]} ({os.strerror(case.error)})"
    if case.kind == "injected":
        result += " (INJECTED)"
    return f"rename({quoted(case.source)}, {quoted(case.dest)}) = {result}"


def exercise(binary, rattle, *, package=False):
    count = skipped = 0
    # The Bald wrapper takes two &Path values. Replay each distinct file
    # scenario once there, regardless of the generic argument types above.
    selected = dict.fromkeys(replace(c, shape="package") for c in cases()) if package else cases()
    for case in selected:
        with tempfile.TemporaryDirectory() as name:
            root = Path(name)
            expected = prepare(root, case)
            args = ["strace", "-qq", "-s8192", "-xx", "-etrace=rename,renameat,renameat2",
                    "-einject=renameat2:error=ENOSYS"]
            if case.kind == "injected":
                args += ["-einject=rename:error=EIO:when=1"]
            p = subprocess.run([*args, binary, case.shape], cwd=root, capture_output=True,
                               env=dict(os.environ, LC_ALL="C"), timeout=20, check=True)
            response = "ok" if not case.error else INVALID if case.error == errno.EINVAL else f"error {case.error}"
            calls = " ".join(p.stderr.decode().split())
            if calls != trace(case, rattle) or p.stdout != (response + "\n").encode() or snapshot(root) != expected:
                raise ValueError(f"rename mismatch {case.shape} {case.kind} {len(case.source)}/{len(case.dest)} "
                                 f"{case.error} {p.stdout[:90]!r} {calls[:90]} {calls[-90:]}")
            count += 1
            skipped += trace(case, rattle) != trace(case, not rattle)
    return dict(cases=count, distinct_overlong_traces=skipped)
