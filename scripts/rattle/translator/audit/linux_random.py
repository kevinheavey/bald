"""Check Linux getrandom returns, caller obligations and the host libc syscall path."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from linux_fd import prove
from verified import WORKSPACE


def trace(text, rattle):
    # Raw mode records the pointer, never the bytes written by getrandom.
    # libc may use the vDSO. Other requests (such as a 32-byte refill) are
    # reported separately rather than attributed to the four 17-byte calls.
    requests, invalid, other = 0, [], []
    for row in text.splitlines():
        m = re.fullmatch(r"getrandom\(0x[0-9a-f]+, (0x[0-9a-f]+|0), (0x[0-9a-f]+|0)\)\s+= (.*)", row)
        if not m:
            raise ValueError("unexpected raw getrandom trace")
        size, flags = int(m[1], 0), int(m[2], 0)
        if (size, flags) == (17, 0) and m[3] == "0x11":
            if invalid:
                raise ValueError("successful call after the final invalid request")
            requests += 1
        elif size == 17 and flags in (0x80000000, 0x80000001) and m[3] == "-1 EINVAL (Invalid argument)":
            invalid.append(flags)
        elif size != 17 and m[3] == (hex(size) if size else "0"):
            other.append([size, flags])
        else:
            raise ValueError("unexpected getrandom size, flags or return code")
    if requests > 4 or len(invalid) > 1 or (rattle and (requests != 4 or invalid != [0x80000000])):
        raise ValueError("unexpected number or arguments of getrandom requests")
    return dict(successful_17_byte_syscalls=requests, invalid_flags=invalid, other_lengths_and_flags=other)


def exercise(binary, rattle):
    p = subprocess.run(["strace", "-qq", "-etrace=getrandom", "-eraw=getrandom", binary],
                       capture_output=True, timeout=20, check=True, env=dict(os.environ, LC_ALL="C"))
    expected = (b"" if rattle else b"empty 0\n") + b"17\n" * 4 + (b"-22\n" if rattle else b"-1 22\n")
    if p.stdout != expected:
        raise ValueError("getrandom returned a different length or error")
    return trace(p.stderr.decode(), rattle)


def compare():
    source = Path(__file__).with_suffix(".rs").read_text()
    full = "let mut bytes = [0u8; 17];"
    if source.count(full) != 1:
        raise ValueError("review the empty buffer control")
    with tempfile.TemporaryDirectory(prefix="random_calls_", dir=WORKSPACE) as d, tempfile.TemporaryDirectory() as t:
        folder, host = Path(d), Path(t) / "host"
        subprocess.run(["cc", "-std=gnu11", "-Wall", "-Wextra", "-Werror", "-O2",
                        Path(__file__).with_suffix(".c"), "-o", host], check=True)
        verdict = prove(folder, "positive", source)
        proof = sha256(verdict.read_bytes()).hexdigest()
        prove(folder, "empty", source.replace(full, "let mut bytes = [0u8; 0];"),
              ("getrandom-rc-requires-clause-buffer_1", "0 < length buffer_1.old"))
        result = dict(verdict_sha256=proof, glibc=os.confstr("CS_GNU_LIBC_VERSION"), kernel=os.uname().release,
                      host=exercise(host, False), rattle=exercise(verdict, True), empty_rejected=True)
        if sha256(verdict.read_bytes()).hexdigest() != proof:
            raise ValueError("changed getrandom verdict")
        return result


if __name__ == "__main__":
    print(json.dumps(compare(), sort_keys=True))
