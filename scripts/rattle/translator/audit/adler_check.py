"""Build strict packed Adler clients, check negative controls and isolate runtime comparisons."""
from pathlib import Path
import re
import subprocess
import tempfile

import codec_check
from section_source import once


def rust(work, flags, name, code):
    raw = once(code, "fn main() {", """fn main() {
    assert!(is_x86_feature_detected!("avx2") && is_x86_feature_detected!("bmi1")
            && is_x86_feature_detected!("bmi2"));""")
    path = work / name
    subprocess.run([*flags, "--cap-lints=allow", "-", "-o", path], input=raw.encode(), check=True)
    return path


def verify(root, target, name, library, mutations):
    app = codec_check.verify(root, target, name, library, mutations)
    # Depending on its caller the 32-byte loop is either in the
    # optimized kernel or outlined as its own helper.
    body = "".join(subprocess.check_output(
        ["objdump", "-d", "--no-show-raw-insn", "--disassemble=adler::packed::" + fn, app], text=True)
        for fn in ("adler32_avx2_help", "helper_32_bytes"))
    for op in ("vpaddd", "vpaddsw", "vpmullw", "vpmulld", "vpsrlq", "vpsrad", "vpslld"):
        if not re.search(r"\b" + op + r"\s+[^\n]*%ymm", body):
            raise ValueError(("missing packed instruction in strict kernel", op))
    return app


def execute(work, programs, requests, expected, validate):
    for name, program in programs.items():
        for _ in range(2):
            with tempfile.TemporaryDirectory(dir=work) as d:
                path = Path(d)
                (path / "requests.bin").write_bytes(requests)
                result = subprocess.run([program], cwd=path, capture_output=True, timeout=90)
                if (result.returncode or result.stdout or result.stderr or (path / "requests.bin").read_bytes() != requests
                        or {p.name for p in path.iterdir()} != {"requests.bin", "answers.bin"}):
                    raise ValueError(("unexpected Adler process", name, result.returncode, result.stderr[:200]))
                validate((path / "answers.bin").read_bytes(), expected)
        print(name, "matched twice", flush=True)
