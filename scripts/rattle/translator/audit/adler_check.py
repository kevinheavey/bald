"""Build strict packed Adler clients, check negative controls and isolate runtime comparisons."""
from pathlib import Path
import re
import subprocess
import tempfile

from measure import digest
from research import bazel, failures
from section_source import once
from verified import WORKSPACE, tree_hash


def rust(work, flags, name, code):
    raw = once(code, "fn main() {", """fn main() {
    assert!(is_x86_feature_detected!("avx2") && is_x86_feature_detected!("bmi1")
            && is_x86_feature_detected!("bmi2"));""")
    path = work / name
    subprocess.run([*flags, "--cap-lints=allow", "-", "-o", path], input=raw.encode(), check=True)
    return path


def verify(root, target, name, library, mutations):
    label = f"//{root.name}/{name}"
    app = WORKSPACE / "bazel-bin" / root.name / name / name
    stamp = tree_hash(root)

    def strict():
        run = bazel(label, check=False)
        if (run.returncode or tree_hash(root) != stamp or not app.with_suffix(".verdict").is_file()
                or app.with_suffix(".unproved").exists() or digest(app.with_suffix(".verdict")) != digest(app)):
            raise RuntimeError(run.stderr)
        return digest(app)

    good = strict()
    # Depending on its caller the 32-byte loop is either in the
    # optimized kernel or outlined as its own helper.
    body = "".join(subprocess.check_output(
        ["objdump", "-d", "--no-show-raw-insn", "--disassemble=adler::packed::" + fn, app], text=True)
        for fn in ("adler32_avx2_help", "helper_32_bytes"))
    for op in ("vpaddd", "vpaddsw", "vpmullw", "vpmulld", "vpsrlq", "vpsrad", "vpslld"):
        if not re.search(r"\b" + op + r"\s+[^\n]*%ymm", body):
            raise ValueError(("missing packed instruction in strict kernel", op))
    print("strict packed Adler executable and verdict", good, flush=True)

    original = target.read_text()
    for old, bad, symptom in mutations:
        try:
            target.write_text(once(original, old, bad))
            wrong = bazel(label, check=False)
        finally:
            target.write_text(original)
        errors = failures(wrong.stderr) if wrong.returncode else {}
        if (set(errors) != {f"//{root.name}/{library}:{library}"} or symptom not in wrong.stderr
                or "compiler bug:" in wrong.stderr or "nothing named" in wrong.stderr):
            raise RuntimeError(("expected a proof failure", old, wrong.stderr[:2400]))
        print("proof rejected", bad, flush=True)
    if strict() != good:
        raise ValueError("strict packed client changed after restoration")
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
