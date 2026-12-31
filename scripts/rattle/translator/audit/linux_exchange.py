"""Prove caller obligations on Linux path exchange and run that exact verdict."""
from hashlib import sha256
import json
from pathlib import Path
import tempfile

from linux_fd import prove
from publication import exercise
from verified import WORKSPACE


def check(source):
    with tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="linux_exchange_") as tmp:
        root = Path(tmp)
        verdict = prove(root, "exchange", source)
        digest = sha256(verdict.read_bytes()).hexdigest()
        for name, before, after, which, ordinal in [
                ("missing", r'b"new\0"', 'b"new"', 2, 0),
                ("embedded", r'b"out\0"', r'b"o\0t\0"', 4, 1)]:
            start = source.index("renameat2(")
            call = source[start:source.index(");", start)]
            if call.count(before) != 1:
                raise ValueError(f"review {name} path control")
            changed = source.replace(call, call.replace(before, after), 1)
            goal = f"renameat2-swap-requires-clause-string_{which}"
            witness = f"string_{which} = {{ now = (&main-string-{ordinal}).now;"
            prove(root, name, changed, (goal, witness))
        cases = exercise(verdict, direct=True)
        if sha256(verdict.read_bytes()).hexdigest() != digest:
            raise ValueError("changed exchange verdict")
        return dict(verdict_sha256=digest, cases=cases, rejected=["missing terminator", "interior NUL"])


if __name__ == "__main__":
    print(json.dumps(check(Path(__file__).with_suffix(".rs").read_text()), sort_keys=True))

