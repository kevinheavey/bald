"""Regression for a byte-order mutation of the special PLT store."""

from pathlib import Path
import subprocess
import tempfile


def main():
    src = Path(__file__).with_name("DynSpecial.lean").read_text()
    prefix, marker, _ = src.partition("private theorem fetch_above")
    if not marker or prefix.count("order true (octets w") != 1:
        raise ValueError("missing special PLT store")
    test = """
def sample := fetch (queue (fun _ => 0) (writes 0 4 [0x01020304])) 0 4 1
example : sample = [EXPECTED] := by decide
end Relr.Dynamic.Special
"""
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / "Probe.lean"
        for code, expected in [(prefix, "0x01020304"),
                               (prefix.replace("order true (octets w", "order false (octets w"),
                                "0x04030201")]:
            src.write_text(code + test.replace("EXPECTED", expected))
            subprocess.run(["lean", "-DwarningAsError=true", src], check=True)
    print("Special PLT byte-order counterexample confirmed, 0x01020304 becomes 0x04030201")


if __name__ == "__main__":
    main()
