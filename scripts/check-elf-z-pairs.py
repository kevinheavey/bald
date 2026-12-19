"""Check the reviewed paired -z keywords against lld/ELF/Driver.cpp at the inventory revision."""
import argparse
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


def proof_pairs(path):
    source = (ROOT / path).read_text()
    table = re.search(r"^const PAIRS:[^=]*= \[(.*?)\];", source, re.MULTILINE | re.DOTALL)
    if not table:
        raise SystemExit(f"missing keyword-transition table in {path}")
    return [f"{a} {b}" for a, b in re.findall(r'\("([^"]+)", "([^"]+)"\)', table[1])]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=Path, help="pinned LLVM lld/ELF/Driver.cpp")
    source = parser.parse_args().driver.read_text()
    # Account for each call, including duplicate pairs that choose target-specific defaults.
    uses = re.findall(r"\bgetZFlag\s*\(", source)
    declarations = re.findall(r"\bbool\s+getZFlag\s*\(\s*opt::InputArgList\s*&", source)
    pairs = re.findall(r'\bgetZFlag\s*\(\s*args\s*,\s*"([^"]+)"\s*,\s*"([^"]+)"\s*,', source)
    if not pairs or len(declarations) != 1 or len(uses) != len(pairs) + 1:
        raise SystemExit("review nonliteral getZFlag calls")
    fixture = ROOT / "crates/bald-args/tests/data/elf-z-pairs.txt"
    expected = [line for line in fixture.read_text().splitlines() if not line.startswith("#")]
    actual = sorted({f"{positive} {negative}" for positive, negative in pairs})
    if actual != expected:
        raise SystemExit(f"getZFlag pairs differ: upstream only {sorted(set(actual) - set(expected))}, "
                         f"inventory only {sorted(set(expected) - set(actual))}; check sorting and duplicates")
    # The verifier dispatches concrete spellings. The common handler proof
    # must name only reviewed upstream pairs. The driver-pair proof was
    # deleted with the include!-based Kani proofs, so the rest are unproved.
    common = proof_pairs("crates/bald-args-values/tests/lld_z_pairs.rs")
    unsupported = "keep-data-section-prefix nokeep-data-section-prefix"
    if len(set(common)) != len(common) or not {*common, unsupported} <= set(actual):
        raise SystemExit("review keyword-transition Kani coverage against the ELF pair inventory")
    unproved = len(actual) - len(common) - 1
    print(f"{len(actual)} LLVM ELF -z pairs match, {len(common)} in the common handler proof, "
          f"{unproved} without a Kani proof, 1 unsupported")


if __name__ == "__main__":
    main()
