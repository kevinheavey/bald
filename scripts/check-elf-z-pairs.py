"""Check the reviewed paired -z keywords against lld/ELF/Driver.cpp at the inventory revision."""
import argparse
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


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
    print(f"{len(actual)} LLVM ELF -z pairs match")


if __name__ == "__main__":
    main()
