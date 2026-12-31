"""Check both halves of ADR, GOT and TLS pairs on the application libraries."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import application
from native_release import compiler
from projection import run
from verified import ROOT, WORKSPACE

REQUEST = "bald-aarch64-got-relax"
GRAPH = {
    REQUEST: ["bald-elf-abi", "bald-elf-types", "bald-reloc-records"],
    "bald-elf-abi": ["bytemuck"],
    "bald-elf-types": ["bald-elf-property-read"],
    "bald-elf-property-read": [],
    "bald-reloc-records": ["bald-elf-abi", "bytemuck"],
    "bytemuck": [],
}
SUITES = {
    "adr_pairs": ["adr_rewrite_requires_matching_relocations_and_registers",
                  "absolute_got_targets_relax_only_in_position_dependent_outputs"],
    "tls_groups": ["pairs_require_their_own_relocations_registers_and_complete_bytes"],
}
TEMPLATE = Path(__file__).with_suffix(".rs.in")
TESTS = ROOT.parents[2] / "crates" / REQUEST / "tests"


def client(tests=TESTS):
    """Only change the test harness. Call each original body in its own module."""
    calls = []
    modules = []
    for suite, names in SUITES.items():
        src = (tests / (suite + ".rs")).read_text()
        found = re.findall(r"^#\[test\]\nfn (\w+)\(\) \{", src, re.M)
        if found != names or src.count("#[") != len(names):
            raise ValueError(f"review integration test coverage for {suite}")
        calls.extend(f"{suite}::{name}();" for name in names)
        body = src.replace("#[test]\nfn ", "pub(super) fn ")
        modules.append("mod " + suite + " {\n" + body + "\n}\n")
    marker = "// Run the upstream tests here."
    base = TEMPLATE.read_text()
    if base.count(marker) != 1:
        raise ValueError("missing integration test insertion point")
    return ("".join(modules) + base.replace(marker, "\n    ".join(calls))).encode()


def expected():
    # Three five-bit register fields. Two record formats, two relocations.
    cases = 32 ** 3 * 4
    # SP/XZR is excluded as the ADRP result. A TLS load can have any destination.
    return f"pairs {cases} matches {31 * 4} loads {31 * 32 * 4}\n".encode()


def reference(src, units):
    args = compiler([REQUEST, "bald-elf-abi"], sorted(units), expected=units,
                    features=["bytemuck/avx512_simd", "bytemuck/extern_crate_alloc"])
    image = src.parent / "rust"
    subprocess.run([*args, src, "-o", image], check=True)
    return image


def check(image):
    for _ in range(2):
        completed = subprocess.run([image], capture_output=True, check=True, timeout=60)
        if completed.stdout != expected() or completed.stderr:
            raise ValueError((image, completed.stdout, completed.stderr))


def main(reach):
    capture = application.capture(reach, GRAPH)
    if capture["libraries"]["bytemuck"]["decision"] != "application subset":
        raise ValueError("missing application projection")
    units = {key.replace("-", "_"): capture["expected_units"][key.replace("-", "_")] for key in GRAPH}
    if Path(units["bald_aarch64_got_relax"]["source"]) != TESTS.parent / "src/lib.rs":
        raise ValueError("test source does not belong to the captured library")
    with (tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="relax_") as scratch,
          tempfile.TemporaryDirectory() as tmp):
        driver = Path(tmp) / "relax.rs"
        data = client()
        driver.write_bytes(data)
        check(reference(driver, units))
        _, _, image, proved = run(Path(scratch), "aarch64_relax", reach, GRAPH, source=driver)
        check(image)
        if driver.read_bytes() != data or client() != data or application.capture(reach, GRAPH) != capture:
            raise ValueError("changed test or application inputs")
    print(json.dumps(dict(application=reach.name, linker=capture["survey_status"], tests=SUITES,
                          driver=sha256(data).hexdigest(), labels=capture["labels"],
                          result=expected().decode().strip(), repetitions=2, verdict=proved)))


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(strict=True))
