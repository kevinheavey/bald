"""Compare the static relocation contract with Rust and exercise nine source mutations."""
import json
from pathlib import Path
import subprocess
import tempfile

from link_probe import artifacts

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SRC = ROOT / "crates/bald-elf-replace-reloc/src/lib.rs"
CRATE = "bald_elf_replace_reloc"


def compiler():
    events = subprocess.check_output(
        ["cargo", "build", "--locked", "--lib", "-p", "bald-elf-replace-reloc",
         "--message-format=json-render-diagnostics"], cwd=ROOT, text=True
    )
    outputs = [e for e in map(json.loads, events.splitlines()) if e["reason"] == "compiler-artifact"]
    names = {CRATE, "bald_arithmetic", "bald_elf_types", "bald_x86_got_relax", "rustc_hash"}
    libs, deps = artifacts(names, consumer=CRATE, events=outputs)
    flags = ["rustc", "--edition=2024", *(f"-Ldependency={d}" for d in sorted(deps))]
    lib = libs.pop(CRATE)
    for name, filename in libs.items():
        flags.extend(["--extern", f"{name}={filename}"])
    return flags, lib


MUTATIONS = [
    ("base.wrapping_add(offset) as i64", "base.wrapping_sub(offset) as i64"),
    ("s.wrapping_add(addend).wrapping_sub(place)", "s.wrapping_sub(addend).wrapping_sub(place)"),
    ("s.wrapping_add(addend).wrapping_sub(place)", "s.wrapping_add(addend).wrapping_add(place)"),
    ("let value = s.wrapping_add(addend);", "let value = s.wrapping_sub(addend);"),
    ("let value = (target.address as i64).wrapping_add", "let value = (target.address as i64).wrapping_sub"),
    ("if kind == R_X86_64_32 {", "if kind != R_X86_64_32 {"),
    ("u32::try_from(value).is_ok()", "u32::try_from(value).is_err()"),
    ("i32::try_from(value).is_ok()", "i32::try_from(value).is_err()"),
    ("value.to_le_bytes();\n    Ok(())", "value.to_be_bytes();\n    Ok(())"),
]


def native(directory, flags, lib):
    exe = directory / "probe"
    subprocess.run([*flags, "--extern", f"{CRATE}={lib}", HERE / "link_repair_probe.rs",
                    "-o", exe], cwd=ROOT, check=True)
    rows = subprocess.check_output([exe], text=True, timeout=30).splitlines()
    if len(rows) != 330:
        raise ValueError(f"Expected 330 field attempts, got {len(rows)}")
    return rows


def compare(directory, flags, lib):
    expected = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", HERE / "LinkRepairProbe.lean"], text=True
    ).splitlines()
    for i, (model, actual) in enumerate(zip(expected, native(directory, flags, lib), strict=True)):
        if model != actual:
            raise ValueError(f"Field {i} disagrees. Lean {model}, Rust {actual}")
    source = SRC.read_text()
    tmp = directory / "lib.rs"
    lib = directory / f"lib{CRATE}.rlib"
    for before, after in MUTATIONS:
        if before not in source:
            raise ValueError(f"Missing mutation site {before}")
        tmp.write_text(source.replace(before, after))
        subprocess.run([*flags, "--crate-type=rlib", "--crate-name", CRATE, "-o", lib, tmp],
                       cwd=ROOT, check=True)
        if native(directory, flags, lib) == expected:
            raise ValueError(f"Ineffective mutation {after}")
    print(f"Matched {len(expected)} static field attempts and rejected {len(MUTATIONS)} Rust mutations")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="link-repair-") as scratch:
        compare(Path(scratch), *compiler())
