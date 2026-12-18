"""Compare the compiled version routines with Lean, then change one Rust operation at a time."""
import json
from pathlib import Path
import subprocess
import tempfile

from link_probe import artifacts

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SOURCE = ROOT / "crates/bald-elf-replace-dynsym/src/imports.rs"

EDITS = [
    ("versions.len() as u16", "versions.len() as u32"),
    ("self.libraries.len() as u32", "self.libraries.len() as u16 as u32"),
    ("[*name, 16, next]", "[next, 16, *name]"),
    ("&version.flags.to_le_bytes()", "&version.index.to_le_bytes()"),
    ("&version.name.to_le_bytes()", "&version.hash.to_le_bytes()"),
    ("16 + 16 * versions.len()", "16 + 8 * versions.len()"),
    ("n + 1 == self.libraries.len()", "n + 1 != self.libraries.len()"),
    ("k + 1 == versions.len()", "k + 1 != versions.len()"),
    ("Self { next: 2,", "Self { next: 1,"),
    ("(index & 0x7fff).checked_add", "(index & 0xffff).checked_add"),
    ("found.index & 0x7fff", "found.index & 0xffff"),
    ("index.checked_add(1)", "index.checked_add(0)"),
    ("next < 0x8000", "next <= 0x8000"),
    ("version.flags | 2", "version.flags | 0"),
    ("version.flags & !2", "version.flags & !1"),
    ("!had.contains(index)", "had.contains(index)"),
    ("used.contains(&index) || bare.contains(&index)", "used.contains(&index)"),
    ("!bare.contains(&(version.index", "bare.contains(&(version.index"),
    ("flags: 0, index, name", "flags: 1, index, name"),
]


def compiler():
    crate = "bald-elf-replace-dynsym"
    events = subprocess.check_output(
        ["cargo", "build", "--locked", "--lib", "-p", crate, "--message-format=json-render-diagnostics"],
        cwd=ROOT, text=True,
    )
    names = {"bald_elf_replace_elf", "bald_elf_replace_image", "bald_elf_types", "rustc_hash"}
    outputs = [e for e in map(json.loads, events.splitlines()) if e["reason"] == "compiler-artifact"]
    libs, deps = artifacts(names, consumer=crate.replace("-", "_"), events=outputs)
    flags = ["rustc", "--edition=2024", "-Aunused", *(f"-Ldependency={p}" for p in sorted(deps))]
    for name, path in libs.items():
        flags.extend(["--extern", f"{name}={path}"])
    return flags


def main():
    flags = compiler()
    expected = subprocess.check_output(["lean", "-DwarningAsError=true", "--run", HERE / "DynRequirementsReplay.lean"])
    source = SOURCE.read_text()
    probe = (HERE / "dyn_requirements_probe.rs").read_text()
    with tempfile.TemporaryDirectory() as scratch:
        src, exe = Path(scratch) / "probe.rs", Path(scratch) / "probe"

        def run(body):
            src.write_text(body + "\n" + probe)
            subprocess.run([*flags, src, "-o", exe], check=True)
            return subprocess.check_output([exe], timeout=30)

        actual = run(source)
        if actual != expected:
            raise ValueError(f"version record mismatch {expected!r} != {actual!r}")
        for before, after in EDITS:
            if source.count(before) != 1:
                raise ValueError(f"review version mutation site {before}")
            if run(source.replace(before, after)) == expected:
                raise ValueError(f"undetected version mutation {before}")
    print(f"Checked the version record and rejected {len(EDITS)} compiled mutations")


if __name__ == "__main__":
    main()
