"""Compare the compiled version routines with Lean, then change one Rust operation at a time."""
import subprocess

from native_mutations import HERE, ROOT, compare, compiler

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


def main():
    flags = compiler("bald-elf-replace-dynsym", {
        "bald_elf_replace_elf", "bald_elf_replace_image", "bald_elf_types", "rustc_hash",
    })
    expected = subprocess.check_output(["lean", "-DwarningAsError=true", "--run", HERE / "DynRequirementsReplay.lean"])
    probe = (HERE / "dyn_requirements_probe.rs").read_text()
    compare(flags, SOURCE.read_text(), EDITS, expected, render=lambda body: body + "\n" + probe)


if __name__ == "__main__":
    main()
