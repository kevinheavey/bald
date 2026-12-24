"""Replay complete version sections and sentinel bytes against Lean."""
import subprocess

from native_mutations import HERE, ROOT, compare, compiler

CRATE = "bald-output-dyn-meta"
PACKAGE = ROOT / "crates" / CRATE
EDITS = [
    ("table, i * 2, version", "table, i, version"),
    ("Le::put_at::<u32>(record, 8, 16)", "Le::put_at::<u32>(record, 8, 12)"),
    ("record, 4, requirement.flags", "record, 4, requirement.index"),
    ("== requirements.len() { 0 } else { 16 }", "== requirements.len() { 0 } else { 0 }"),
    ("record, 2, definition.flags", "record, 2, definition.ndx"),
    ("Le::put_at::<u32>(record, 12, 20)", "Le::put_at::<u32>(record, 12, 24)"),
    ("is_empty() { 0 } else { 8 }", "is_empty() { 0 } else { 0 }"),
    ("== parents.len() { 0 } else { 8 }", "== parents.len() { 0 } else { 4 }"),
    ("table[index * 8..index * 8 + 8]", "table[index * 4..index * 4 + 8]"),
    ("vi + 1 == needs.len()", "vi + 1 != needs.len()"),
    ("vi + 1 == definitions.len()", "vi + 1 != definitions.len()"),
    ("needs.len() { 0 } else { size }", "needs.len() { 0 } else { size / 2 }"),
    ("record, 8, requirement.name.get()", "record, 8, requirement.hash"),
    ("record, 4, definition.ndx", "record, 4, definition.flags"),
    ("name.get(), next);", "0, next);"),
]


def main():
    rust = subprocess.check_output(
        ["cargo", "test", "--locked", "-p", CRATE, "--test", "version_writer", "--", "--nocapture"], cwd=ROOT)
    expected = subprocess.check_output(["lean", "-DwarningAsError=true", "--run", HERE / "DynWriterReplay.lean"])
    lines = (line.removeprefix(b"test version_writer ... ") for line in rust.splitlines())
    actual = [line for line in lines if line.startswith(b"dyn-writer ")]
    if len(actual) != 6 or actual != expected.splitlines():
        raise ValueError("Rust and Lean version buffers differ")
    flags = compiler(CRATE, {
        "bald_error", "bald_address_domains", "bald_output_section_bits", "bald_binary_read",
        "anyhow", "bald_elf_types", "bald_elf_hash", "bald_elf_abi", "bald_input_types",
        "bald_layout_merge_types", "bald_layout_types", "bald_parallel_write", "bald_test_support_output_section",
    }, ["bald-test-support-output-section"])
    probe = (PACKAGE / "tests/version_writer.rs").read_text().replace("#[test]\nfn version_writer()", "fn main()")
    probe = probe.replace("use bald_output_dyn_meta::", "use subject::")
    compare(flags, (PACKAGE / "src/lib.rs").read_text(), EDITS, expected,
            render=lambda body: probe + "\nmod subject {\n" + body + "\n}")


if __name__ == "__main__":
    main()
