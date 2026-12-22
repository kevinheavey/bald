"""Replay complete version sections and sentinel bytes against Lean."""
import subprocess

from native_mutations import HERE, ROOT, compare, compiler

CRATE = "bald-output-dyn-meta"
PACKAGE = ROOT / "crates" / CRATE
EDITS = [
    ("off + i * 2, v", "off + i, v"),
    ("vn_aux: 16", "vn_aux: 12"),
    ("vna_flags: requirement.flags", "vna_flags: requirement.index"),
    ("if alast { 0 } else { 16 }", "if alast { 0 } else { 0 }"),
    ("vd_flags: ver.flags", "vd_flags: ver.ndx"),
    ("vd_aux: 20", "vd_aux: 24"),
    ("is_empty() { 8 } else", "is_empty() { 0 } else"),
    ("len() { 0 } else { 8 }", "len() { 0 } else { 4 }"),
    ("off + 28 + index", "off + 20 + index"),
    ("vn_next: if last", "vn_next: if !last"),
    ("vd_next: if last", "vd_next: if !last"),
    ("16 + vn.auxes.len() * 16", "16 + vn.auxes.len() * 8"),
    ("vna_name: requirement.name.get()", "vna_name: requirement.hash"),
    ("vd_ndx: ver.ndx", "vd_ndx: ver.flags"),
    ("vda_name: parent_name.get()", "vda_name: ver.name_off.get()"),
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
        "anyhow", "bytemuck", "bald_elf_types", "bald_elf_hash", "bald_elf_abi", "bald_input_types",
        "bald_layout_merge_types", "bald_layout_types", "bald_parallel_write", "bald_test_support_output_section",
    }, ["bald-test-support-output-section"])
    probe = (PACKAGE / "tests/version_writer.rs").read_text().replace("#[test]\nfn version_writer()", "fn main()")
    probe = probe.replace("use bald_output_dyn_meta::", "use subject::")
    compare(flags, (PACKAGE / "src/lib.rs").read_text(), EDITS, expected,
            render=lambda body: probe + "\nmod subject {\n" + body + "\n}")


if __name__ == "__main__":
    main()
