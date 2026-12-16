use bald_elf_types::{R_X86_64_PC32, R_X86_64_PC64, R_X86_64_PLT32, SHF_EXECINSTR};
use bald_output_apply_util::x86_branch_for_deletions;

#[test]
fn deletion_bias_distinguishes_plt_and_executable_pc32_fields() {
    for prefix in [&[0xe8][..], &[0xe9], &[0x0f, 0x80], &[0x0f, 0x8f]] {
        assert!(x86_branch_for_deletions(R_X86_64_PC32, SHF_EXECINSTR, prefix, prefix.len()));
        assert!(!x86_branch_for_deletions(R_X86_64_PC32, 0, prefix, prefix.len()));
        assert!(!x86_branch_for_deletions(R_X86_64_PC64, SHF_EXECINSTR, prefix, prefix.len()));
    }
    for (bytes, off) in [(&[][..], 0), (&[0xe8], 0), (&[0x80], 1), (&[0x0f, 0x90], 2), (&[0xe8], usize::MAX)] {
        assert!(!x86_branch_for_deletions(R_X86_64_PC32, SHF_EXECINSTR, bytes, off));
        assert!(x86_branch_for_deletions(R_X86_64_PLT32, 0, bytes, off));
    }
}
