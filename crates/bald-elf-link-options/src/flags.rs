/// GNU's x86 keywords are ignored outside their emulations, after inference.
pub fn cet(mut cet: bald_args_elf::CetOptions, arch: bald_elf_types::Arch, lld: bool) -> bald_args_elf::CetOptions {
    use bald_elf_types::Arch;
    if !lld && !arch.is_x86_family() {
        cet = bald_args_elf::CetOptions {
            force_bti: cet.force_bti,
            pac_plt: cet.pac_plt,
            bti_report: cet.bti_report,
            pauth_report: cet.pauth_report,
            gcs: cet.gcs,
            gcs_report: cet.gcs_report,
            gcs_report_dynamic: cet.gcs_report_dynamic,
            ..Default::default()
        };
    } else if !lld && arch == Arch::X86 {
        cet.rewrite_endbr = false;
        cet.lam_u48 = false;
        cet.lam_u57 = false;
        cet.lam_u48_report = bald_args_elf::CetReport::None;
        cet.lam_u57_report = bald_args_elf::CetReport::None;
    }
    cet
}
