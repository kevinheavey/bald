use bald_args_pe::PeArgs;

/// lld-link (`parsePDBAltPath`) matches `%_PDB%`/`%_EXT%` case-insensitively.
#[test]
fn a34_lldlinkopts_09_pdbaltpath_variables_are_case_insensitive() {
    let pe = PeArgs {
        lld_link: true,
        pdb: Some("x.pdb".into()),
        pdb_alt_path: Some("%_pdb%%_Ext%%other%".into()),
        ..PeArgs::default()
    };
    let mut warnings = Vec::new();
    bald_pe_option_warnings::collect(&[], &pe, false, &mut warnings);
    assert_eq!(
        warnings.iter().map(ToString::to_string).collect::<Vec<_>>(),
        ["only %_PDB% and %_EXT% supported in /pdbaltpath:, keeping %other% as literal"],
        "only the unknown variable is diagnosed"
    );
}

#[test]
fn aligncomm_names_no_object_defines_are_reported_in_order() {
    use bald_test_support_pe::coff_object::{TEXT, coff_object, section, sym};
    let first = coff_object(
        &[section(".text", &[0xc3], TEXT, &[])],
        &[sym("undefined", 0, 0, 2), sym("defined", 0, 1, 2), sym("undefined", 0, 0, 2)],
        0x8664,
    );
    let second = coff_object(&[], &[sym("common", 8, 0, 2), sym("defined", 0, 0, 2)], 0x8664);
    let objects = [&first, &second].map(|bytes| bald_coff::CoffObject::parse("x.obj", bytes).unwrap());
    let directives = ["zzz", "undefined", "defined", "common", "absent", "zzz"];
    let pe = PeArgs {
        lld_link: true,
        directives: directives.iter().map(|name| format!("/aligncomm:{name},4")).collect(),
        ..PeArgs::default()
    };
    let mut warnings = Vec::new();
    bald_pe_option_warnings::collect(&objects, &pe, false, &mut warnings);
    assert_eq!(
        warnings.iter().map(ToString::to_string).collect::<Vec<_>>(),
        ["absent", "undefined", "zzz"].map(|name| format!("/aligncomm symbol {name} not found"))
    );
}
