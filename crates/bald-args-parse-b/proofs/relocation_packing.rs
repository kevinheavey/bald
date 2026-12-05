mod packing_proofs {
    use super::set_packing;
    use bald_args_state::ZOptions;
    use bald_args_values::handle_z_with_warning;

    // 0..=4 are format arguments, 5 enables the glibc override, 6 disables it.
    fn apply(z: &mut ZOptions, token: u8) -> bool {
        match token {
            0 => set_packing(z, "none").is_ok(),
            1 => set_packing(z, "android").is_ok(),
            2 => set_packing(z, "relr").is_ok(),
            3 => set_packing(z, "android+relr").is_ok(),
            4 => set_packing(z, "unknown").is_ok(),
            5 => handle_z_with_warning("pack-relative-relocs", z, true, |_| unreachable!()).is_ok(),
            _ => handle_z_with_warning("nopack-relative-relocs", z, true, |_| unreachable!()).is_ok(),
        }
    }

    // LLD 22.1.8 Driver.cpp: getZFlag selects the final -z switch, then
    // getPackDynRelocs validates only the last format if the switch is off.
    #[kani::proof]
    #[kani::unwind(32)]
    fn lld_relocation_packing_acceptance() {
        let first = kani::any_where(|x: &u8| *x < 7);
        let second = kani::any_where(|x: &u8| *x < 7);
        let last_format = if second < 5 { second } else if first < 5 { first } else { 0 };
        let override_on = second == 5 || (second < 5 && first == 5);
        let mut z = ZOptions::default();
        let accepted = apply(&mut z, first) && apply(&mut z, second);
        assert!(accepted == (override_on || last_format != 4));
    }
}
