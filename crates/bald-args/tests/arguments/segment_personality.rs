#[test]
fn lld_text_segment_options_fail_without_parsing_an_address() {
    for option in ["-Ttext-segment=0x400000", "-Ttext-segment", "-Ttext-segment=garbage"] {
        let error =
            crate::support::driver("ld.lld", [option, "0x400000", "input.o"]).err().expect("option should fail");
        assert!(error.to_string().contains("Use --image-base"), "{error:#}");
    }
}

#[test]
fn lld_other_segment_spellings_name_scripts() {
    for option in ["-Trodata-segment", "-Tldata-segment", "-Trodata-segment=0x400000", "-Tldata-segment=0x400000"] {
        let error =
            crate::support::driver("ld.lld", [option, "0x400000", "input.o"]).err().expect("option should fail");
        assert!(error.to_string().contains("cannot read linker script"), "{error:#}");
    }
}
