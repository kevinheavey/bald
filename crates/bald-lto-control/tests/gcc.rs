#[test]
fn gcc_receives_only_forwardable_controls_in_lld_order() {
    use bald_lto_control::{Control, ControlKind, gcc_options, lld_controls};
    let options = [
        "O2",
        "mcpu=core2",
        "bald-lld-emit-asm",
        "bald-save-temps=opt",
        "bald-unknown",
        "bald-unified-lto=invalid",
        "bald-lld-used-section=.text.hot",
        "bald-lld-emit-asm",
    ]
    .map(String::from);
    assert_eq!(
        gcc_options(lld_controls(&options)),
        ["bald-lld-emit-asm", "bald-lld-used-section=.text.hot", "bald-lld-emit-asm",]
    );
    assert_eq!(Control::without(&options, &[ControlKind::SaveTemps]).len(), options.len() - 1);
}
