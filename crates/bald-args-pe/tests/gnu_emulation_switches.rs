#![cfg(kani)]

use bald_args_pe::EmulationOptions;

#[kani::proof]
#[kani::unwind(32)]
fn first_incompatible_gnu_pe_spelling_depends_on_the_selected_emulation() {
    let options = [
        ("--enable-auto-image-base", "--enable-auto-image-base", None),
        ("--enable-auto-image-base=", "-enable-auto-image-base=", Some(false)),
        ("--enable-auto-image-base=0x30", "--enable-auto-image-base=0x30", Some(false)),
        ("--disable-auto-image-base", "--disable-auto-image-base", None),
        ("--large-address-aware", "-large-address-aware", Some(false)),
        ("--disable-high-entropy-va", "-disable-high-entropy-va", Some(true)),
    ];
    let i386 = kani::any();
    let mut recorded = EmulationOptions::default();
    let mut first = None;
    let mut known = EmulationOptions::default();
    for _ in 0..2 {
        let index = kani::any_where(|i: &usize| *i < options.len());
        let (arg, original, invalid_on) = options[index];
        assert!(recorded.check_or_record(arg, original, None).is_ok());
        let immediate = known.check_or_record(arg, original, Some(i386));
        assert_eq!(immediate.is_err(), invalid_on == Some(i386));
        if let Err(option) = immediate {
            assert!(std::ptr::eq(option, original));
        }
        if first.is_none() && invalid_on == Some(i386) {
            first = Some(original);
        }
    }
    assert!(known.invalid_for(i386).is_none());
    assert!(known.invalid_for(!i386).is_none());
    let actual = recorded.invalid_for(i386);
    assert_eq!(actual.map(str::len), first.map(str::len));
    if let (Some(actual), Some(expected)) = (actual, first) {
        let at: usize = kani::any();
        assert_eq!(actual.as_bytes().get(at), expected.as_bytes().get(at));
    }
    kani::cover!(!i386 && first == Some("-enable-auto-image-base="));
    kani::cover!(i386 && first.is_none());
}
