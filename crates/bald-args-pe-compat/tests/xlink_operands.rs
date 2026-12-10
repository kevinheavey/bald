#![cfg(kani)]

use bald_args_pe::PeArgs;
use std::mem::ManuallyDrop;

pub fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
    panic!("unexpected formatting during Xlink translation")
}

fn check(spelling: &'static str, separate: &str, expected: &str, takes_next: bool) {
    let mut pe = ManuallyDrop::new(PeArgs::default());
    pe.gnu_pe_option = Some("--Xlink".into());
    let mut taken = 0usize;
    let result = ManuallyDrop::new(bald_args_pe_compat::mingw_option(
        spelling,
        true,
        || {
            taken += 1;
            Some(separate)
        },
        &mut pe,
    ));
    let Ok(Some(translated)) = &*result else { panic!("Xlink with an operand must translate") };
    assert_eq!(taken, usize::from(takes_next));
    assert_eq!(translated.len(), 1);
    let at: usize = kani::any();
    assert_eq!(translated[0].len(), expected.len());
    assert_eq!(translated[0].as_bytes().get(at), expected.as_bytes().get(at));
}

#[kani::proof]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::unwind(12)]
fn mingw_xlink_forwards_the_selected_operand_verbatim() {
    let suffix: u8 = kani::any();
    kani::assume(suffix.is_ascii() && suffix != 0);
    let prefix = if kani::any() { b'-' } else { b'/' };
    let word = [prefix, b'?', suffix];
    let value = std::str::from_utf8(&word).unwrap();
    check("--Xlink", value, value, true);
    check("-Xlink", value, value, true);
    kani::cover!(prefix == b'-' && suffix == b'=');
}

#[kani::proof]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::unwind(12)]
fn mingw_joined_xlink_leaves_the_following_word_unclaimed() {
    let next = if kani::any() { "next.o" } else { "-x" };
    check("--Xlink=-?X", next, "-?X", false);
    check("-Xlink=/Y", next, "/Y", false);
}
