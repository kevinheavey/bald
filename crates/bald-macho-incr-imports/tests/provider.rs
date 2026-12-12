#![cfg(kani)]
include!("../src/provider.rs");

#[kani::proof]
#[kani::unwind(5)]
fn provider_agrees_with_first_strong_or_first_weak() {
    let libs: [(bool, bool, bool, bool); 4] = kani::any();
    let defines = |l: &(bool, bool, bool, bool)| l.0 || l.1;
    let first = libs.iter().position(|l| defines(l));
    let strong = libs.iter().position(|l| defines(l) && !l.2);
    let public = libs.iter().position(|l| l.3);
    let defer = public.is_some_and(|p| strong.is_none_or(|s| p < s));
    let got = choose(&libs, defines, |l| l.2, |l| l.3);
    let expected = if defer { Err(()) } else { Ok((strong.or(first), strong.is_none() && first.is_some())) };
    assert_eq!(got, expected);
    kani::cover!(!defer && first == Some(0) && strong == Some(3), "late strong beats early weak");
    kani::cover!(defer && strong.is_some(), "public lookup before a strong definition");
}
