use bald_wasm_output_kind::{Flag, Requests, link::LinkOptions, table};
use std::borrow::Cow;

#[test]
fn entries_are_static_or_owned_after_changing_output_mode() {
    let mut output = Requests::default();
    let table = table::Configured::Ready(table::Policy::default());
    let explicit = String::from("入口,🙂\0go");
    let link = |q: Requests, entry: Option<&str>| {
        LinkOptions { entry, ..Default::default() }.validate(q, table).unwrap().entry
    };
    assert!(matches!(link(output, None), Some(Cow::Borrowed("_start"))));
    output.apply(Flag::Pie);
    output.apply(Flag::Shared);
    assert!(LinkOptions::default().validate(output, table).is_err());
    output.apply(Flag::NoPie);
    assert!(matches!(link(output, None), Some(Cow::Borrowed("__wasm_call_ctors"))));
    assert_eq!(link(output, Some("")), None);
    let copy = link(output, Some(&explicit));
    assert!(matches!(&copy, Some(Cow::Owned(s)) if s == &explicit && s.as_ptr() != explicit.as_ptr()));
    output.apply(Flag::Relocatable);
    assert!(LinkOptions { entry: Some(&explicit), ..Default::default() }.validate(output, table).is_err());
    assert_eq!(link(output, Some("")), None);
    assert_eq!(link(output, None), None);
    drop(explicit);
    assert_eq!(copy.as_deref(), Some("入口,🙂\0go"));
}
