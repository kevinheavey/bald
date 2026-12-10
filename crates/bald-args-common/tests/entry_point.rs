#![cfg(kani)]

use bald_args_common::EntryPoint;

// Only the Script variant performs this conversion on the text handoff.
pub fn unexpected_script_bytes(_: &[u8]) -> Result<&str, std::str::Utf8Error> {
    panic!("script bytes survived the CLI override")
}

#[kani::proof]
#[kani::stub(std::str::from_utf8, unexpected_script_bytes)]
#[kani::unwind(8)]
fn final_cli_entry_replaces_every_prior_source_and_preserves_empty_option_semantics() {
    let prior = kani::any::<u8>() & 3;
    let mut entry = match prior {
        0 => EntryPoint::DriverDefault,
        1 => EntryPoint::ScriptFallback,
        2 => EntryPoint::CommandLine("old".into()),
        _ => EntryPoint::Script(vec![kani::any()]),
    };
    let lld: bool = kani::any();
    let explicit: bool = kani::any();
    let mut storage = [0; 4];
    let ch: char = kani::any();
    let name = match kani::any::<u8>() & 3 {
        0 => "",
        1 => "--entry",
        2 => "old",
        _ => ch.encode_utf8(&mut storage),
    };
    if explicit {
        entry.set_explicit(name);
    } else {
        entry.set_cli(name, lld);
    }
    let reset = !explicit && lld && name.is_empty();
    let expected: &[u8] = if reset { b"_start" } else { name.as_bytes() };
    assert_eq!(entry.explicit(), !reset);
    assert_eq!(entry.requested(), !reset);
    assert!(!entry.from_script());
    let bytes = entry.as_bytes();
    let text = entry.text().as_bytes();
    assert_eq!(bytes.len(), expected.len());
    assert_eq!(text.len(), expected.len());
    let index = usize::from(kani::any::<u8>());
    if index < expected.len() {
        assert_eq!(bytes[index], expected[index]);
        assert_eq!(text[index], expected[index]);
    }
    kani::cover!(prior == 3 && reset, "an LLVM empty option clears a native script name");
    kani::cover!(prior == 3 && !lld && name.is_empty() && !explicit, "GNU retains an explicit empty entry");
    kani::cover!(lld && explicit && name.is_empty(), "a frontend may request an explicit empty entry");
    kani::cover!(name.len() == 4, "a four-byte UTF-8 name reaches the handoff");
}
