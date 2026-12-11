use bald_args_macho::MachoArgs;

mod renames {
    include!("../src/renames.rs");
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(31)]
fn rename_bytes_match_the_ld64_punctuation_set() {
    let byte: u8 = kani::any();
    let forbidden = b"!\x22#%&'()*+,-/:;<=>?@[\x5c]^`{|}~";
    assert_eq!(renames::forbidden(byte), forbidden.contains(&byte));
}

#[test]
fn invalid_renames_follow_section_then_segment_and_destination_then_source_order() {
    for mask in 0..64 {
        check_diagnostic_order(std::array::from_fn(|i| mask & (1 << i) != 0));
    }
}

fn check_diagnostic_order(invalid: [bool; 6]) {
    let names = ["!0", "!1", "!2", "!3", "!4", "!5"];
    let name = |i: usize| if invalid[i] { names[i] } else { ".$_" };
    let mut args = MachoArgs::default();
    args.section_renames.push([name(0).into(), name(1).into(), name(2).into(), name(3).into()]);
    args.segment_renames.push((name(4).into(), name(5).into()));
    let mut actual = renames::invalid_names(&args);
    for i in [2, 3, 0, 1, 5, 4] {
        if invalid[i] {
            assert_eq!(actual.next(), Some(names[i]));
        }
    }
    assert_eq!(actual.next(), None);
}
