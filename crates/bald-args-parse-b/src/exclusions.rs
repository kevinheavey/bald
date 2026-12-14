#[kani::proof]
#[kani::unwind(5)]
fn pe_exclusions_keep_exactly_nonempty_names() {
    let lld: bool = kani::any();
    let ch: char = kani::any();
    let separators: &[char] = if lld { &[','] } else { &[',', ':'] };
    assert!(super::pe::exclusion_separator(lld)(ch) == separators.contains(&ch));

    // Each nonempty field fits in four bits (two each for byte offset
    // and length). Appending those digits preserves order and duplicates.
    let input = kani::any::<[u8; 3]>().map(|b| b & 127);
    let text = std::str::from_utf8(&input).unwrap();
    let actual = super::pe::exclusion_names(text, lld).fold(0u32, |out, field| {
        let start = if field.as_ptr() == input.as_ptr() {
            0
        } else if field.as_ptr() == input[1..].as_ptr() {
            1
        } else {
            assert!(field.as_ptr() == input[2..].as_ptr());
            2
        };
        assert!(!field.is_empty() && field.len() <= 3);
        (out << 4) | (start << 2) | field.len() as u32
    });
    let mut expected = 0u32;
    let mut start = 0;
    for i in 0..=3 {
        if i == 3 || input[i] == b',' || (!lld && input[i] == b':') {
            if start < i {
                expected = (expected << 4) | ((start as u32) << 2) | (i - start) as u32;
            }
            start = i + 1;
        }
    }
    assert!(actual == expected);
    kani::cover!(lld && input[1] == b':' && actual == 3, "embedded colon");
    kani::cover!(!lld && input[1] == b':' && actual == 0x19, "GNU colon splits");
    kani::cover!(lld && input[1] == b',' && input[0] == input[2] && actual == 0x19, "duplicate names");
    kani::cover!(actual == 0, "no names");
    kani::cover!(actual == 5, "drop both empty fields");
}
