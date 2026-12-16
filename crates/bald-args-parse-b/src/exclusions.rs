#[kani::proof]
#[kani::unwind(7)]
fn pe_exclusions_keep_exactly_nonempty_names() {
    let lld: bool = kani::any();
    let ch: char = kani::any();
    let separators: &[char] = if lld { &[','] } else { &[',', ':'] };
    assert!(super::pe::exclusion_separator(lld)(ch) == separators.contains(&ch));

    // At most three nonempty names in five bytes. Encode their spans
    // as base-64 digits with three bits each for offset and length.
    let input = kani::any::<[u8; 5]>().map(|b| b & 127);
    let len = usize::from(kani::any::<u8>() % 6);
    let text = std::str::from_utf8(&input[..len]).unwrap();
    let pe = super::PeArgs { lld_mingw: lld, ..Default::default() };
    let actual = super::pe::exclusion_names(text, &pe).fold(0u32, |out, field| {
        let start = (field.as_ptr() as usize) - (input.as_ptr() as usize);
        assert!(!field.is_empty() && start + field.len() <= len);
        (out << 6) | ((start as u32) << 3) | field.len() as u32
    });
    let mut expected = 0u32;
    let mut start = 0;
    for i in 0..=len {
        if i == len || input[i] == b',' || (!lld && input[i] == b':') {
            if start < i {
                expected = (expected << 6) | ((start as u32) << 3) | (i - start) as u32;
            }
            start = i + 1;
        }
    }
    assert!(actual == expected);
    kani::cover!(actual == 0x1461, "three names in order");
    kani::cover!(len == 3 && lld && input[1] == b':' && actual == 3, "embedded colon");
    kani::cover!(len == 3 && !lld && input[1] == b':' && actual == 0x51, "GNU colon splits");
    kani::cover!(len == 3 && lld && input[1] == b',' && input[0] == input[2] && actual == 0x51, "duplicate names");
    kani::cover!(actual == 0, "no names");
    kani::cover!(len == 3 && actual == 9, "drop both empty fields");
}
