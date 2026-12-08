use super::{BuildId, Request, StyleError, parse_hex};

#[kani::proof]
#[kani::unwind(10)]
fn winning_switch_can_replace_every_previous_style() {
    let forms = [
        None,
        Some("none"),
        Some("fast"),
        Some("sha1"),
        Some("tree"),
        Some("uuid"),
        Some("0x"),
        Some("0xffa"),
        Some("bad"),
        Some("0xz"),
    ];
    let previous: u8 = kani::any_where(|n| usize::from(*n) < forms.len());
    let next: u8 = kani::any_where(|n| usize::from(*n) < forms.len());
    let mut request = Request::default();
    let mut target = None;
    assert!(request.apply_to(&mut target).is_ok() && target.is_none());
    request.select(forms[usize::from(previous)]);
    let replace: bool = kani::any();
    if replace {
        request.select(forms[usize::from(next)]);
    }
    let actual = request.apply_to(&mut target).map(|()| target);
    let expected = if replace { next } else { previous };
    assert!(match (expected, actual) {
        (0 | 2, Ok(Some(BuildId::Fast)))
        | (1, Ok(None))
        | (3 | 4, Ok(Some(BuildId::Sha1)))
        | (5, Ok(Some(BuildId::Uuid))) => true,
        (6, Ok(Some(BuildId::Hex(bytes)))) => bytes.is_empty(),
        (7, Ok(Some(BuildId::Hex(bytes)))) => bytes == [255, 10],
        (8, Err(StyleError::Unknown("bad"))) | (9, Err(StyleError::InvalidHex(b"z"))) => true,
        _ => false,
    });
    kani::cover!(replace && previous == 9 && expected == 0, "bare switch repairs malformed hex");
}

// An independent ASCII grammar and byte-position oracle for the LLVM encoding.
fn digit(ch: u8) -> Option<u8> {
    match ch {
        b'0'..=b'9' => Some(ch - b'0'),
        b'a'..=b'f' => Some(ch - b'a' + 10),
        b'A'..=b'F' => Some(ch - b'A' + 10),
        _ => None,
    }
}

#[kani::proof]
#[kani::unwind(8)]
fn literals_preserve_nibble_order_or_report_the_first_bad_pair() {
    let input: [u8; 7] = kani::any();
    let len: usize = kani::any_where(|n| *n <= input.len());
    let input = &input[..len];
    let parsed = parse_hex(input);
    if let Some(index) = input.iter().position(|&c| digit(c).is_none()) {
        let start = index & !1;
        let expected = &input[start..(start + 2).min(len)];
        assert!(matches!(parsed, Err(StyleError::InvalidHex(pair)) if core::ptr::eq(pair, expected)));
    } else {
        let Ok(bytes) = parsed else { panic!("valid hex rejected") };
        assert_eq!(bytes.len(), len.div_ceil(2));
        if len != 0 {
            let i: usize = kani::any_where(|i| *i < len);
            let byte = bytes[i / 2];
            let expected = digit(input[i]).unwrap();
            if i.is_multiple_of(2) && i + 1 < len {
                assert_eq!(byte >> 4, expected);
            } else if i.is_multiple_of(2) {
                assert_eq!(byte, expected);
            } else {
                assert_eq!(byte & 15, expected);
            }
        }
    }
}

#[kani::proof]
#[kani::unwind(12)]
fn literal_section_preserves_the_module_prefix_and_contains_exact_bytes() {
    let prefix: [u8; 5] = kani::any();
    let data: [u8; 5] = kani::any();
    let len: usize = kani::any_where(|n| *n <= data.len());
    let start: usize = kani::any_where(|n| *n <= prefix.len());
    let mut module = Vec::with_capacity(12 + prefix.len() + data.len());
    module.extend_from_slice(&prefix[..start]);
    super::append_section(&mut module, &data[..len]).unwrap();
    assert_eq!(module.len(), start + 12 + len);
    let i: usize = kani::any_where(|i| *i < module.len());
    let expected = if i < start {
        prefix[i]
    } else {
        match i - start {
            0 => 0,
            1 => (10 + len) as u8,
            n @ 2..=10 => b"\x08build_id"[n - 2],
            11 => len as u8,
            n => data[n - 12],
        }
    };
    assert_eq!(module[i], expected);
}

// Independent of uint_bytes: each group contains seven data bits, and
// exactly the nonfinal groups carry a continuation bit.
fn width(value: u128) -> usize {
    match value {
        0..=0x7f => 1,
        0x80..=0x3fff => 2,
        0x4000..=0x1f_ffff => 3,
        0x20_0000..=0xfff_ffff => 4,
        _ => 5,
    }
}

fn group(value: u32, index: usize, length: usize) -> u8 {
    let bits = ((value >> (7 * index)) & 127) as u8;
    if index + 1 < length { bits | 128 } else { bits }
}

#[kani::proof]
#[kani::unwind(6)]
fn every_representable_section_places_the_id_after_both_complete_lengths() {
    let size: usize = kani::any();
    let mut header = Vec::with_capacity(20);
    let written = super::write_header(&mut header, size).is_some();
    let id_width = width(size as u128);
    let payload = size as u128 + 9 + id_width as u128;
    assert_eq!(written, payload <= u128::from(u32::MAX));
    if !written {
        assert!(header.is_empty());
        return;
    }
    let payload_width = width(payload);
    let name_start = 1 + payload_width;
    let length_start = name_start + 9;
    assert_eq!(header.len(), length_start + id_width);
    let pos: usize = kani::any_where(|p| *p < header.len());
    let expected = if pos == 0 {
        0
    } else if pos < name_start {
        group(payload as u32, pos - 1, payload_width)
    } else if pos < length_start {
        b"\x08build_id"[pos - name_start]
    } else {
        group(size as u32, pos - length_start, id_width)
    };
    assert_eq!(header[pos], expected);
}
