use bald_args_pe::FunctionPadding::{Bytes, Disabled, MachineDefault};

// Bare and empty forms, or 9 hex digits (enough for every u32 and
// one more nibble). Any ASCII character may occur, including junk.
#[kani::proof]
#[kani::unwind(12)]
fn padding_keeps_the_full_count_or_preserves_the_old_setting() {
    let mut raw: [u8; 11] = kani::any();
    raw[0] = b'0';
    raw[1] = b'x';
    let mut number: u64 = 0;
    let mut valid = true;
    for byte in &mut raw[2..] {
        *byte &= 127;
        let digit = match *byte {
            b'0'..=b'9' => *byte - b'0',
            b'A'..=b'F' => *byte - b'A' + 10,
            b'a'..=b'f' => *byte - b'a' + 10,
            _ => {
                valid = false;
                0
            }
        };
        number = (number << 4) | u64::from(digit);
    }
    let word = std::str::from_utf8(&raw).unwrap();
    let kind: u8 = kani::any();
    let value = match kind {
        0 => None,
        1 => Some(""),
        _ => Some(word),
    };
    let old = match kani::any::<u8>() {
        0 => Disabled,
        1 => MachineDefault,
        _ => Bytes(kani::any()),
    };
    let mut slot = old;
    let result = super::set_function_padding(&mut slot, value);
    let fits = valid && number < 1 << 32;
    assert!(result.is_ok() == (kind < 2 || fits));
    if kind < 2 {
        assert_eq!(slot, MachineDefault);
        kani::cover!(kind == 0 && old == Bytes(u32::MAX), "bare after maximum");
        kani::cover!(kind == 1 && old == Disabled, "empty after disabled");
    } else if fits {
        assert_eq!(slot, Bytes(number as u32));
        kani::cover!(number == u64::from(u32::MAX), "explicit maximum");
        kani::cover!(number == 0 && old == MachineDefault, "explicit zero replaces default");
    } else {
        assert_eq!(slot, old);
        assert!(matches!(result, Err(s) if s.as_ptr() == word.as_ptr() && s.len() == word.len()));
        kani::cover!(valid && number == 1 << 32, "one past maximum");
        kani::cover!(!valid && old == Bytes(u32::MAX), "invalid digit after maximum");
    }
}
