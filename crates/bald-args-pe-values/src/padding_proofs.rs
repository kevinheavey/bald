use bald_args_pe::FunctionPadding::{Bytes, Disabled, MachineDefault};

// Bare, empty, hexadecimal with either prefix, decimal and leading-zero
// octal. Keep ASCII junk in the domain so errors must preserve the slot.
#[kani::proof]
#[kani::unwind(13)]
fn padding_keeps_the_full_count_or_preserves_the_old_setting() {
    let mut raw: [u8; 11] = kani::any();
    let kind: u8 = kani::any();
    let hex = kind >= 3;
    let digits: usize = kani::any();
    kani::assume(if hex { digits <= 9 } else { (1..=10).contains(&digits) });
    for byte in &mut raw {
        *byte &= 127;
    }
    let start = if hex {
        raw[0] = b'0';
        raw[1] = if kani::any() { b'x' } else { b'X' };
        2
    } else {
        // Other explicit radix prefixes are outside this family.
        kani::assume(raw[0] != b'0' || digits == 1 || !matches!(raw[1], b'x' | b'X' | b'b' | b'B' | b'o'));
        0
    };
    let octal = !hex && digits > 1 && raw[0] == b'0';
    let mut number: u64 = 0;
    let mut valid = digits != 0;
    for &byte in &raw[start..start + digits] {
        let digit = match byte {
            b'0'..=b'7' => byte - b'0',
            b'8'..=b'9' if !octal => byte - b'0',
            b'A'..=b'F' if hex => byte - b'A' + 10,
            b'a'..=b'f' if hex => byte - b'a' + 10,
            _ => {
                valid = false;
                0
            }
        };
        number = (if hex {
            number << 4
        } else if octal {
            number << 3
        } else {
            number * 10
        }) + u64::from(digit);
    }
    let word = &std::str::from_utf8(&raw).unwrap()[..start + digits];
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
        kani::cover!(hex && number == u64::from(u32::MAX), "hexadecimal maximum");
        kani::cover!(!hex && number == u64::from(u32::MAX), "decimal maximum");
        kani::cover!(!hex && digits == 1 && number == 5, "single decimal digit");
        kani::cover!(octal && number == 8, "leading zero selects octal");
        kani::cover!(number == 0 && old == MachineDefault, "explicit zero replaces default");
    } else {
        assert_eq!(slot, old);
        assert!(matches!(result, Err(s) if s.as_ptr() == word.as_ptr() && s.len() == word.len()));
        kani::cover!(hex && valid && number == 1 << 32, "hexadecimal one past maximum");
        kani::cover!(!hex && valid && number == 1 << 32, "decimal one past maximum");
        kani::cover!(hex && digits == 0, "hexadecimal prefix without digits");
        kani::cover!(octal && raw[1] == b'8', "invalid octal digit");
        kani::cover!(!valid && old == Bytes(u32::MAX), "invalid digit after maximum");
    }
}
