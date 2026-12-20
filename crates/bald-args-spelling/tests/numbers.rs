use bald_args_spelling::numbers::strtoul;

#[test]
fn strtoul_saturates_overflow_before_applying_a_sign() {
    for text in ["18446744073709551616", "-18446744073709551616", "-0x10000000000000000", "+18446744073709551616"] {
        assert_eq!(strtoul(text), (Some(u64::MAX), ""));
    }
    assert_eq!(strtoul("-18446744073709551615"), (Some(1), ""));
    assert_eq!(strtoul("-1"), (Some(u64::MAX), ""));
    assert_eq!(strtoul(" 	+010tail"), (Some(8), "tail"));
}

#[test]
fn llvm_readers_preserve_sign_radix_and_overflow_boundaries() {
    use bald_args_spelling::numbers::{gnu_unsigned, llvm_signed, llvm_unsigned};
    for (text, value) in [("010", 8), ("0b11", 3), ("0B11", 3), ("0xF", 15), ("0o17", 15), ("0", 0)] {
        assert_eq!(llvm_unsigned(text, 0), Some(value));
    }
    for text in ["0O17", "0o", "+1", "-1", " 1", "1 ", "18446744073709551616"] {
        assert_eq!(llvm_unsigned(text, 0), None, "{text}");
    }
    assert_eq!(llvm_unsigned("010", 10), Some(10));
    assert_eq!(llvm_signed::<0>("-0b11"), Some(-3));
    assert_eq!(llvm_signed::<10>("-9223372036854775808"), Some(i64::MIN));
    assert_eq!(llvm_signed::<10>("9223372036854775808"), None);
    assert_eq!(llvm_signed::<10>("-9223372036854775809"), None);
    assert_eq!(gnu_unsigned("+0220"), Some(144));
    assert_eq!(gnu_unsigned(" 0x90"), Some(144));
    assert_eq!(gnu_unsigned("144junk"), None);
    assert_eq!(gnu_unsigned("0b11"), None);
}

#[test]
fn radix_and_optional_lookahead_preserve_utf8_boundaries() {
    use bald_args_spelling::{
        auto_radix_digits,
        scan::{g_operand, thread_count_operand},
    };
    for (text, expected) in [
        ("", (10, "")),
        ("0", (10, "0")),
        ("λ", (10, "λ")),
        ("0λ", (8, "λ")),
        ("0xλ", (16, "λ")),
        ("0O7", (8, "O7")),
        ("0B", (2, "")),
        ("0o", (8, "")),
    ] {
        assert_eq!(auto_radix_digits(text), expected);
        assert_eq!(g_operand(text), text.starts_with('0').then_some(text));
        assert_eq!(thread_count_operand(text), (text == "0").then_some(text));
    }
    for text in ["0xFF", "0b22", "0o9", "08"] {
        assert_eq!(thread_count_operand(text), Some(text));
    }
}
