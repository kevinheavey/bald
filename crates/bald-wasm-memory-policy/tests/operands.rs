#![cfg(kani)]

use bald_wasm_memory_policy::args::{Error, Operand, Requests};
use bald_wasm_memory_policy::{Maximum, PageSize};

#[kani::proof]
#[kani::unwind(8)]
fn replacing_memory_operands() {
    let mut requests = Requests::default();
    // A valid repair must apply only to its own operand, in either order.
    let kind = match kani::any::<(bool, bool)>() {
        (false, false) => Operand::InitialHeap,
        (false, true) => Operand::InitialMemory,
        (true, false) => Operand::MaxMemory,
        (true, true) => Operand::PageSize,
    };
    let malformed_last = kani::any();
    let fixed = kani::any();
    let zero = kani::any();
    let repaired = if zero { "0" } else { "1" };
    if fixed {
        requests.fix_maximum();
    }
    if malformed_last {
        requests.set(kind, repaired);
        requests.set(kind, "x");
    } else {
        requests.set(kind, "x");
        requests.set(kind, repaired);
    }
    let actual = requests.resolve().map_err(|errors| errors.diagnostics().next().unwrap());
    if malformed_last {
        assert!(matches!(actual, Err(Error::Number(which, "x")) if which == kind));
    } else if zero && kind == Operand::PageSize {
        assert_eq!(actual, Err(Error::PageSize));
    } else if !zero && fixed && kind == Operand::MaxMemory {
        assert_eq!(actual, Err(Error::ConflictingMaximum));
    } else {
        let resolved = actual.unwrap();
        assert_eq!(resolved.page == PageSize::Byte, kind == Operand::PageSize);
        assert_eq!(resolved.heap, u64::from(!zero && kind == Operand::InitialHeap));
        assert_eq!(resolved.initial.map(|n| n.get()), (!zero && kind == Operand::InitialMemory).then_some(1));
        match resolved.maximum {
            Maximum::Automatic => {
                assert!(!fixed && (zero || kind != Operand::MaxMemory));
            }
            Maximum::Fixed => {
                assert!(fixed && (zero || kind != Operand::MaxMemory));
            }
            Maximum::Bytes(n) => {
                assert!(!fixed && kind == Operand::MaxMemory && !zero && n.get() == 1);
            }
        }
        kani::cover!(zero && fixed && kind == Operand::MaxMemory, "zero maximum repairs the conflict");
    }
}

// LLVM lld/Common/Args.cpp getInteger reads a signed decimal int64. The Wasm
// driver assigns it to unsigned byte counts and validates layout afterwards.
#[kani::proof]
#[kani::unwind(5)]
fn signed_memory_decimal() {
    let digit: u8 = kani::any_where(|n| *n <= 9);
    let prefix: u8 = kani::any_where(|n| *n < 3);
    let bytes = [if prefix == 1 { b'-' } else { b'+' }, b'0' + digit];
    let word = std::str::from_utf8(if prefix == 0 { &bytes[1..] } else { &bytes }).unwrap();
    let mut requests = Requests::default();
    requests.set(Operand::InitialHeap, word);
    let result = requests.resolve().map_err(|errors| errors.diagnostics().next().unwrap());
    if prefix == 2 {
        assert!(matches!(result, Err(Error::Number(Operand::InitialHeap, _))));
    } else {
        let value = if prefix == 1 { -i64::from(digit) } else { i64::from(digit) };
        assert_eq!(result.map(|c| c.heap), Ok(value as u64));
        kani::cover!(prefix == 1 && digit == 0, "signed zero is an explicit zero heap");
    }
}

#[kani::proof]
#[kani::unwind(22)]
fn signed_memory_decimal_limits() {
    // Keep the actual parser and both sides of each range boundary. Using
    // literals here also keeps heap allocation out of the proof.
    fn check(word: &str, expected: Option<i64>) {
        let mut requests = Requests::default();
        requests.set(Operand::InitialHeap, word);
        let result = requests.resolve();
        assert_eq!(result.ok().map(|config| config.heap), expected.map(|n| n as u64));
    }
    check("-9223372036854775809", None);
    check("-9223372036854775808", Some(i64::MIN));
    check("9223372036854775807", Some(i64::MAX));
    check("9223372036854775808", None);
}

// Independently select malformed operands, an invalid numeric page size and a
// fixed maximum. Check every reported error, its operand and its position.
#[kani::proof]
#[kani::unwind(8)]
fn memory_configuration_reports_all_operand_errors() {
    let bad: [bool; 4] = kani::any();
    let fixed = kani::any();
    let invalid_page = kani::any();
    let nonzero_max = kani::any();
    let fields = [Operand::InitialHeap, Operand::InitialMemory, Operand::MaxMemory, Operand::PageSize];
    let values = ["1", "1", if nonzero_max { "1" } else { "0" }, if invalid_page { "2" } else { "1" }];
    let mut requests = Requests::default();
    for i in 0..4 {
        requests.set(fields[i], if bad[i] { "x" } else { values[i] });
    }
    if fixed {
        requests.fix_maximum();
    }
    let result = requests.resolve();
    let maximum_conflict = fixed && nonzero_max && !bad[2];
    assert_eq!(result.is_err(), bad.contains(&true) || invalid_page || maximum_conflict);
    if let Err(errors) = result {
        let mut actual = errors.diagnostics();
        for i in 0..4 {
            if bad[i] {
                assert_eq!(actual.next(), Some(Error::Number(fields[i], "x")));
            }
        }
        if bad[3] || invalid_page {
            assert_eq!(actual.next(), Some(Error::PageSize));
        }
        if maximum_conflict {
            assert_eq!(actual.next(), Some(Error::ConflictingMaximum));
        }
        assert!(actual.next().is_none());
        kani::cover!(bad[0] && bad[1] && bad[3] && maximum_conflict, "five numeric errors together");
    }
}
