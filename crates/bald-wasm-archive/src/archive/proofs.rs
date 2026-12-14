use super::MemberWidth;

#[allow(dead_code, reason = "referenced by kani::stub")]
fn diagnostic(_: std::fmt::Arguments<'_>) -> String {
    String::new()
}

#[allow(dead_code, reason = "referenced by kani::stub")]
fn discard(_: &mut anyhow::Error) {}

#[allow(dead_code, reason = "referenced by kani::stub")]
fn unexpected_trace(_: &std::backtrace::Backtrace, _: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    panic!("unexpected backtrace")
}

#[kani::proof]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, unexpected_trace)]
// Allow the byte comparison of the 15-byte target_features name.
#[kani::unwind(16)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, discard)]
#[kani::stub(std::fmt::format, diagnostic)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
fn lazy_member_must_match_the_selected_memory_width() {
    // One imported or defined memory, with limits in one byte.
    // The lazy scan stops at the flags, before inspecting the limits.
    let (wide, shared, imported): (bool, bool, bool) = kani::any();
    let flags = 1 + 2 * u8::from(shared) + 4 * u8::from(wide);
    let low = kani::any::<u8>() & 127;
    let high = kani::any::<u8>() & 127;
    kani::assume(low <= high);
    let target: Option<bool> = kani::any();
    let mut scan = MemberWidth { expected: target, memory64: false };
    let has_memory = kani::any::<bool>();
    if !has_memory {
        // A member without a memory section can still require memory64.
        let feature = if wide { b"\x01+\x08memory64" } else { b"\x01-\x08memory64" };
        assert!(scan.custom("target_features", feature).is_ok());
    } else if imported {
        assert!(scan.section(2, &[1, 1, b'm', 1, b'f', 2, flags, low, high]).is_ok());
    } else {
        assert!(scan.section(5, &[1, flags, low, high]).is_ok());
    }
    assert!(scan.memory64 == (target.is_some() && wide));
    // The linking metadata must leave the observed width unchanged.
    assert!(scan.section(0, b"\x07linking\x02").is_ok());
    assert!(scan.custom("linking", &[2]).is_ok());
    let accept = match target {
        Some(true) => wide,
        Some(false) => !wide,
        None => true,
    };
    assert!(scan.matches() == accept);
    kani::cover!(has_memory && imported && target == Some(false) && wide, "unselected wasm64 member rejected");
    kani::cover!(has_memory && !imported && target == Some(true) && !wide, "unselected wasm32 member rejected");
    kani::cover!(has_memory && target == Some(false) && !wide && shared, "shared memory32 accepted");
    kani::cover!(has_memory && target == Some(true) && wide && !shared, "memory64 accepted");
    kani::cover!(!has_memory && target == Some(false) && wide, "memory64 feature alone rejects memory32");
    kani::cover!(!has_memory && target == Some(false) && !wide, "disallowed memory64 is not a requirement");
    kani::cover!(target.is_none() && wide, "unspecified target accepts memory64");
}
