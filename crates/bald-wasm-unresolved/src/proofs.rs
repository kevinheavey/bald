use super::{Action, Flag, Policy, Requests};

// Each operand class has distinct observable behavior. Keep two invalid
// spellings so the diagnostic must preserve the *winning* invalid value.
const OPERANDS: [&str; 5] = ["report-all", "ignore-all", "import-dynamic", "", "bad-policy"];

fn operand() -> usize {
    let index = kani::any();
    kani::assume(index < OPERANDS.len());
    index
}

fn expected(symbols: Option<usize>, warn: bool, allow: bool, import: bool) -> Result<Policy, &'static str> {
    let action = match symbols {
        Some(i @ 3..) => return Err(OPERANDS[i]),
        _ if allow => Action::Ignore,
        Some(2) => Action::ImportDynamic,
        Some(1) => Action::Ignore,
        _ if warn => Action::Warn,
        _ => Action::Error,
    };
    Ok(Policy { action, import_undefined: allow || import })
}

#[kani::proof]
#[kani::unwind(17)]
fn every_prefix_retains_the_last_operands_and_all_sticky_flags() {
    let empty = Requests::default();
    assert_eq!((empty.symbols, empty.warn, empty.allow, empty.import), (None, false, false, false));
    assert_eq!(empty.resolve(), expected(None, false, false, false));

    // Induction step from any prefix, including settings currently masked
    // by another flag. The history length does not enter the bound.
    let previous = kani::any::<bool>().then(operand);
    let (warn, allow, import) = (kani::any(), kani::any(), kani::any());
    let mut requests = Requests { symbols: previous.map(|i| OPERANDS[i]), warn, allow, import };
    let next = kani::any::<u8>();
    kani::assume(next <= 4);
    let value = operand();
    requests.apply(match next {
        0 => Flag::Symbols(OPERANDS[value]),
        1 => Flag::Warn,
        2 => Flag::Error,
        3 => Flag::AllowUndefined,
        _ => Flag::ImportUndefined,
    });

    let last = if next == 0 { Some(value) } else { previous };
    let warn = next == 1 || (next != 2 && warn);
    let allow = allow || next == 3;
    let import = import || next == 4;
    assert_eq!(
        (requests.symbols, requests.warn, requests.allow, requests.import),
        (last.map(|i| OPERANDS[i]), warn, allow, import)
    );
    assert_eq!(requests.resolve(), expected(last, warn, allow, import));
    kani::cover!(previous == Some(3) && next == 0 && value == 0 && warn && !allow, "repaired policy restores warnings");
    kani::cover!(allow && last == Some(4), "allow still validates the winning operand");
}

#[kani::proof]
#[kani::unwind(20)]
fn only_the_three_exact_spellings_are_accepted() {
    // Any UTF-8 word shorter than the buffer can be followed by 0xff;
    // a full-length valid word occupies the entire first chunk.
    let bytes: [u8; 15] = kani::any();
    let raw = bytes.utf8_chunks().next().unwrap().valid();
    let mut requests = Requests::default();
    requests.apply(Flag::Symbols(raw));
    let action = match raw.as_bytes() {
        b"report-all" => Action::Error,
        b"ignore-all" => Action::Ignore,
        b"import-dynamic" => Action::ImportDynamic,
        _ => {
            assert!(requests.resolve().is_err_and(|bad| core::ptr::eq(bad, raw)));
            return;
        }
    };
    assert_eq!(requests.resolve(), Ok(Policy { action, import_undefined: false }));
}
