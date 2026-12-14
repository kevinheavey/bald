use super::{Group, ResponseSyntax, replay_response};

// Every candidate is a standalone word. Check once per candidate that
// response generation retains it as such, before choosing the sequence.
fn retained(word: &str) {
    let argv = [word];
    let mut groups = ResponseSyntax::Wasm.groups(&argv);
    let group = groups.next().unwrap();
    let Group::Words { head, values } = group else { unreachable!() };
    assert!(values.is_empty());
    assert!(std::ptr::eq(word, head));
    assert!(group.for_response());
    assert!(groups.next().is_none());
}

#[kani::proof]
#[kani::unwind(17)]
fn replay_preserves_effective_layout_across_default_changes() {
    let options = [("--incremental", Some(true)), ("--no-incremental", Some(false)), ("input.o", None)];
    retained(options[0].0);
    retained(options[1].0);
    retained(options[2].0);
    let (first, left) = options[usize::from(kani::any::<u8>() % 3)];
    let (second, right) = options[usize::from(kani::any::<u8>() % 3)];
    // Response expansion can supply a later override after both initial words.
    let (tail, later) = options[usize::from(kani::any::<u8>() % 3)];
    let extended: bool = kani::any();
    // Independent defaults include changes in environment or debug probing.
    let original_default: bool = kani::any();
    let replay_default: bool = kani::any();
    let explicit = later.filter(|_| extended).or(right).or(left);
    let original = explicit.unwrap_or(original_default);
    let response = if extended {
        replay_response(&[first, second, tail], Some(original), false)
    } else {
        replay_response(&[first, second], Some(original), false)
    };
    // The three legal command suffixes have different lengths. Verify
    // every byte by arbitrary index instead of unrolling three memcmps.
    let (mut replayed, expected) = match response.len() {
        n if n == "--incremental @response.txt".len() => (true, "--incremental @response.txt"),
        n if n == "--no-incremental @response.txt".len() => (false, "--no-incremental @response.txt"),
        n if n == "@response.txt".len() => (replay_default, "@response.txt"),
        _ => unreachable!(),
    };
    let index = usize::from(kani::any::<u8>()) % expected.len();
    assert_eq!(response.as_bytes()[index], expected.as_bytes()[index]);
    // A missing final word has the same effect as an ordinary input.
    for arg in [first, second, if extended { tail } else { "input.o" }] {
        match arg {
            "--incremental" => replayed = true,
            "--no-incremental" => replayed = false,
            _ => {}
        }
    }
    assert!(replayed == original);
    assert_eq!(response.len() == "@response.txt".len(), explicit.is_some());
    kani::cover!(explicit.is_none() && original && !replay_default);
    kani::cover!(explicit.is_none() && !original && replay_default);
    kani::cover!(left == Some(false) && right == Some(true));
    kani::cover!(left == Some(true) && right == Some(false));
    kani::cover!(extended && left.is_none() && right.is_none() && later.is_some(), "only a late option");
    kani::cover!(extended && right == Some(false) && later == Some(true), "late option overrides an earlier one");
}
