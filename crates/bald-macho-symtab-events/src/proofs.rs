use super::{Event, FunctionStabs, Name};
use bald_macho_types::{N_FUN, Nlist64};

fn check_pair(state: &mut FunctionStabs, label: &'static [u8]) -> bool {
    let (folded, live, value, desc, section, address): (bool, bool, u64, u16, u8, u64) = kani::any();
    let start = Nlist64 { n_type: N_FUN, n_strx: 1, n_desc: desc, n_sect: 1, n_value: value };
    let mut translated = false;
    let first = state
        .forward(
            &start,
            false,
            || folded,
            || Name::Bytes(label),
            || {
                translated = true;
                Ok::<_, ()>(live.then_some((section, address)))
            },
        )
        .unwrap();
    assert!(translated != folded);
    match first {
        None => assert!(folded),
        Some(Event::Intern(Name::Bytes(bytes))) => assert!(!live && !folded && bytes == label),
        Some(Event::Symbol { name: Name::Bytes(bytes), n_type, n_sect, n_desc, n_value }) => {
            assert!(live && !folded && bytes == label && n_type == N_FUN);
            assert!(n_sect == section && n_value == address && n_desc == desc);
        }
        _ => panic!("unexpected function event"),
    }

    let length = kani::any();
    let size = Nlist64 { n_type: N_FUN, n_strx: 0, n_desc: 0, n_sect: 0, n_value: length };
    let second = state
        .forward::<()>(&size, true, || panic!("folded size"), || Name::Bytes(b""), || panic!("translated size"))
        .unwrap();
    let emitted = live && !folded;
    assert!(second.is_some() == emitted);
    if let Some(event) = second {
        let Event::Symbol { name: Name::Bytes(bytes), n_type, n_sect, n_desc, n_value } = event else {
            panic!("missing size")
        };
        assert!(bytes.is_empty() && n_type == N_FUN && n_desc == 0 && n_sect == 0 && n_value == length);
    }
    kani::cover!(folded && live, "folded function omitted");
    kani::cover!(!folded && !live && length > 0, "stripped function has no size row");
    emitted
}

// Non-N_FUN records bypass forward. Its entire history is the suppression
// bit of the last named function. Check one step from either bit, even for
// a missing or repeated size row. Translation failure ends the stream.
fn check_step() {
    let (prior, anonymous, folded, live, error): (bool, bool, bool, bool, bool) = kani::any();
    let mut state = FunctionStabs { omitted: prior };
    let symbol =
        Nlist64 { n_type: N_FUN, n_strx: kani::any(), n_desc: kani::any(), n_sect: kani::any(), n_value: kani::any() };
    let relocated = kani::any();
    let label = if anonymous { b"".as_slice() } else { b"f" };
    let mut named = false;
    let mut translated = false;
    let event = state.forward(
        &symbol,
        anonymous,
        || folded,
        || {
            named = true;
            Name::Bytes(label)
        },
        || {
            translated = true;
            if error { Err(()) } else { Ok(live.then_some(relocated)) }
        },
    );
    let omitted = if anonymous { prior } else { folded };
    assert!(named == !omitted);
    assert!(translated == (!anonymous && !folded));
    assert!(event.is_err() == (translated && error));
    let Ok(event) = event else { return };
    let stripped = translated && !live;
    assert!(state.omitted == (omitted || stripped));
    match event {
        None => assert!(omitted),
        Some(Event::Intern(Name::Bytes(bytes))) => assert!(stripped && bytes == label),
        Some(Event::Symbol { name: Name::Bytes(bytes), n_type, n_sect, n_desc, n_value }) => {
            assert!(!omitted && !stripped && bytes == label && n_type == N_FUN && n_desc == symbol.n_desc);
            let expected = if anonymous { (symbol.n_sect, symbol.n_value) } else { relocated };
            assert!((n_sect, n_value) == expected);
        }
        _ => panic!("unexpected function event"),
    }
    kani::cover!(prior && anonymous, "suppression survives another anonymous row");
    kani::cover!(prior && translated && live, "a named function clears stale suppression");
}

#[kani::proof]
#[kani::unwind(4)]
fn debug_map_keeps_each_size_with_its_own_function() {
    let mut state = FunctionStabs::default();
    assert!(!state.omitted);
    check_step();
    let a = check_pair(&mut state, b"a");
    let b = check_pair(&mut state, b"b");
    kani::cover!(!a && b, "forwarding resumes");
    kani::cover!(a && !b, "only the first pair survives");
}
