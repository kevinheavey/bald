use super::{Arguments, Quoting, ResponseOptions, Result, Span, same_span};

// Automatic native invocation, no LINK or _LINK_. Only @file words and
// ordinary operands or /out: markers, no options that consume another word.
fn environment(_: bald_env::Var) -> Option<std::ffi::OsString> {
    None
}

fn flavor(_: &mut Arguments, _: &mut Vec<Span>) -> Result<bool> {
    Ok(false)
}

fn defaults(_: &mut Arguments, _: &mut Vec<Span>, settings: [Option<std::ffi::OsString>; 2]) -> Result<()> {
    assert!(settings[0].is_none() && settings[1].is_none());
    Ok(())
}

fn options(args: &Arguments, spans: &[Span], automatic: bool, link_defaults: bool) -> ResponseOptions {
    assert!(!link_defaults && matches!(spans.len(), 1 | 2));
    let marker = args.text(spans[0]).starts_with('/') || (spans.len() == 2 && args.text(spans[1]).starts_with('/'));
    ResponseOptions { msvc: automatic && marker, ..ResponseOptions::default() }
}

#[derive(Clone, Copy)]
struct Pass {
    marker: [bool; 2],
    payload: [u8; 2],
    native: bool,
}

impl Pass {
    fn from_bytes(bits: u8, first: u8, second: u8) -> Self {
        Pass { marker: [bits & 1 != 0, bits & 2 != 0], payload: [first, second], native: bits & 4 != 0 }
    }
}

// Two readable files. Each policy gives each file an independent output
// marker and payload. The first file fixes undecided quoting by its Windows
// scan. The unreferenced decoded prefix carries the immutable pass inputs.
fn expand(args: &mut Arguments, spans: Vec<Span>, depth: usize) -> Result<()> {
    let nested = spans.len() == 1;
    assert!(depth == 0 && matches!(spans.len(), 1 | 2));
    same_span(spans[0], Span::buffer(0, 0, 2));
    if !nested {
        same_span(spans[1], Span::buffer(0, 2, 4));
    }
    assert!(args.expanded.is_empty() && args.buffers.len() == 1 && args.decoded.len() == 7);
    let data = &args.decoded;
    assert!(args.native_argv == (data[0] != 0));
    let posix = Pass::from_bytes(data[1], data[2], data[3]);
    let windows = Pass::from_bytes(data[4], data[5], data[6]);
    if args.quoting == Quoting::Undecided {
        assert!(args.gnu_response);
        if windows.marker[0] {
            args.quoting = Quoting::Windows;
            args.gnu_response = false;
        } else {
            args.quoting = Quoting::Posix;
        }
    }
    let is_windows = args.quoting == Quoting::Windows;
    let pass = if is_windows { windows } else { posix };
    args.native_argv |= pass.native;
    for i in 0..2 {
        let start = args.decoded.len();
        args.decoded.extend_from_slice(if pass.marker[i] { b"/out:" } else { b"input" });
        args.decoded.push(pass.payload[i]);
        let marker = if is_windows { "W@b" } else { "P@b" };
        args.buffers.push(marker[..if nested && i == 0 { 3 } else { 1 }].to_owned());
        assert!(start == 7 + i * 6 && args.decoded[start] != b'@');
    }
    if nested {
        super::order::expand_pass(true, &mut args.expanded);
    } else {
        super::order::expand_pass(false, &mut args.expanded);
    }
    Ok(())
}

#[kani::proof]
#[kani::stub(bald_env::get, environment)]
#[kani::stub(Arguments::take_flavor, flavor)]
#[kani::stub(Arguments::add_link_environment, defaults)]
#[kani::stub(Arguments::response_options, options)]
#[kani::stub(Arguments::expand_all, expand)]
#[kani::stub(bald_native_argv::escape_response, crate::unexpected_escape)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, crate::unexpected_error_drop)]
#[kani::stub(std::fmt::format, crate::unexpected_format)]
#[kani::stub(std::vec::Vec::push, crate::reserved_push)]
#[kani::stub(std::vec::Vec::reserve, crate::checked_reserve)]
#[kani::unwind(6)]
fn automatic_discovery_matches_a_fresh_expansion() {
    let native: bool = kani::any();
    let [p, w] = [kani::any::<u8>() & 7, kani::any::<u8>() & 7];
    let letter = || b'a' + kani::any::<u8>() % 26;
    let [a, b, c, d] = [letter(), letter(), letter(), letter()];
    let posix = Pass::from_bytes(p, a, b);
    let windows = Pass::from_bytes(w, c, d);
    let nested: bool = kani::any();
    let prefix = [u8::from(native), p, a, b, w, c, d];
    let mut args = Arguments {
        native_argv: native,
        buffers: Vec::with_capacity(3),
        decoded: Vec::with_capacity(19),
        expanded: Vec::with_capacity(2),
        ..Default::default()
    };
    args.decoded.extend_from_slice(&prefix);
    args.buffers.push("@a@b".to_owned());
    let mut spans = Vec::with_capacity(2);
    spans.push(Span::buffer(0, 0, 2));
    if !nested {
        spans.push(Span::buffer(0, 2, 4));
    }
    let Ok(()) = args.expand_cli(spans) else { panic!("automatic expansion failed") };

    // Fresh parse under the final policy. An early Windows marker wins;
    // otherwise either POSIX marker selects MSVC, even if it vanishes
    // under Windows tokenization.
    let msvc = windows.marker[0] || posix.marker[0] || posix.marker[1];
    let expected = if msvc { Quoting::Windows } else { Quoting::Posix };
    let fresh = if msvc { windows } else { posix };
    assert!(args.quoting == expected);
    assert!(args.gnu_response != msvc);
    assert!(args.native_argv == (native || fresh.native));
    assert!(args.buffers.len() == 3 && args.decoded.len() == 19 && args.expanded.len() == 2);
    assert!(args.buffers[0] == "@a@b");
    assert!(args.decoded[0] == prefix[0]);
    assert!(args.decoded[1..4] == prefix[1..4] && args.decoded[4..7] == prefix[4..]);
    for i in 0..2 {
        let stored = match (msvc, nested && i == 0) {
            (true, true) => "W@b",
            (false, true) => "P@b",
            (true, false) => "W",
            (false, false) => "P",
        };
        assert!(args.buffers[1 + i] == stored);
        same_span(args.expanded[i], Span::decoded(7 + 6 * i, 13 + 6 * i));
        let word = args.text(args.expanded[i]).as_bytes();
        assert!(&word[..3] == if fresh.marker[i] { b"/ou" } else { b"inp" });
        assert!(&word[3..5] == if fresh.marker[i] { b"t:" } else { b"ut" });
        assert!(word[5] == fresh.payload[i]);
    }
    kani::cover!(!msvc, "no marker");
    kani::cover!(windows.marker[0], "first file selects Windows");
    kani::cover!(
        !windows.marker[0] && !posix.marker[0] && posix.marker[1] && !args.native_argv && posix.native && a != c,
        "late selector changes the first word and resets native transport"
    );
    kani::cover!(
        nested && !windows.marker[0] && !posix.marker[0] && posix.marker[1] && a != c,
        "nested selector changes the outer word"
    );
    std::mem::forget(args);
}
