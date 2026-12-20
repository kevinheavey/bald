use super::{Quote, WindowsWriter, posix_byte, posix_step, windows_step};

fn byte() -> u8 {
    let byte = kani::any();
    kani::assume(byte != 0);
    byte
}

// The previous emitted prefix has already decoded exactly, leaving the
// reader inside double quotes. Appending any next payload byte restores
// that invariant and cannot borrow from the following encoded word.
fn posix_payload<const GNU: bool>() {
    let value = byte();
    let following: Option<u8> = kani::any();
    let mut encoded = Vec::new();
    posix_byte(&mut encoded, value);
    let mut state = Quote::Double;
    let out = posix_step::<GNU>(&mut state, encoded[0], || encoded.get(1).copied().or(following));
    assert_eq!(out.consumed, encoded.len());
    assert_eq!(out.literal, Some(value));
    assert!(state == Quote::Double);
}

#[kani::proof]
#[kani::unwind(4)]
fn posix_payload_round_trip() {
    posix_payload::<false>();
    posix_payload::<true>();
}

// The reader has produced the original prefix except for the writer's
// pending run of slashes. The representability condition is for the encoded
// byte string, not a fixed test length.
#[kani::proof]
fn windows_payload_round_trip() {
    let pending: usize = kani::any();
    let value = byte();
    kani::assume(pending < isize::MAX as usize);
    kani::assume(value != b'"' || pending <= (isize::MAX as usize - 1) / 2);
    let mut writer = WindowsWriter { pending };
    match writer.byte(value) {
        None => {
            assert_eq!(value, b'\\');
            assert_eq!(writer.pending, pending + 1);
        }
        Some((slashes, encoded)) => {
            assert_ne!(value, b'\\');
            let mut quoted = true;
            let (restored, step) = windows_step(&mut quoted, slashes, Some(encoded), kani::any());
            assert_eq!(restored, pending);
            assert_eq!(step.literal, Some(value));
            assert_eq!(step.consumed, 1);
            assert!(quoted && writer.pending == 0);
        }
    }
}

fn posix_frame<const GNU: bool>() {
    let mut state = Quote::Unquoted;
    let open = posix_step::<GNU>(&mut state, b'"', kani::any);
    assert!(state == Quote::Double && open.literal.is_none() && open.consumed == 1);
    let close = posix_step::<GNU>(&mut state, b'"', || Some(b'\n'));
    assert!(state == Quote::Unquoted && close.literal.is_none() && close.consumed == 1);
    let boundary = posix_step::<GNU>(&mut state, b'\n', kani::any);
    assert!(boundary.consumed == 0 && boundary.literal.is_none());
}

#[kani::proof]
fn word_boundaries_restore_the_initial_state() {
    posix_frame::<true>();
    posix_frame::<false>();
    let mut quoted = false;
    let (slashes, open) = windows_step(&mut quoted, 0, Some(b'"'), kani::any());
    assert!(quoted && slashes == 0 && open.consumed == 1 && open.literal.is_none());
    let pending: usize = kani::any();
    kani::assume(pending <= isize::MAX as usize / 2);
    let (slashes, close) = WindowsWriter { pending }.close();
    let (restored, end) = windows_step(&mut quoted, slashes, Some(close), false);
    assert!(!quoted && restored == pending && end.consumed == 1 && end.literal.is_none());
    let (slashes, boundary) = windows_step(&mut quoted, 0, Some(b'\n'), kani::any());
    assert!(slashes == 0 && boundary.consumed == 0 && boundary.literal.is_none());
}

// For arbitrary source syntax, a pair of extra backslashes always adds
// one literal slash before a quote and two everywhere else. The residual
// state and consumed non-slash bytes depend only on the base cases.
#[kani::proof]
fn windows_run_reduces_to_zero_or_one_slash() {
    let n: usize = kani::any();
    kani::assume(n <= isize::MAX as usize);
    let state: bool = kani::any();
    let byte: Option<u8> = kani::any();
    let following: bool = kani::any();
    let mut before = state;
    let mut after = state;
    let (prefix, a) = windows_step(&mut before, n, byte, following);
    let (extended, b) = windows_step(&mut after, n + 2, byte, following);
    assert_eq!(extended - prefix, if byte == Some(b'"') { 1 } else { 2 });
    assert_eq!((before, a.consumed, a.literal), (after, b.consumed, b.literal));
}

fn posix_source<const GNU: bool>() {
    // The reference state is the delimiter that would close the open quote.
    let delimiter = [None, Some(b'\''), Some(b'"')][usize::from(kani::any::<u8>() % 3)];
    let mut state = match delimiter {
        None => Quote::Unquoted,
        Some(b'"') => Quote::Double,
        _ => Quote::Single,
    };
    let byte: u8 = kani::any();
    let next: Option<u8> = kani::any();
    let step = posix_step::<GNU>(&mut state, byte, || next);
    let blank = matches!(byte, b' ' | b'\n' | b'\t' | b'\r') || GNU && matches!(byte, 11 | 12);
    let escaped = byte == b'\\'
        && (!GNU
            || delimiter.is_none()
            || delimiter == Some(b'"') && matches!(next, None | Some(b'\n' | b'$' | b'`' | b'"' | b'\\')));
    let (take, emit, close) = if blank && delimiter.is_none() {
        (0, None, None)
    } else if delimiter == Some(byte) {
        (1, None, None)
    } else if delimiter.is_none() && matches!(byte, b'\'' | b'"') {
        (1, None, Some(byte))
    } else if escaped {
        let emit = match next {
            None if !GNU => Some(byte),
            Some(b'\n') if GNU => None,
            other => other,
        };
        (1 + usize::from(next.is_some()), emit, delimiter)
    } else {
        (1, Some(byte), delimiter)
    };
    let actual = match state {
        Quote::Double => Some(b'"'),
        Quote::Single => Some(b'\''),
        Quote::Unquoted => None,
    };
    assert_eq!((step.consumed, step.literal, actual), (take, emit, close));
}

#[kani::proof]
fn arbitrary_posix_source_step_matches_both_grammars() {
    posix_source::<false>();
    posix_source::<true>();
}

#[kani::proof]
fn windows_zero_and_one_slash_match_the_grammar() {
    let inside: bool = kani::any();
    let byte: Option<u8> = kani::any();
    let pair: bool = kani::any();
    let slash: bool = kani::any();
    let mut state = inside;
    let (keep, step) = windows_step(&mut state, usize::from(slash), byte, pair);
    let (prefix, take, emit, quoted) = match byte {
        Some(b'"') if slash => (0, 1, Some(b'"'), inside),
        Some(b'"') if inside && pair => (0, 2, Some(b'"'), true),
        Some(b'"') => (0, 1, None, !inside),
        None => (usize::from(slash), 0, None, inside),
        Some(0 | b' ' | b'\t' | b'\r' | b'\n') if !inside => (usize::from(slash), 0, None, false),
        Some(value) => (usize::from(slash), 1, Some(value), inside),
    };
    assert_eq!((keep, step.consumed, step.literal, state), (prefix, take, emit, quoted));
}

// Use the canonical bytes as a cut between the two production loops. This
// keeps allocator choices in the writer out of the reader's symbolic state.
#[kani::proof]
#[kani::unwind(4)]
fn writer_emits_adjacent_word_frames() {
    let value = byte();
    let windows = kani::any();
    let mut stream = Vec::with_capacity(8);
    super::write_argument(&mut stream, &[value], windows);
    super::write_argument(&mut stream, &[], windows);

    let escaped = matches!(value, b'"' | b'\\');
    let payload = 1 + usize::from(escaped);
    assert_eq!(stream.len(), payload + 6);
    assert_eq!(stream[0], b'"');
    if escaped {
        assert_eq!(stream[1], b'\\');
    }
    assert_eq!(stream[payload], value);
    assert_eq!(stream[payload + 1], b'"');
    assert_eq!(stream[payload + 2], b'\n');
    assert_eq!(stream[payload + 3], b'"');
    assert_eq!(stream[payload + 4], b'"');
    assert_eq!(stream[payload + 5], b'\n');
}

fn read_frame<const WINDOWS: bool, const GNU: bool>(frame: &[u8], value: u8, boundary: usize) {
    let mut output = Vec::with_capacity(8);
    let decode = |source: &[u8], output: &mut Vec<u8>| {
        if WINDOWS { super::windows_word(source, output) } else { super::posix_word::<GNU>(source, output) }
    };
    assert_eq!(decode(frame, &mut output), boundary - 1);
    assert_eq!(output.as_slice(), &[value]);
    assert_eq!(decode(&frame[boundary..], &mut output), 2);
    assert_eq!(output.as_slice(), &[value]);
}

fn adjacent_words<const WINDOWS: bool, const GNU: bool>() {
    let value = byte();
    match value {
        b'"' => read_frame::<WINDOWS, GNU>(b"\"\\\"\"\n\"\"\n", value, 5),
        b'\\' => read_frame::<WINDOWS, GNU>(b"\"\\\\\"\n\"\"\n", value, 5),
        _ => read_frame::<WINDOWS, GNU>(&[b'"', value, b'"', b'\n', b'"', b'"', b'\n'], value, 4),
    }
}

#[kani::proof]
#[kani::unwind(5)]
fn adjacent_gnu_words_round_trip() {
    adjacent_words::<false, true>();
}

#[kani::proof]
#[kani::unwind(5)]
fn adjacent_llvm_posix_words_round_trip() {
    adjacent_words::<false, false>();
}

#[kani::proof]
#[kani::unwind(5)]
fn adjacent_windows_words_round_trip() {
    adjacent_words::<true, false>();
}

// The outer tokenizer has already found the first quote. Decoding the
// quoted prefix one step at a time copies its contents unchanged and
// leaves exactly the quote state from which the tail parser resumes.
#[kani::proof]
#[kani::unwind(7)]
fn quoted_prefix_preserves_the_reader_state() {
    let bytes: [u8; 6] = kani::any();
    let len: usize = kani::any();
    let prefix: usize = kani::any();
    kani::assume(prefix < len && len <= bytes.len());
    let input = &bytes[..len];
    let windows = kani::any();
    let gnu = kani::any();
    let Some((end, borrowed)) = super::quoted_prefix(input, prefix, windows) else { return };
    let mut quoted = false;
    let mut state = Quote::Unquoted;
    assert!(prefix < end && end <= len);
    for at in prefix..end {
        let byte = input[at];
        let next = input.get(at + 1).copied();
        let step = if windows {
            assert_ne!(byte, b'\\');
            windows_step(&mut quoted, 0, Some(byte), next == Some(b'"')).1
        } else if gnu {
            posix_step::<true>(&mut state, byte, || next)
        } else {
            posix_step::<false>(&mut state, byte, || next)
        };
        assert_eq!(step.consumed, 1);
        assert_eq!(step.literal, (at != prefix).then_some(byte));
    }
    if windows {
        assert!(quoted);
        assert!(prefix == 0 || input[prefix - 1] != b'\\');
    } else {
        assert!(state == if input[prefix] == b'"' { Quote::Double } else { Quote::Single });
    }
    if !borrowed {
        return;
    }
    assert!(prefix == 0 && end < len);
    let next = input.get(end + 1).copied();
    let close = if windows {
        windows_step(&mut quoted, 0, Some(input[end]), next == Some(b'"')).1
    } else if gnu {
        posix_step::<true>(&mut state, input[end], || next)
    } else {
        posix_step::<false>(&mut state, input[end], || next)
    };
    assert_eq!(close.consumed, 1);
    assert!(close.literal.is_none() && !quoted && state == Quote::Unquoted);
    if let Some(b) = next {
        assert!(if windows { super::windows_response_whitespace(b) } else { super::response_whitespace(b, gnu) });
    }
}
