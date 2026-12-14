use super::plan_append;

// Track an arbitrary destination in the new suffix. The six possible
// source bytes have distinct, nonzero labels so every mix-up is visible.
#[kani::proof]
#[kani::unwind(4)]
fn three_pieces_tile_the_suffix_or_decline() {
    const PREFIX: usize = 2;
    const END: usize = 10;
    let file = usize::from(kani::any::<u8>() & 3);
    let probe = usize::from(kani::any::<u8>() & 7);
    let starts = kani::any::<[u8; 3]>().map(|v| usize::from(v & 15));
    kani::assume(starts[0] <= starts[1] && starts[1] <= starts[2]);
    let sizes = kani::any::<[u8; 3]>().map(|v| usize::from(v % 3));
    let pieces = [(starts[0], &[1, 2][..sizes[0]]), (starts[1], &[3, 4][..sizes[1]]), (starts[2], &[5, 6][..sizes[2]])];
    let mut source = 0;
    let mut fits = true;
    let mut overlap = false;
    let position = file + PREFIX + probe;
    for i in 0..3 {
        if sizes[i] == 0 {
            continue;
        }
        let end = starts[i] + sizes[i];
        fits &= starts[i] >= file + PREFIX && end <= file + END;
        for j in 0..i {
            overlap |= sizes[j] != 0 && starts[j] + sizes[j] > starts[i];
        }
        if (starts[i]..end).contains(&position) {
            source = (2 * i + 1 + position - starts[i]) as u8;
        }
    }
    let mut hits = 0;
    let mut actual = 0;
    let mut bounded = true;
    let accepted = plan_append(PREFIX, file, &pieces, END, |at, bytes, len| {
        bounded &= at + len <= END - PREFIX;
        if let Some(slice) = bytes {
            assert_eq!(slice.len(), len);
        }
        if (at..at + len).contains(&probe) {
            hits += 1;
            actual = bytes.map_or(0, |s| s[probe - at]);
        }
    });
    assert_eq!(accepted, fits && !overlap);
    if accepted {
        assert!(bounded && hits == 1);
        assert_eq!(source, actual);
    }
    kani::cover!(
        accepted && file > 0 && sizes[0] == 2 && sizes[1] == 2 && sizes[2] == 2 && probe == 7 && actual == 0,
        "final padding"
    );
    kani::cover!(accepted && sizes[1] == 0 && actual == 6, "empty middle piece");
    kani::cover!(fits && overlap && !accepted, "overlap");
    kani::cover!(!accepted && starts[0] < file && sizes[0] > 0, "before file base");
}

// Keep all error branches and their Result status, ignoring diagnostic
// formatting, stack capture and destruction of the boxed error.
#[allow(dead_code, reason = "Kani substitution")]
fn diagnostic(_: std::fmt::Arguments<'_>) -> String {
    String::new()
}
#[allow(dead_code, reason = "Kani substitution")]
fn discard(_: &mut anyhow::Error) {}

#[allow(dead_code, reason = "Kani substitution")]
fn overflow(_: std::num::TryFromIntError, _: &'static str) -> anyhow::Error {
    anyhow::Error::msg("overflow")
}
#[allow(dead_code, reason = "Kani substitution")]
fn too_long(_: std::num::TryFromIntError, _: String) -> anyhow::Error {
    anyhow::Error::msg("payload too long")
}

#[allow(dead_code, reason = "Kani substitution")]
fn unexpected_trace(_: &std::backtrace::Backtrace, _: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    panic!("unexpected backtrace")
}

#[kani::proof]
#[kani::unwind(11)]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, unexpected_trace)]
#[kani::stub(bald_error::implementation::integer_context, overflow)]
#[kani::stub(bald_error::implementation::integer_context_message, too_long)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::stub(std::fmt::format, diagnostic)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, discard)]
fn string_reservation_and_signing_follow_indirect_symbols() {
    use super::{LinkeditLayout, LinkeditPayload};

    // Exercise the same conversion used for each piece without allocating
    // a multi-gigabyte slice. Keep the byte-backed layout check below.
    let bytes: usize = kani::any();
    let converted = super::payload_size(bytes, "symbol-table");
    assert!(converted.is_ok() == ((bytes as u128) <= u128::from(u32::MAX)));
    if let Ok(size) = converted {
        assert_eq!(size as usize, bytes);
    }
    kani::cover!(bytes as u128 == 1 << 32, "one piece exceeds the field by one byte");
    kani::cover!(bytes == u32::MAX as usize, "largest representable piece");

    let start: u64 = kani::any();
    let reserved: u32 = kani::any();
    let len: usize = kani::any();
    let signed: bool = kani::any();
    let piece = |bytes: &'static [u8; 16]| &bytes[..usize::from(kani::any_where(|n: &u8| *n <= 16))];
    let payload = LinkeditPayload {
        rebase: piece(&[1; 16]),
        bind: piece(&[2; 16]),
        weak_bind: piece(&[3; 16]),
        chained: piece(&[4; 16]),
        export: piece(&[5; 16]),
        function_starts: piece(&[6; 16]),
        data_in_code: piece(&[7; 16]),
        symtab: piece(&[8; 16]),
        indirect: piece(&[9; 16]),
        strtab: &[],
    };
    // String bytes are written by the caller. Widen before arithmetic,
    // so only the final representability of the offsets matters.
    let p = &payload;
    let sym = u128::from(start)
        + p.rebase.len() as u128
        + p.bind.len() as u128
        + p.weak_bind.len() as u128
        + p.chained.len() as u128
        + p.export.len() as u128
        + p.function_starts.len() as u128
        + p.data_in_code.len() as u128;
    let indirect = sym + p.symtab.len() as u128;
    let tail = indirect + p.indirect.len() as u128;
    let floor = tail.max(u128::from(reserved));
    let strings = floor.div_ceil(8) * 8;
    let end = strings + len as u128;
    let signature = if signed { end.div_ceil(16) * 16 } else { end };
    let limit = u128::from(u32::MAX);
    let layout = LinkeditLayout::with_strings(start, p, std::path::Path::new(""), signed, (reserved, len));
    assert!(layout.is_ok() == (signature <= limit));
    kani::cover!(tail <= limit && floor <= limit && strings > limit, "alignment overflows");
    kani::cover!(strings <= limit && end > limit && (len as u128) <= limit, "string table exceeds range");
    kani::cover!(end <= limit && signature > limit, "signature padding exceeds range");
    if let Ok(result) = layout {
        let pieces = result.pieces(p);
        let expected = [
            p.rebase,
            p.bind,
            p.weak_bind,
            p.chained,
            p.export,
            p.function_starts,
            p.data_in_code,
            p.symtab,
            p.indirect,
            p.strtab,
        ];
        let mut at = start as usize;
        for i in 0..10 {
            assert_eq!(pieces[i].0, if i == 9 { strings as usize } else { at });
            assert!(std::ptr::eq(pieces[i].1, expected[i]));
            at += expected[i].len();
        }
        assert_eq!(result.function_starts_size as usize, p.function_starts.len());
        assert_eq!(u128::from(result.symtab), sym);
        assert_eq!(u128::from(result.indirect), indirect);
        assert!(u128::from(result.strtab) == strings);
        assert_eq!(result.strtab_size as usize, len);
        assert_eq!(u128::from(result.code_signature), signature);
        // One SuperBlob index, one CodeDirectory, "a.out" with NUL,
        // and a 32-byte digest per 4 KiB page preceding the signature.
        let size = if signed { 12 + 8 + 88 + 6 + 32 * signature.div_ceil(4096) } else { 0 };
        assert_eq!(u128::from(result.code_signature_size), size);
        assert_eq!(u128::from(result.file_end), signature + size);
        assert_eq!(u128::from(result.linkedit_size), signature + size - u128::from(start));
        kani::cover!(reserved == 0 && indirect % 8 == 0 && p.indirect.len() == 4 && len > 0, "odd indirect count");
        kani::cover!(tail < floor && strings > floor && end < signature, "both alignments after reservation");
        kani::cover!(tail == floor && strings == floor && !signed && len > 0, "no padding needed");
        kani::cover!(signature + size > limit, "signature extends beyond 4 GiB");
    }
}
