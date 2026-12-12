/// The names of the `NAME ;` pairs filling `b[start..end]`, as spans of `b`,
/// written to `out`, one per semicolon. On `false`, `out` holds nothing.
fn names(
    b: &[u8],
    (start, end): (usize, usize),
    lld: bool,
    segment: &Arc<Segment>,
    out: &mut [MaybeUninit<Pattern>],
) -> bool {
    let mut written = 0;
    let mut at = skip(b, start);
    let complete = loop {
        if at >= end {
            break written == out.len();
        }
        let Some(semi) = memchr::memchr(b';', &b[at..end]) else { break false };
        let mut stop = at + semi;
        while stop > at && space(b[stop - 1]) {
            stop -= 1;
        }
        let name = &b[at..stop];
        // GNU skips a leading digit as an invalid character.
        if name.first().is_none_or(u8::is_ascii_digit)
            || !(mangled(name) || name.iter().all(|&byte| name_byte(byte)) && Pattern::owned_is_exact(name, lld))
            || written == out.len()
        {
            break false;
        }
        // SAFETY: name bytes are ASCII.
        out[written].write(Pattern::Exact(unsafe { Name::from_utf8_unchecked(Text::shared(segment, at, name.len())) }));
        written += 1;
        at = skip(b, at + semi + 1);
    };
    if !complete {
        // SAFETY: the first `written` slots were written above.
        out[..written].iter_mut().for_each(|slot| unsafe { slot.assume_init_drop() });
    }
    complete
}

/// The global and local patterns of the export list `b` spells, if it has
/// exactly that shape.
///
/// # Safety
///
/// `b` must stay valid and unchanged while `keep` is alive.
pub unsafe fn parse(b: &[u8], keep: &Arc<dyn Send + Sync>, lld: bool) -> Option<(Globals, Vec<Pattern>)> {
    let mut start = expect(b, 0, b"{")?;
    start = expect(b, start, b"global")?;
    start = expect(b, start, b":")?;
    // The tail, read backwards: `}` `;` and, optionally, `local: *;` before them.
    let back = |end: &mut usize, token: &[u8]| {
        *end = start + b[start..*end].iter().rposition(|&byte| !space(byte)).map_or(0, |last| last + 1);
        let found = b[start..*end].ends_with(token);
        found.then(|| *end -= token.len())
    };
    let mut end = b.len();
    back(&mut end, b";")?;
    back(&mut end, b"}")?;
    let body_end = end;
    let local_any = [&b";"[..], b"*", b":", b"local"].iter().all(|token| back(&mut end, token).is_some())
        && (end == start || space(b[end - 1]));
    let end = if local_any { end } else { body_end };
    // `::` is two colons in GNU's grammar: no label may be followed by one.
    if b.get(start) == Some(&b':') {
        return None;
    }
    let parts = bald_execution::parallelism().min(16).min((end - start) / RUN).max(1);
    // Cut after a semicolon near each even share: never inside a pair.
    let mut cuts = vec![start];
    for part in 1..parts {
        let at = start + (end - start) * part / parts;
        let cut = memchr::memchr(b';', &b[at..end]).map_or(end, |semi| at + semi + 1);
        if cut > *cuts.last()? && cut < end {
            cuts.push(cut);
        }
    }
    cuts.push(end);
    let runs: Vec<(usize, usize)> = cuts.windows(2).map(|pair| (pair[0], pair[1])).collect();
    // One pattern per semicolon: count them, then write each run in place.
    let counts = each_on_thread(runs.clone(), |(from, to)| memchr::memchr_iter(b';', &b[from..to]).count());
    let counts: Vec<usize> = counts.into_iter().collect::<Option<_>>()?;
    let total = counts.iter().sum();
    let mut globals = Globals::with_capacity(total);
    let mut spare = &mut globals.spare_capacity_mut()[..total];
    let mut slots = Vec::with_capacity(runs.len());
    for (&run, &count) in runs.iter().zip(&counts) {
        let (slot, rest) = std::mem::take(&mut spare).split_at_mut(count);
        spare = rest;
        slots.push((run, slot));
    }
    let complete = each_on_thread(slots, |(run, slot)| {
        // SAFETY: the caller keeps `b` alive with `keep`.
        let segment = unsafe { Segment::new(keep.clone(), b) };
        let complete = names(b, run, lld, &segment, slot);
        (complete, slot)
    });
    if complete.iter().all(|run| run.as_ref().is_some_and(|run| run.0)) {
        // SAFETY: every slot of the first `total` was written.
        unsafe { globals.set_len(total) };
    } else {
        for (_, slot) in complete.into_iter().flatten().filter(|run| run.0) {
            // SAFETY: a complete run wrote every one of its slots.
            slot.iter_mut().for_each(|slot| unsafe { slot.assume_init_drop() });
        }
        return None;
    }
    (!globals.is_empty()).then(|| (globals, if local_any { vec![Pattern::Any] } else { Vec::new() }))
}
