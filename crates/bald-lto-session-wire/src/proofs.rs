// For a complete request, the worker must consume every frame even if
// the plugin fails. A transport error is a separate failure mode.
#[kani::proof]
#[kani::unwind(6)]
fn drain_after_first_claim_error() {
    check_transition();
    let len = kani::any::<usize>();
    kani::assume(len <= 4);
    let failures: [bool; 4] = kani::any();
    let used: [bool; 4] = kani::any();
    let mut read = 0;
    let mut called = 0;
    let frames = (0..len).map(|i| {
        read += 1;
        Ok((i, used[i]))
    });
    let result = super::drain_batch(Ok(()), frames, |(index, flag)| {
        assert!(index == called && flag == used[called]);
        called += 1;
        if failures[index] { Err(index) } else { Ok(()) }
    });
    let first = failures[..len].iter().position(|&failed| failed);
    assert!(read == len);
    assert!(called == first.map_or(len, |i| i + 1));
    assert!(result.err() == first);
    kani::cover!(len == 0, "empty batch");
    kani::cover!(len == 4 && first.is_none() && !used[0] && used[1], "mixed use flags");
    kani::cover!(len == 4 && first == Some(0) && failures[3], "failure with unread tail");
    kani::cover!(len == 4 && first == Some(2), "accepted prefix and ignored suffix");
    kani::cover!(len == 4 && first == Some(3), "failure on last frame");
}

// The only state carried between frames is the first callback error, if any.
// Check one step or end of input after any successfully read prefix.
fn check_transition() {
    let prior: Result<(), u64> = kani::any();
    let next: Option<Result<(usize, bool), u64>> = kani::any();
    let reply: Result<(), u64> = kani::any();
    let mut polls = 0;
    let mut calls = 0;
    let frames = std::iter::from_fn(|| {
        polls += 1;
        if polls == 1 { next } else { None }
    });
    let result = super::drain_batch(prior, frames, |frame| {
        assert!(next == Some(Ok(frame)));
        calls += 1;
        reply
    });
    let expected = match next {
        None => prior,
        Some(Err(transport)) => Err(transport),
        Some(Ok(_)) => prior.and(reply),
    };
    assert!(result == expected);
    assert!(polls == if matches!(next, Some(Ok(_))) { 2 } else { 1 });
    assert!(calls == i32::from(prior.is_ok() && matches!(next, Some(Ok(_)))));
    kani::cover!(prior.is_err() && next.is_none(), "end of rejected batch");
    kani::cover!(prior.is_err() && polls == 2, "frame drained without callback");
    kani::cover!(prior.is_err() && result != prior, "transport error supersedes callback error");
}
