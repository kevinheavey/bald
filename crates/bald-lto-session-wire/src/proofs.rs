// For a complete request, the worker must consume every frame even if
// the plugin fails. A transport error is a separate failure mode.
#[kani::proof]
#[kani::unwind(6)]
fn drain_after_first_claim_error() {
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
    let result = super::drain_batch(frames, |(index, flag)| {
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
