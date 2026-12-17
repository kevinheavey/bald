#[kani::proof]
#[kani::unwind(6)]
fn only_a_complete_candidate_read_is_published() {
    use rustix::io::Errno;
    let events = kani::any::<[u8; 3]>().map(|n| n % 6);
    let bytes = kani::any::<[u8; 3]>();
    let expected = usize::from(kani::any::<u8>() & 3);
    let mut attempted = 0;
    let mut read = 0;
    // Model a read into spare capacity. Each success appends exactly the
    // returned prefix. An error must leave the previous prefix untouched.
    let result = super::read_candidate::read_with(expected, |data| {
        assert!(data.len() == read);
        assert!(data.capacity() >= expected);
        let event = events.get(attempted).copied().unwrap_or(0);
        attempted += 1;
        match event {
            4 => Err(Errno::INTR),
            5 => Err(Errno::IO),
            n => {
                let count = usize::from(n).min(expected - read);
                data.extend_from_slice(&bytes[read..read + count]);
                read += count;
                Ok(count)
            }
        }
    });
    let mut delivered = 0;
    let mut calls = 0;
    for event in events.into_iter().chain([0]) {
        if delivered >= expected {
            break;
        }
        calls += 1;
        match event {
            0 | 5 => break,
            4 => {}
            n => delivered += usize::from(n),
        }
    }
    assert!(attempted == calls);
    assert!(result.is_some() == (delivered >= expected));
    if let Some(data) = result {
        assert!(data.len() == expected);
        for i in 0..expected {
            assert!(data[i] == bytes[i]);
        }
    }
    kani::cover!(expected == 3 && events == [1, 1, 1], "three short reads");
    kani::cover!(expected == 3 && events == [1, 4, 2], "retry after a partial read");
    kani::cover!(expected == 2 && events == [1, 0, 1], "EOF leaves a short prefix");
    kani::cover!(expected == 2 && events == [1, 5, 1], "permanent error stops before final byte");
    kani::cover!(expected == 0 && calls == 0, "zero length");
}
