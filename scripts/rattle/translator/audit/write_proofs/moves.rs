// Non-Copy identities. The runtime driver separately checks destruction.
struct Token(u8);

fn part(base: u8, length: usize) -> Vec<Token> {
    let mut data = vec![Token(base), Token(base + 1), Token(base + 2)];
    data.truncate(length);
    data
}

#[kani::proof]
#[kani::unwind(6)]
fn split_and_move() {
    let (a, b, c) = (small(), small(), small());
    let mut parts = [part(0, a), part(3, b), part(6, c)];
    let total: usize = parts.iter().map(Vec::len).sum();
    // Select enough reserve to cover the whole symbolic domain. This
    // leaves the output layout constant, including in the empty case.
    let capacity = 9;
    let mut out: Vec<Token> = Vec::with_capacity(total.max(capacity));
    let base = out.as_ptr();
    let mut slots = split_parts(&mut out.spare_capacity_mut()[..total], parts.iter().map(Vec::len));
    assert_eq!(slots.len(), 3);
    let starts = [0, a, a + b];
    for i in 0..3 {
        assert_eq!(slots[i].len(), parts[i].len(), "matching lengths");
        assert_eq!(slots[i].as_ptr().cast::<Token>(), unsafe { base.add(starts[i]) }, "matching offsets");
    }
    // Every permutation of whole disjoint jobs. Take their views
    // and tokens once. The production move helper receives both.
    let order = match kani::any::<u8>() % 6 {
        0 => [0, 1, 2],
        1 => [1, 2, 0],
        2 => [2, 0, 1],
        3 => [1, 0, 2],
        4 => [0, 2, 1],
        _ => [2, 1, 0],
    };
    for i in order {
        move_part(std::mem::take(&mut slots[i]), std::mem::take(&mut parts[i]));
    }
    // SAFETY: ranges above are exhaustive. Wrong write counts must
    // fail the initialization checks or the independent identity check.
    unsafe { out.set_len(total) };
    assert!(out.capacity() >= capacity);
    assert_eq!(out.as_ptr(), base);
    assert_eq!(out.len(), a + b + c);
    for i in 0..3 {
        if i < a {
            assert_eq!(out[i].0 as usize, i, "left token");
        }
        if i < b {
            assert_eq!(out[a + i].0 as usize, 3 + i, "middle token");
        }
        if i < c {
            assert_eq!(out[a + b + i].0 as usize, 6 + i, "right token");
        }
    }
    kani::cover!(a == 0 && b == 0 && c == 0, "all empty");
    kani::cover!(a == 3 && b == 3 && c == 3, "nine tokens");
    kani::cover!(
        a == 2 && b == 0 && c == 3 && order[0] == 2 && order[1] == 1 && order[2] == 0,
        "middle empty in reverse"
    );
}

#[kani::proof]
#[kani::unwind(4)]
fn append_pieces() {
    let (a, b, c) = (small(), small(), small());
    let left = [1u8, 2, 3];
    let middle = [4u8, 5, 6];
    let right = [7u8, 8, 9];
    let views = [&left[..a], &middle[..b], &right[..c]];
    // Enough space, so a successful reserve must reuse the allocation.
    let mut data = Vec::with_capacity(11);
    data.push(70u8);
    data.push(71);
    let base = data.as_ptr();
    let checked = append_branch(&mut data, IntoIterator::into_iter(views));
    let expected = usize::from(a != 0) + usize::from(b != 0) + usize::from(c != 0);
    assert_eq!(checked, expected == APPEND_JOBS, "number of nonempty runs");
    if !checked {
        return;
    }
    assert_eq!(data.len(), 2 + a + b + c, "published length");
    assert_eq!(data.as_ptr(), base, "buffer reused");
    assert_eq!(data[0], 70, "prefix");
    assert_eq!(data[1], 71, "prefix");
    let mut i = 2;
    for run in views {
        for &byte in run {
            assert_eq!(data[i], byte, "appended sequence");
            i += 1;
        }
    }
    assert_eq!(data.len(), i, "published length");
    kani::cover!(
        match APPEND_JOBS {
            0 => i == 2,
            1 => a == 0 && b == 3 && c == 0,
            2 => a == 3 && b == 0 && c == 3,
            _ => i == 11,
        },
        "full selected runs"
    );
}
