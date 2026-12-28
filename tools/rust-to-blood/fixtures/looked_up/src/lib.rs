//! `&mut` into what a lookup finds: nothing is copied, and nothing is read when there is nothing.
#[test]
fn last() {
    let mut stack = vec![(1usize, 0usize)];
    let mut seen = Vec::new();
    while let Some((index, next)) = stack.last_mut() {
        let index = *index;
        if *next < 2 {
            *next += 1;
            seen.push((index, *next));
            if index < 3 {
                stack.push((index + 1, 0));
            }
            continue;
        }
        stack.pop();
    }
    assert_eq!(seen.len(), 14);
}
#[test]
fn arrays() {
    let mut rows = vec![[1u8, 2], [3, 4]];
    if let Some([a, b]) = rows.last_mut() {
        *a += *b;
        *b = 0;
    }
    if let Some([a, _]) = rows.first_mut() {
        *a = 9;
    }
    let n = 1;
    if let Some([_, b]) = rows.get_mut(n - 1) {
        *b = 8;
    }
    let [x, y] = &mut rows[n];
    *x -= 3;
    *y += *x + 3;
    assert_eq!(rows, [[9, 8], [4, 7]]);
}
#[test]
fn empty() {
    let mut calls = vec![(1u8, 0u8)];
    let mut met = 0;
    while let Some(&mut (node, ref mut next)) = calls.last_mut() {
        met += node;
        if *next == 1 {
            calls.pop();
            continue;
        }
        *next += 1;
        if node < 4 {
            calls.push((node + 1, 0));
        }
    }
    assert_eq!(met, 20);
    if let Some(&mut (node, ref mut next)) = calls.last_mut()
        && node > 2
    {
        *next = 5;
    }
    assert_eq!(met, 20);
    let mut none: Vec<(u8, u8)> = vec![];
    if let Some((a, _)) = none.last_mut() {
        *a = 1;
    }
    if let Some(&mut (a, b)) = none.last_mut() {
        panic!("{a}{b}");
    }
    none.push((5, 6));
    if let Some((a, _)) = none.last_mut() {
        *a += 1;
    }
    let mut lists: Vec<[u8; 2]> = vec![];
    if let Some([a, _]) = lists.last_mut() {
        *a = 1;
    }
    assert_eq!((none, lists.len()), (vec![(6, 6)], 0));
}
fn bump(list: &mut [(u8, u8)]) -> bool {
    let Some((a, b)) = list.last_mut() else { return false };
    *a += 1;
    *b += *a;
    true
}
#[test]
fn elses() {
    let mut list = vec![(1, 2), (3, 4)];
    assert!(bump(&mut list) && !bump(&mut []));
    let (a, b) = &mut list[0];
    std::mem::swap(a, b);
    let i = 1;
    let (a, _) = &mut list[i - 1];
    *a += 10;
    for (a, b) in list.iter_mut() {
        *a += *b;
    }
    assert_eq!(list, [(13, 1), (12, 8)]);
}
