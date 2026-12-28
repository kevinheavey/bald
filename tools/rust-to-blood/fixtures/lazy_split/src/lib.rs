//! Closures run as often as in Rust: a `split` only as far as its pieces are asked for.

fn count(kind: u8) -> (Vec<String>, u32) {
    let mut calls = 0;
    let s = "a,b,,c,d,";
    let v = match kind {
        0 => s
            .split(|c: char| {
                calls += 1;
                c == ','
            })
            .map(str::to_owned)
            .collect(),
        1 => s
            .splitn(3, |c: char| {
                calls += 1;
                c == ','
            })
            .map(str::to_owned)
            .collect(),
        2 => s
            .split(|c: char| {
                calls += 1;
                c == ','
            })
            .take(2)
            .map(str::to_owned)
            .collect(),
        3 => s
            .splitn(0, |c: char| {
                calls += 1;
                c == ','
            })
            .map(str::to_owned)
            .collect(),
        4 => s
            .splitn(1, |c: char| {
                calls += 1;
                c == ','
            })
            .map(str::to_owned)
            .collect(),
        5 => ""
            .split(|c: char| {
                calls += 1;
                c == ','
            })
            .map(str::to_owned)
            .collect(),
        _ => vec![
            s.starts_with(|c: char| {
                calls += 1;
                c == ','
            })
            .to_string(),
        ],
    };
    (v, calls)
}
#[test]
fn counts() {
    let o = |v: &[&str]| v.iter().map(|s| s.to_string()).collect::<Vec<_>>();
    assert_eq!(count(0), (o(&["a", "b", "", "c", "d", ""]), 9));
    assert_eq!(count(1), (o(&["a", "b", ",c,d,"]), 4));
    assert_eq!(count(2), (o(&["a", "b"]), 4));
    assert_eq!(count(3), (o(&[]), 0));
    assert_eq!(count(4), (o(&["a,b,,c,d,"]), 0));
    assert_eq!(count(5), (o(&[""]), 0));
    assert_eq!(count(6), (o(&["false"]), 1));
}
#[test]
fn next_by_hand() {
    let mut calls = 0;
    let mut it = "é b".split(|c: char| {
        calls += 1;
        c == ' '
    });
    assert_eq!(it.next(), Some("é"));
    assert_eq!(it.next(), Some("b"));
    assert_eq!(it.next(), None);
    assert_eq!(it.next(), None);
    let _ = it;
    assert_eq!(calls, 3);
}
#[test]
fn slices() {
    let mut calls = 0;
    let first = [1u8, 0, 2, 0, 3]
        .split(|&x| {
            calls += 1;
            x == 0
        })
        .next();
    assert_eq!(first, Some(&[1u8][..]));
    assert_eq!(calls, 2);
    let all: Vec<usize> = [1u8, 0, 2, 2, 0].split(|&x| x == 0).map(|p| p.len()).collect();
    assert_eq!(all, [1, 2, 0]);
}

#[test]
fn a_search_runs_once() {
    let mut calls = 0;
    let mut find = |wanted: u8| {
        [1u8, 2, 3]
            .iter()
            .find(|&&x| {
                calls += 1;
                x == wanted
            })
            .is_some()
    };
    assert!(find(2) && !find(9));
    assert_eq!(calls, 5);
}
