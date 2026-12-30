//! Enums with a variant that has `&mut` fields.

#[derive(Clone, Copy, PartialEq, Debug)]
enum Order {
    Given,
    Sorted,
}

/// What a walk sets, if it reads such lines at all.
enum Heads<'s, 'a> {
    Read { most: Option<&'s usize>, named: bool, index: &'s mut Vec<(&'a [u8], u64)>, seen: &'s mut bool, order: &'s mut Order },
    Refuse,
}

fn entries(line: &[u8]) -> usize {
    line.len() / 2
}

fn add<'a>((most, named): (Option<&usize>, bool), line: &'a [u8], index: &mut Vec<(&'a [u8], u64)>) -> Result<(), String> {
    for pair in line.chunks_exact(2).take(most.copied().unwrap_or(usize::MAX)) {
        if pair[0] == b'!' {
            return Err(format!("a bad pair after {}", index.len()));
        }
        index.push((if named { &pair[..1] } else { &[] }, u64::from(pair[1])));
    }
    Ok(())
}

fn walk<'a, const LEADING: bool>(
    data: &'a [u8],
    mut at: usize,
    last: &mut &'a [u8],
    heads: &mut Heads<'_, 'a>,
) -> Result<Option<Vec<usize>>, String> {
    let mut found = Vec::new();
    while at < data.len() {
        let end = data[at..].iter().position(|&b| b == b'\n').map_or(data.len(), |n| at + n);
        let line = &data[at..end];
        let head = line.first() == Some(&b'/');
        if LEADING && !head {
            break;
        }
        if head {
            let Heads::Read { most, named, index, seen, order } = heads else { return Ok(None) };
            if **seen && line.len() == 1 {
                **order = Order::Sorted;
            }
            if !**seen {
                add((*most, *named), &line[1..], index)?;
            }
            **seen = true;
            *last = line;
        } else {
            found.push(entries(line));
        }
        at = end + 1;
    }
    Ok(Some(found))
}

fn highest(heads: &Heads<'_, '_>) -> Option<u64> {
    let Heads::Read { index, .. } = heads else { return None };
    index.iter().map(|&(_, n)| n).max()
}

fn read<const NAMES: bool>(data: &[u8], most: Option<&usize>) -> Result<(Vec<(Vec<u8>, u64)>, Order, Vec<usize>, Option<u64>), String> {
    let mut index = Vec::new();
    let mut seen = false;
    let mut order = Order::Given;
    let mut last = &[][..];
    let mut heads = Heads::Read { most, named: NAMES, index: &mut index, seen: &mut seen, order: &mut order };
    let mut all = walk::<true>(data, 0, &mut last, &mut heads)?.expect("it reads them");
    let start = last.len();
    let high = highest(&heads);
    let rest = match walk::<false>(data, data.len().min(start * 2), &mut last, &mut Heads::Refuse)? {
        Some(rest) if start > 100 => rest,
        _ => walk::<false>(data, 0, &mut last, &mut heads)?.expect("it reads them"),
    };
    all.extend(rest);
    Ok((index.into_iter().map(|(n, at)| (n.to_vec(), at)).collect(), order, all, high))
}

#[test]
fn read_and_refused() {
    let (index, order, all, high) = read::<true>(b"/a1b2\n/\nabcd\nxy\n", None).unwrap();
    assert_eq!(index, [(b"a".to_vec(), 49), (b"b".to_vec(), 50)]);
    assert_eq!((order, all, high), (Order::Sorted, vec![2, 1], Some(50)));
    let (index, order, all, high) = read::<false>(b"/a1b2", Some(&1)).unwrap();
    assert_eq!((index, order, all, high), (vec![(Vec::new(), 49)], Order::Given, vec![], Some(49)));
    let (index, order, all, high) = read::<true>(b"abc", None).unwrap();
    assert_eq!((index, order, all, high), (vec![], Order::Given, vec![1], None));
    assert_eq!(read::<true>(b"/a1!2", None).unwrap_err(), "a bad pair after 1");
}

#[test]
fn only_refused() {
    let mut last = &b"kept"[..];
    assert_eq!(walk::<false>(b"ab\n/ab", 0, &mut last, &mut Heads::Refuse), Ok(None));
    assert_eq!(walk::<false>(b"ab\ncd", 0, &mut last, &mut Heads::Refuse), Ok(Some(vec![1, 1])));
    assert_eq!((last, highest(&Heads::Refuse)), (&b"kept"[..], None));
}

/// Which variant it is can't be known here, so nor can the places.
#[test]
fn chosen() {
    let (mut index, mut seen, mut order) = (Vec::new(), false, Order::Given);
    let heads = if entries(b"abcd") == 2 {
        Heads::Read { most: None, named: true, index: &mut index, seen: &mut seen, order: &mut order }
    } else {
        Heads::Refuse
    };
    assert_eq!(highest(&heads), None);
}
