//! Structs with an `Option<&mut T>` in a field.

pub struct Tables<'a> {
    pub names: &'a [u32],
    pub text: &'a mut Vec<u8>,
    pub hashes: Option<&'a mut Vec<u32>>,
    pub count: Option<&'a mut u32>,
}

/// Moved into a variable, and lent in a loop.
pub fn build(tables: Tables<'_>, more: u32) -> usize {
    let mut hashes = tables.hashes;
    let count = tables.count;
    for &name in tables.names {
        tables.text.push(name as u8);
        if let Some(hashes) = &mut hashes {
            hashes.push(name * more);
        }
    }
    if let Some(count) = count {
        *count += more;
    }
    tables.text.len()
}

/// Lent, and used in place.
pub fn adds(tables: &mut Tables<'_>, n: u32) -> bool {
    if let Some(hashes) = &mut tables.hashes {
        hashes.push(n);
    }
    if let Some(count) = tables.count.as_deref_mut() {
        *count += 1;
    }
    tables.hashes.is_some()
}

pub fn both(tables: &mut Tables<'_>) -> (bool, bool) {
    (adds(tables, 1), adds(tables, 2))
}

/// A field gets another value.
pub fn stops(mut tables: Tables<'_>) -> usize {
    tables.hashes = None;
    build(tables, 1)
}

/// One of two.
pub fn picks<'a>(first: bool, text: &'a mut Vec<u8>, a: &'a mut Vec<u32>, b: &'a mut Vec<u32>) -> usize {
    let hashes = if first { Some(a) } else { Some(b) };
    build(Tables { names: &[1], text, hashes, count: None }, 1)
}

pub struct Request<'a> {
    pub names: &'a [u32],
    pub text: &'a mut Vec<u8>,
    pub hashes: Option<&'a mut Vec<u32>>,
    pub base: &'a mut u64,
    pub limit: &'a mut Option<u64>,
    pub list: Vec<u32>,
}

/// All fields at once.
pub fn taken_apart(request: Request<'_>) -> u64 {
    let Request { names, text, hashes, base, limit, mut list } = request;
    for &name in names {
        text.push(name as u8);
        *base += u64::from(name);
    }
    list.push(4);
    if let Some(hashes) = hashes {
        hashes.append(&mut list);
    }
    if let Some(limit) = limit {
        *limit -= 1;
    }
    *limit = limit.map(|n| n + 5);
    list.len() as u64 + *base
}

/// In the parameter, and lent.
pub fn apart(Request { base, text: words, .. }: Request<'_>, more: &mut Request<'_>) -> u64 {
    *base += 1;
    words.clear();
    let Request { base: other, text, list, .. } = more;
    **other += 2;
    text.push(7);
    list.push(1);
    *base + **other
}

/// A reference to the reference.
pub fn by_reference(request: &mut Request<'_>) {
    let Request { hashes, .. } = request;
    if let Some(hashes) = hashes {
        hashes.push(3);
    }
}

#[test]
fn builds() {
    let (mut text, mut hashes, mut count) = (Vec::new(), vec![9], 7);
    let tables = Tables { names: &[1, 2], text: &mut text, hashes: Some(&mut hashes), count: Some(&mut count) };
    assert_eq!(build(tables, 3), 2);
    assert_eq!((hashes, count), (vec![9, 3, 6], 10));
}

#[test]
fn builds_with_none() {
    let (mut text, mut count) = (vec![8], 7);
    assert_eq!(build(Tables { names: &[1], text: &mut text, hashes: None, count: Some(&mut count) }, 3), 2);
    assert_eq!(build(Tables { names: &[1], text: &mut text, hashes: None, count: None }, 3), 3);
    assert_eq!((text, count), (vec![8, 1, 1], 10));
}

#[test]
fn lends() {
    let (mut text, mut hashes, mut count) = (Vec::new(), vec![9], 7);
    let mut tables = Tables { names: &[], text: &mut text, hashes: Some(&mut hashes), count: None };
    assert_eq!(both(&mut tables), (true, true));
    assert_eq!(hashes, [9, 1, 2]);
    let mut tables = Tables { names: &[], text: &mut text, hashes: None, count: Some(&mut count) };
    assert_eq!(both(&mut tables), (false, false));
    assert_eq!(count, 9);
}

#[test]
fn stopped() {
    let (mut text, mut hashes) = (Vec::new(), vec![9]);
    assert_eq!(stops(Tables { names: &[5], text: &mut text, hashes: Some(&mut hashes), count: None }), 1);
    assert_eq!(hashes, [9]);
}

#[test]
fn picked() {
    let (mut text, mut a, mut b) = (Vec::new(), vec![], vec![]);
    assert_eq!(picks(false, &mut text, &mut a, &mut b), 1);
    assert_eq!((a, b), (vec![], vec![1]));
}

#[test]
fn takes_apart() {
    let (mut text, mut hashes, mut base, mut limit) = (vec![], vec![1], 5, Some(8));
    let request = Request {
        names: &[1, 2],
        text: &mut text,
        hashes: Some(&mut hashes),
        base: &mut base,
        limit: &mut limit,
        list: vec![3],
    };
    assert_eq!(taken_apart(request), 8);
    assert_eq!((text, hashes, base, limit), (vec![1, 2], vec![1, 3, 4], 8, Some(12)));
}

#[test]
fn in_parameters() {
    let (mut text, mut base, mut limit) = (vec![9], 5, None);
    let request =
        Request { names: &[], text: &mut text, hashes: None, base: &mut base, limit: &mut limit, list: vec![] };
    let (mut text2, mut base2, mut limit2) = (vec![9], 50, None);
    let mut more =
        Request { names: &[], text: &mut text2, hashes: None, base: &mut base2, limit: &mut limit2, list: vec![] };
    assert_eq!(apart(request, &mut more), 58);
    assert_eq!(more.list, [1]);
    assert_eq!((text, text2, base, base2), (vec![], vec![9, 7], 6, 52));
}

#[test]
fn by_references() {
    let (mut text, mut base, mut limit, mut hashes) = (vec![9], 5, None, vec![]);
    let hashes = Some(&mut hashes);
    let mut request = Request { names: &[], text: &mut text, hashes, base: &mut base, limit: &mut limit, list: vec![] };
    by_reference(&mut request);
    assert!(request.hashes.is_some_and(|h| h.len() == 1));
}
