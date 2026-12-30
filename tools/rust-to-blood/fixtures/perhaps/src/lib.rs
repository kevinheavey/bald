//! `Option<&mut T>` as a parameter.
use std::collections::HashMap;

fn note(text: Option<&mut Vec<u8>>, byte: u8) -> bool {
    if let Some(text) = text {
        text.push(byte);
        return true;
    }
    false
}

fn read(bytes: &[u8], mut text: Option<&mut Vec<u8>>, mut seen: Option<&mut HashMap<u8, u32>>) -> Result<u32, String> {
    let mut sum = 0;
    for &byte in bytes {
        if let Some(text) = text.as_deref_mut() {
            text.push(byte);
        }
        if let Some(seen) = &mut seen {
            *seen.entry(byte).or_insert(0) += 1;
        }
        if byte == 0 {
            return Err(format!("zero after {sum}"));
        }
        sum += u32::from(byte);
    }
    if text.is_some() {
        sum += 1000;
    }
    match text {
        Some(text) if text.len() > 2 => {
            text.clear();
            note(Some(text), 9);
        }
        Some(text) => text.reverse(),
        None => sum += 1,
    }
    Ok(sum)
}

fn passes(bytes: &[u8], mut text: Option<&mut Vec<u8>>) -> usize {
    note(text.as_deref_mut(), 1);
    let done = bytes.iter().filter(|&&b| b > 1).count();
    if done > 0 && read(bytes, text.as_deref_mut(), None).is_err() {
        note(text, 77);
    }
    done
}

fn generic<T: Copy>(slot: Option<&mut Option<T>>, value: T) {
    if let Some(slot) = slot {
        *slot = Some(value);
    }
}

fn else_left(count: Option<&mut u32>) -> u32 {
    let Some(count) = count else { return 7 };
    *count += 1;
    *count
}

#[test]
fn given_and_not() {
    let (mut text, mut seen) = (vec![], HashMap::new());
    assert_eq!(read(&[1, 2], Some(&mut text), Some(&mut seen)), Ok(1003));
    assert_eq!((&text[..], seen.get(&1), seen.len()), (&[2, 1][..], Some(&1), 2));
    assert_eq!(read(&[1, 2], None, Some(&mut seen)), Ok(4));
    assert_eq!(seen.get(&2), Some(&2));
    assert_eq!(read(&[3], Some(&mut text), None), Ok(1003));
    assert_eq!(text, [9]);
    assert_eq!(read(&[3, 0, 4], Some(&mut text), None), Err("zero after 3".into()));
    assert_eq!(text, [9, 3, 0]);
}

#[test]
fn passed_on() {
    let mut lists = [vec![], vec![5]];
    assert_eq!((passes(&[2, 0], Some(&mut lists[1])), passes(&[2], None), passes(&[], Some(&mut lists[0]))), (1, 1, 0));
    assert_eq!(lists, [vec![1], vec![5, 1, 2, 0, 77]]);
    assert!(!note(None, 1));
}

#[test]
fn other_types() {
    let (mut slot, mut count) = (Some(1), 4);
    generic(None, 2);
    generic(Some(&mut slot), 3u8);
    assert_eq!((slot, else_left(None), else_left(Some(&mut count)), count), (Some(3), 7, 5, 5));
    let on = count > 3;
    assert_eq!((else_left(on.then_some(&mut count)), else_left((!on).then_some(&mut count)), count), (6, 7, 6));
}

fn all(bytes: impl Iterator<Item = u8>, mut text: Option<&mut Vec<u8>>, mut last: Option<&mut Option<u8>>) -> usize {
    let mut count = 0;
    bytes.for_each(|b| {
        if let Some(text) = text.as_deref_mut() {
            text.push(b);
        }
        if let Some(Some(last)) = last.as_deref_mut() {
            *last += b;
        }
        count += 1;
    });
    if let Some(text) = text
        && let Some(last) = last
    {
        text.push(last.take().unwrap_or(0));
    }
    count
}

#[test]
fn written_out() {
    let (mut texts, mut last) = ([vec![], vec![]], Some(1));
    let mut at = 0;
    while at < 2 {
        let text = Some(&mut texts[at]);
        at += 1;
        assert_eq!(all((0..3).map(|n| n + at as u8), text, Some(&mut last)), 3);
    }
    assert_eq!((texts, last), ([vec![1, 2, 3, 7], vec![2, 3, 4, 0]], None));
    assert_eq!(all([1].into_iter(), None, Some(&mut last)), 1);
    assert_eq!(all([1].into_iter(), None, None), 1);
}

fn fitted(list: Option<&mut Vec<i32>>, size: usize) -> usize {
    let list = list.filter(|list| !list.is_empty() && list[0] > 0);
    if let Some(list) = list {
        list.resize(size, 0);
        return list.len();
    }
    0
}

#[test]
fn filtered() {
    let (mut a, mut b) = (vec![1], vec![]);
    assert_eq!((fitted(Some(&mut a), 3), fitted(Some(&mut b), 3), fitted(None, 3)), (3, 0, 0));
    assert_eq!((fitted(Some(&mut vec![-1]), 2), a, b), (0, vec![1, 0, 0], vec![]));
}
