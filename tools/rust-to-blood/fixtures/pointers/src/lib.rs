//! Function pointers in variables where a closure is wanted, and closures in the fields of generic structs.
#[derive(Clone, Debug, PartialEq)]
pub struct Library {
    header: Vec<(usize, u8)>,
    flags: u32,
}
fn changes(edit: impl FnOnce(&mut Library)) -> Library {
    let mut after = Library { header: vec![(1, 2)], flags: 7 };
    edit(&mut after);
    after
}
type Edit = (&'static str, fn(&mut Library));
#[test]
fn a_table_of_edits() {
    let edits: &[Edit] = &[("header", |l| l.header.push((5, 6))), ("flags", |l| l.flags = 1), ("none", |_| {})];
    let mut seen = Vec::new();
    for &(what, edit) in edits {
        let after = changes(edit);
        seen.push((what, after.header.len(), after.flags));
    }
    for (what, edit) in edits {
        assert_eq!(changes(edit) == changes(|_| {}), *what == "none", "{what}");
    }
    assert_eq!(seen, [("header", 2, 7), ("flags", 1, 1), ("none", 1, 7)]);
}
fn swap<const N: usize>(bytes: &mut [u8]) {
    for word in bytes.as_chunks_mut::<N>().0 {
        word.reverse();
    }
}
pub fn swap_words(bytes: &mut [u8], width: usize, parts: bool) {
    let run = match width {
        2 => swap::<2>,
        4 => swap::<4>,
        _ => return,
    };
    if parts {
        bytes.chunks_mut(4).for_each(run);
    } else {
        run(bytes);
    }
}
#[test]
fn chosen_by_width() {
    for parts in [false, true] {
        for (width, want) in
            [(2, [2, 1, 4, 3, 6, 5, 8, 7]), (4, [4, 3, 2, 1, 8, 7, 6, 5]), (3, [1, 2, 3, 4, 5, 6, 7, 8])]
        {
            let mut bytes = [1, 2, 3, 4, 5, 6, 7, 8];
            swap_words(&mut bytes, width, parts);
            assert_eq!(bytes, want);
        }
    }
}
fn odd(x: u32) -> bool {
    x % 2 == 1
}
#[test]
fn a_pointer_that_changes() {
    let mut test: fn(u32) -> bool = odd;
    let one = [1u32, 2, 3].iter().copied().filter(|&x| test(x)).count();
    let mapped: Vec<bool> = [1u32, 2].into_iter().map(test).collect();
    test = |x| x > 9;
    let then: Vec<bool> = [1u32, 10].into_iter().map(test).collect();
    assert_eq!((one, mapped, then), (2, vec![true, false], vec![false, true]));
}
struct Scan<'a, F, const DOUBLE: bool = false> {
    bytes: &'a [u8],
    at: usize,
    emit: F,
}
impl<F: FnMut(usize, u32) -> Result<(), String>, const DOUBLE: bool> Scan<'_, F, DOUBLE> {
    fn one(&mut self) -> Result<(), String> {
        let start = self.at;
        self.at += 1;
        let value = self.bytes[start] as u32;
        (self.emit)(start, if DOUBLE { value * 2 } else { value })
    }
    fn all(&mut self) -> Result<(), String> {
        while self.at < self.bytes.len() {
            self.one()?;
        }
        Ok(())
    }
}
fn through<F: FnMut(usize, u32) -> Result<(), String>, const DOUBLE: bool>(
    s: &mut Scan<'_, F, DOUBLE>,
) -> Result<usize, String> {
    s.one()?;
    s.all()?;
    Ok(s.at)
}
pub fn scan(bytes: &[u8], emit: impl FnMut(usize, u32) -> Result<(), String>) -> Result<usize, String> {
    let mut s = Scan::<_> { bytes, at: 0, emit };
    through(&mut s)
}
pub fn skip(bytes: &[u8]) -> Result<usize, String> {
    let mut s = Scan::<_, true> { bytes, at: 0, emit: |_, _| Ok(()) };
    through(&mut s)?;
    Ok(s.at)
}
#[test]
fn a_scan() {
    let mut seen = Vec::new();
    assert_eq!(
        scan(&[3, 4, 5], |at, value| {
            seen.push((at, value));
            Ok(())
        }),
        Ok(3)
    );
    assert_eq!(seen, [(0, 3), (1, 4), (2, 5)]);
    let mut sum = 0;
    let stopped = scan(&[3, 4, 5], |_, value| {
        sum += value;
        if sum > 5 { Err(format!("at {value}")) } else { Ok(()) }
    });
    assert_eq!((stopped, sum), (Err("at 4".into()), 7));
    assert_eq!(skip(&[1, 2]), Ok(2));
}
#[test]
fn doubled() {
    let mut last = 0;
    let mut s = Scan::<_, true> {
        bytes: &[4, 6],
        at: 1,
        emit: |_, value| {
            last = value;
            Ok(())
        },
    };
    s.all().unwrap();
    assert_eq!(last, 12);
}

fn body(kind: u32, bytes: &[u8]) -> (u32, Vec<u8>) {
    (kind, bytes.to_vec())
}

#[test]
fn an_array_in_a_function_value() {
    let adds: &[fn(&mut Vec<(u32, Vec<u8>)>)] = &[|all| all.push(body(4, &[0; 25])), |all| all.clear()];
    let mut all = Vec::new();
    adds[0](&mut all);
    assert_eq!((all.len(), all[0].0, all[0].1.len()), (1, 4, 25));
    adds[1](&mut all);
    assert!(all.is_empty());
}
