//! Work that Rayon shares out. What a caller sees doesn't depend on the threads.
use rayon::prelude::*;
use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering};

pub fn squares(xs: &[u32]) -> Vec<u32> {
    xs.par_iter().map(|x| x.wrapping_mul(*x)).collect()
}

pub fn numbered(names: &[String]) -> Vec<(usize, String)> {
    names.par_iter().enumerate().map(|(i, name)| (i, format!("{name}{i}"))).collect()
}

pub fn odd_lengths(names: &[&str]) -> Vec<usize> {
    names.par_iter().map(|name| name.len()).filter(|n| n % 2 == 1).collect()
}

pub fn first_letters(names: &[&str]) -> Vec<char> {
    names.par_iter().filter_map(|name| name.chars().next()).collect()
}

/// The error of the first item in order, though all of them may run.
pub fn parsed(texts: &[&str]) -> Result<Vec<u8>, String> {
    texts.par_iter().map(|t| t.parse::<u8>().map_err(|e| format!("{t}: {e}"))).collect()
}

pub fn repeated(counts: &[usize]) -> Vec<usize> {
    counts.par_iter().enumerate().flat_map_iter(|(i, &n)| (0..n).map(move |k| i * 10 + k)).collect()
}

pub fn triangle(rows: u32) -> Vec<u32> {
    (0..rows).into_par_iter().map(|row| (0..=row).sum::<u32>()).collect()
}

pub fn from_five(end: usize, table: &HashMap<usize, u64>) -> u64 {
    (5..end).into_par_iter().map(|i| table.get(&i).copied().unwrap_or(1)).sum()
}

pub fn sums(xs: &[u16], size: usize) -> Vec<u32> {
    xs.par_chunks(size).map(|chunk| chunk.iter().map(|&x| u32::from(x)).sum()).collect()
}

pub fn steps(xs: &[u16]) -> Vec<bool> {
    xs.par_windows(2).map(|w| w[0] < w[1]).collect()
}

pub fn dot(xs: &[i64], ys: &[i64]) -> i64 {
    xs.par_iter().zip(ys.par_iter()).map(|(x, y)| x * y).sum()
}

pub fn dot_of(xs: &[i64], ys: &[i64]) -> i64 {
    xs.par_iter().zip(ys).map(|(x, y)| x * y).sum()
}

pub fn count_up(xs: &mut [u32]) {
    xs.par_iter_mut().enumerate().for_each(|(i, x)| *x += i as u32);
}

pub fn fill_rows(cells: &mut [u8], width: usize) {
    cells.par_chunks_mut(width).enumerate().for_each(|(row, cells)| {
        for (column, cell) in cells.iter_mut().enumerate() {
            if column > row {
                return;
            }
            *cell = (row * 16 + column) as u8;
        }
    });
}

pub fn add_to(xs: &mut [u32], ys: &[u32]) {
    xs.par_iter_mut().zip(ys.par_iter()).for_each(|(x, y)| {
        if *y == 0 {
            return;
        }
        *x += y;
    });
}

pub fn grown(lists: &mut Vec<Vec<u8>>) {
    lists.par_iter_mut().for_each(|list| list.push(list.len() as u8));
}

pub fn counted(xs: &[u32]) -> usize {
    let found = AtomicUsize::new(0);
    xs.par_iter().for_each(|x| {
        if x % 3 == 0 {
            found.fetch_add(1, Ordering::Relaxed);
        }
    });
    found.load(Ordering::Relaxed)
}

/// The least index among equals.
pub fn longest(names: &[&str]) -> Option<usize> {
    let lengths: Vec<usize> = names.par_iter().map(|n| n.len()).collect();
    (0..lengths.len()).into_par_iter().map(|i| (lengths[i], std::cmp::Reverse(i))).max().map(|m| m.1.0)
}

pub fn joined(xs: &[u32], names: &[&str]) -> (u32, String) {
    rayon::join(|| xs.iter().sum(), || names.concat())
}

/// Each side changes what it borrows.
pub fn both_change(left: &mut Vec<u8>, right: &mut Vec<u8>) {
    rayon::join(|| left.push(1), || right.push(2));
}

pub fn halves(xs: &[u32]) -> u32 {
    if xs.len() < 2 {
        return xs.first().copied().unwrap_or(0);
    }
    let (a, b) = xs.split_at(xs.len() / 2);
    let (a, b) = rayon::join(|| halves(a), || halves(b));
    a + b
}

pub fn scoped(slots: &mut [Option<String>]) {
    rayon::scope(|s| {
        for (i, slot) in slots.iter_mut().enumerate() {
            s.spawn(move |_| *slot = Some(format!("slot {i}")));
        }
    });
}

pub fn in_pool(threads: usize, xs: &[u32]) -> (usize, Vec<u32>) {
    let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
    pool.install(|| (rayon::current_num_threads(), xs.par_iter().map(|x| x + 1).collect()))
}

/// Blood puts the list back where it was before the pool is left.
pub fn grown_in_pool(list: &mut Option<Vec<u32>>) -> usize {
    let pool = rayon::ThreadPoolBuilder::new().num_threads(2).build().unwrap();
    pool.install(|| match list {
        Some(list) => {
            list.push(rayon::current_num_threads() as u32);
            list.len()
        }
        None => 0,
    })
}

pub struct Lengths {
    known: std::sync::OnceLock<Vec<usize>>,
}

/// Each task fills a cell of its own.
pub fn own_cells(names: &[&str]) -> Vec<usize> {
    names
        .par_iter()
        .map(|name| {
            let lengths = Lengths { known: std::sync::OnceLock::new() };
            let first = lengths.known.get_or_init(|| vec![name.len(), 1]).len();
            first + lengths.known.get().map_or(0, |known| known[0])
        })
        .collect()
}

/// The cell is one for all, so this is a loop.
pub fn one_cell(lengths: &Lengths, names: &[&str]) -> Vec<usize> {
    names.par_iter().map(|name| lengths.known.get_or_init(|| vec![7; 3]).len() + name.len()).collect()
}

pub fn cell_in_pool(lengths: &Lengths) -> usize {
    let pool = rayon::ThreadPoolBuilder::new().num_threads(2).build().unwrap();
    pool.install(|| lengths.known.get_or_init(|| vec![7; 3]).len())
}

pub struct Counted<'a>(&'a AtomicUsize, u32);

impl Drop for Counted<'_> {
    fn drop(&mut self) {
        self.0.fetch_add(1, Ordering::Relaxed);
    }
}

pub fn dropped_in_tasks(xs: &[u32]) -> (Vec<u32>, usize) {
    let dropped = AtomicUsize::new(0);
    let doubled = xs
        .par_iter()
        .map(|x| {
            let counted = Counted(&dropped, *x);
            if counted.1 == 0 {
                return 100;
            }
            counted.1 * 2
        })
        .collect();
    (doubled, dropped.load(Ordering::Relaxed))
}

pub fn dropped_in_pool(xs: &[u32]) -> (u32, usize) {
    let dropped = AtomicUsize::new(0);
    let pool = rayon::ThreadPoolBuilder::new().num_threads(2).build().unwrap();
    let sum = pool.install(|| {
        let counted = Counted(&dropped, 7);
        counted.1 + xs.len() as u32
    });
    (sum, dropped.load(Ordering::Relaxed))
}

pub fn numbers_below(text: &str) -> Result<Vec<u32>, std::num::ParseIntError> {
    Ok((0..text.parse::<u32>()?).into_par_iter().map(|x| x * 2).collect())
}

pub fn nested(rows: &[Vec<u32>]) -> Vec<u32> {
    rows.par_iter().map(|row| row.par_iter().map(|x| x * 2).reduce(|| 1, |a, b| a.max(b))).collect()
}

pub fn sorted(names: &mut [(u8, String)]) {
    names.par_sort_by_key(|n| n.0);
}

pub fn sorted_unstable(xs: &mut [u32]) {
    xs.par_sort_unstable_by(|a, b| b.cmp(a));
}

pub fn checked(xs: &[u8]) -> Result<(), String> {
    xs.par_iter().try_for_each(|x| if *x < 9 { Ok(()) } else { Err(format!("{x} is too much")) })
}

pub fn in_place(names: &[&str], out: &mut Vec<String>) {
    names.par_iter().map(|n| format!("{n}{n}")).collect_into_vec(out);
}

pub fn every_other(xs: &[u32]) -> Vec<u32> {
    xs.par_iter().step_by(2).map(|x| x + 1).collect()
}

/// The scratch list lasts for as many items as Rayon likes.
pub fn spelled(xs: &[u32]) -> Vec<usize> {
    xs.par_iter()
        .map_init(Vec::new, |digits: &mut Vec<u32>, &x| {
            digits.clear();
            let mut x = x;
            while x > 0 {
                digits.push(x % 10);
                x /= 10;
            }
            if digits.is_empty() {
                return 1;
            }
            digits.len()
        })
        .collect()
}

pub fn rounded(xs: &mut [u32]) {
    xs.par_iter_mut().enumerate().for_each_init(String::new, |text, (i, x)| {
        text.clear();
        text.push_str(&i.to_string());
        *x += text.len() as u32;
    });
}

pub fn gathered(xs: &[u32]) -> Vec<u32> {
    xs.par_iter()
        .fold(Vec::new, |mut found, x| {
            if x % 2 == 0 {
                found.push(*x);
            }
            found
        })
        .reduce(Vec::new, |mut a, b| {
            a.extend(b);
            a
        })
}

pub fn folds_of_nothing() -> usize {
    (0..0u32).into_par_iter().fold(|| 0u32, |a, b| a + b).count()
}

/// A task gives nothing back that views something, so these are read in turn.
pub fn trimmed<'a>(lines: &[&'a str]) -> Vec<&'a str> {
    lines.par_iter().map(|l| l.trim()).collect()
}

pub fn too_small(xs: &[u8]) -> Vec<u8> {
    xs.par_iter().map(|x| x.checked_sub(3).expect("at least three")).collect()
}

pub fn no_width(xs: &[u8], size: usize) -> usize {
    xs.par_chunks(size).map(|c| c.len()).max().unwrap_or(0)
}

pub fn taken(xs: Vec<String>) -> Vec<String> {
    xs.into_par_iter().map(|x| x + "!").collect()
}

pub fn with<R: Send>(xs: &[u32], f: impl Fn(&u32) -> R + Sync + Send) -> Vec<R> {
    xs.par_iter().map(f).collect()
}

pub fn passed_on(xs: &[u32], by: u32) -> Vec<u32> {
    with(xs, |x| x * by)
}

// Whichever thread is first decides these.

pub fn some_even(xs: &[u32]) -> Option<&u32> {
    xs.par_iter().find_any(|x| *x % 2 == 0)
}

pub fn float_sum(xs: &[f64]) -> f64 {
    xs.par_iter().sum()
}

pub fn thread() -> Option<usize> {
    rayon::current_thread_index()
}

pub fn in_section(xs: &[u32]) -> Vec<u32> {
    let _section = rayon::BlockingSection::enter();
    squares(xs)
}

fn held<R>(f: impl FnOnce() -> R) -> R {
    let _section = rayon::BlockingSection::enter();
    f()
}

pub fn sum_held(xs: &[u32]) -> u32 {
    held(|| xs.iter().sum())
}

pub fn held_in_order(xs: &[u32]) -> Vec<u32> {
    held(|| squares(xs))
}

pub fn sum_of_section(xs: &[u32]) -> u32 {
    let _section = rayon::BlockingSection::enter();
    xs.iter().sum()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lists() {
        let xs: Vec<u32> = (0..1000).collect();
        assert_eq!(squares(&xs)[999], 998_001);
        assert_eq!(squares(&[]), []);
        assert_eq!(squares(&[u32::MAX, 2]), [1, 4]);
        let names = ["a".to_owned(), "é".to_owned()];
        assert_eq!(numbered(&names), [(0, "a0".to_owned()), (1, "é1".to_owned())]);
        assert_eq!(odd_lengths(&["a", "bb", "", "ccc"]), [1, 3]);
        assert_eq!(first_letters(&["", "éa", "b"]), ['é', 'b']);
        assert_eq!(repeated(&[2, 0, 3]), [0, 1, 20, 21, 22]);
        assert_eq!(every_other(&[1, 2, 3, 4, 5]), [2, 4, 6]);
        assert_eq!(every_other(&[]), []);
        assert_eq!(spelled(&xs).iter().sum::<usize>(), 2890);
        assert_eq!(gathered(&xs), xs.iter().copied().step_by(2).collect::<Vec<_>>());
        assert_eq!(gathered(&[]), []);
        assert_eq!(folds_of_nothing(), 1);
        assert_eq!(trimmed(&[" a ", "b"]), ["a", "b"]);
        assert_eq!(taken(vec!["a".into(), "b".into()]), ["a!", "b!"]);
        assert_eq!(passed_on(&[1, 2], 3), [3, 6]);
    }

    #[test]
    fn failures_come_in_order() {
        assert_eq!(parsed(&["1", "255"]), Ok(vec![1, 255]));
        let failed = parsed(&["1", "x", "256"]);
        assert_eq!(failed, Err("x: invalid digit found in string".to_owned()));
        assert_eq!(checked(&[1, 2]), Ok(()));
        assert_eq!(checked(&[1, 12, 10]), Err("12 is too much".to_owned()));
    }

    #[test]
    fn numbers() {
        assert_eq!(triangle(5), [0, 1, 3, 6, 10]);
        assert_eq!(triangle(0), []);
        let table = HashMap::from([(5, 100), (7, 1000)]);
        assert_eq!(from_five(9, &table), 1102);
        assert_eq!(from_five(3, &table), 0);
        assert_eq!(dot(&[1, 2, 3], &[4, -5]), -6);
        assert_eq!(dot_of(&[1, 2], &[4, 5, 6]), 14);
        assert_eq!(counted(&(0..100).collect::<Vec<u32>>()), 34);
    }

    #[test]
    fn pieces() {
        assert_eq!(sums(&[1, 2, 3, 4, 5], 2), [3, 7, 5]);
        assert_eq!(sums(&[1, 2], 9), [3]);
        assert_eq!(sums(&[], 2), []);
        assert_eq!(steps(&[1, 2, 2, 5]), [true, false, true]);
        assert_eq!(steps(&[1]), []);
        assert_eq!(no_width(&[1, 2, 3], 2), 2);
    }

    #[test]
    fn changes() {
        let mut xs = vec![1; 1000];
        count_up(&mut xs);
        assert!(xs.iter().enumerate().all(|(i, x)| *x == i as u32 + 1));
        count_up(&mut xs[990..]);
        assert_eq!(xs[989], 990);
        assert_eq!(xs[999], 1009);
        count_up(&mut []);
        let mut xs = [0; 101];
        rounded(&mut xs);
        assert_eq!((xs[9], xs[10], xs[100]), (1, 2, 3));
        let mut cells = [255; 11];
        fill_rows(&mut cells, 4);
        assert_eq!(cells, [0, 255, 255, 255, 16, 17, 255, 255, 32, 33, 34]);
        let mut xs = [1, 2, 3];
        add_to(&mut xs, &[10, 0]);
        assert_eq!(xs, [11, 2, 3]);
        let mut lists = vec![vec![], vec![7]];
        grown(&mut lists);
        assert_eq!(lists, [vec![0], vec![7, 1]]);
        let mut slots = [None, None];
        scoped(&mut slots);
        assert_eq!(slots[1].as_deref(), Some("slot 1"));
        let mut out = vec!["old".to_owned()];
        in_place(&["a", "ß"], &mut out);
        assert_eq!(out, ["aa", "ßß"]);
    }

    #[test]
    fn two_at_once() {
        assert_eq!(joined(&[1, 2], &["a", "b"]), (3, "ab".to_owned()));
        let (mut left, mut right) = (vec![], vec![0]);
        both_change(&mut left, &mut right);
        assert_eq!((left, right), (vec![1], vec![0, 2]));
        assert_eq!(halves(&[1, 2, 3, 4, 5]), 15);
        assert_eq!(nested(&[vec![1, 5, 2], vec![]]), [10, 1]);
    }

    #[test]
    fn order_among_equals() {
        assert_eq!(longest(&["a", "bb", "cc"]), Some(1));
        assert_eq!(longest(&[]), None);
        let mut names: Vec<(u8, String)> =
            [(2, "a"), (1, "b"), (2, "c"), (1, "d")].map(|(n, t)| (n, t.to_owned())).into();
        sorted(&mut names);
        assert_eq!(names.iter().map(|n| n.1.as_str()).collect::<String>(), "bdac");
        let mut xs = [1, 3, 2];
        sorted_unstable(&mut xs);
        assert_eq!(xs, [3, 2, 1]);
    }

    #[test]
    fn pools() {
        assert_eq!(in_pool(3, &[1, 2]), (3, vec![2, 3]));
        assert!(rayon::current_num_threads() > 0);
        let mut list = Some(vec![7]);
        assert_eq!(grown_in_pool(&mut list), 2);
        assert_eq!(list, Some(vec![7, 2]));
        assert_eq!(own_cells(&["a", "bcd"]), [3, 5]);
        let lengths = Lengths { known: Default::default() };
        assert_eq!(one_cell(&lengths, &["a", "bcd"]), [4, 6]);
        assert_eq!(cell_in_pool(&lengths), 3);
        assert_eq!(dropped_in_tasks(&[1, 0, 3]), (vec![2, 100, 6], 3));
        assert_eq!(dropped_in_pool(&[1, 2]), (9, 1));
        assert_eq!(lengths.known.get().map(Vec::len), Some(3));
        assert_eq!(numbers_below("3"), Ok(vec![0, 2, 4]));
        assert!(numbers_below("x").is_err());
        assert_eq!(sum_of_section(&[1, 2]), 3);
        assert_eq!(sum_held(&[1, 2]), 3);
    }

    #[test]
    #[should_panic(expected = "at least three")]
    fn a_task_panics() {
        too_small(&[3, 4, 2, 5]);
    }

    #[test]
    #[should_panic(expected = "chunk_size must not be zero")]
    fn no_chunks() {
        no_width(&[1], 0);
    }

    #[test]
    #[should_panic(expected = "chunk_size must not be zero")]
    fn no_rows() {
        fill_rows(&mut [1], 0);
    }
}

/// Rows of different lengths in one list.
struct Table {
    starts: Vec<usize>,
    entries: Vec<u32>,
}

impl Table {
    fn iter_mut(&mut self) -> impl Iterator<Item = &mut [u32]> {
        self.starts.windows(2).map(|range| range[1] - range[0]).scan(self.entries.as_mut_slice(), |rest, length| {
            let (row, others) = std::mem::take(rest).split_at_mut(length);
            *rest = others;
            Some(row)
        })
    }
}

fn scale(table: &mut Table, by: &[u32]) -> Vec<usize> {
    let rows: Vec<&mut [u32]> = table.iter_mut().collect();
    rows.into_par_iter()
        .zip(by)
        .enumerate()
        .map(|(i, (row, by))| {
            row.iter_mut().for_each(|x| *x = *x * by + i as u32);
            row.len()
        })
        .collect()
}

#[test]
fn rows_of_a_table() {
    let mut table = Table { starts: vec![0, 2, 2, 5], entries: vec![1, 2, 3, 4, 5] };
    assert_eq!(scale(&mut table, &[10, 20, 30, 40]), [2, 0, 3]);
    assert_eq!(table.entries, [10, 20, 92, 122, 152]);
    assert_eq!(scale(&mut table, &[2]), [2]);
    assert_eq!(table.entries, [20, 40, 92, 122, 152]);
}

/// Whether this runs in a pool only chooses how the same is done.
fn long_names(names: &[&str]) -> Vec<(usize, usize)> {
    let part = |(piece, names): (usize, &[&str])| (piece, names.iter().map(|n| n.len()).sum::<usize>());
    if rayon::current_thread_index().is_some() && names.len() > 2 {
        names.par_chunks(2).enumerate().map(part).collect()
    } else {
        names.chunks(2).enumerate().map(part).collect()
    }
}

/// Here a caller can see it.
fn pooled(names: &[&str]) -> usize {
    if rayon::current_thread_index().is_some() && names.len() > 2 { names.len() } else { 0 }
}

/// And here the pieces differ.
fn pieces(names: &[&str]) -> Vec<usize> {
    if rayon::current_thread_index().is_some() && names.len() > 2 {
        names.par_chunks(3).map(|n| n.len()).collect()
    } else {
        names.chunks(2).map(|n| n.len()).collect()
    }
}

#[test]
fn in_a_pool_or_not() {
    let names = ["a", "bcd", "ef", "g", "hijk"];
    assert_eq!(long_names(&names), [(0, 4), (1, 3), (2, 4)]);
    assert_eq!(long_names(&names[..1]), [(0, 1)]);
}

#[test]
fn outside_a_pool() {
    assert_eq!(pooled(&["a", "b", "c"]), 0);
    assert_eq!(pieces(&["a", "b", "c"]), [2, 1]);
}

fn reversed<const N: usize>(bytes: &mut [u8]) {
    for word in bytes.as_chunks_mut::<N>().0 {
        word.reverse();
    }
}

/// A function that is chosen first, for all pieces.
fn swapped(bytes: &mut [u8], width: usize) {
    let run = match width {
        2 => reversed::<2>,
        4 => reversed::<4>,
        _ => return,
    };
    if bytes.len() >= 8 {
        bytes.par_chunks_mut(4).for_each(run);
    } else {
        run(bytes);
    }
}

fn doubled(x: &u32) -> u32 {
    x * 2
}

fn halved(x: &u32) -> u32 {
    x / 2
}

fn all(xs: &[u32], up: bool) -> Vec<u32> {
    let change: fn(&u32) -> u32 = if up { doubled } else { halved };
    xs.iter().map(change).collect()
}

#[test]
fn chosen_functions() {
    let mut bytes = [1, 2, 3, 4, 5, 6, 7, 8, 9];
    swapped(&mut bytes, 2);
    assert_eq!(bytes, [2, 1, 4, 3, 6, 5, 8, 7, 9]);
    swapped(&mut bytes[..6], 4);
    swapped(&mut bytes, 3);
    assert_eq!(bytes, [3, 4, 1, 2, 6, 5, 8, 7, 9]);
    assert_eq!((all(&[4, 6], true), all(&[4, 6], false)), (vec![8, 12], vec![2, 3]));
}
