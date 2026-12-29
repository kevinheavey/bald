//! Lay out a string table in which a name that ends another shares its
//! bytes, as LLVM's string table builder does. The names are sorted by their
//! reversed bytes, so the result depends on neither their order nor threads.

use bald_par::Par;
use bald_parallel_write::UninitVec;
use rayon::prelude::*;
use std::cmp::Ordering;
use std::mem::MaybeUninit;

/// Names a thread handles at once.
const CHUNK: usize = 1 << 14;

/// A name's last eight bytes, the last one most significant, and its index.
type Key = (u64, u32);

/// A byte that is still to be written.
type Room = MaybeUninit<u8>;

/// A table of `start` zero bytes, then each of `names` with a NUL, those that
/// end another within it; and each name's offset. The names hold no NUL. Runs
/// on this thread alone without a `par`.
pub fn lay_out(par: Option<&Par>, names: &[&[u8]], start: usize) -> (Vec<u8>, Vec<u64>) {
    let count = u32::try_from(names.len()).expect("fewer than 2^32 names");
    let key = |id: u32| (last_word(names[id as usize]), id);
    // Equal keys compare only the prefix before those already-equal bytes.
    let compare = |a: &Key, b: &Key| {
        let rest = |id: u32| {
            let name = names[id as usize];
            &name[..name.len().saturating_sub(8)]
        };
        b.0.cmp(&a.0).then_with(|| reversed_cmp(rest(b.1), rest(a.1)))
    };
    let sorted: Vec<Key> = match par {
        Some(par) => {
            let mut keys: Vec<Key> = par
                .iter(names)
                .enumerate()
                .with_min_len(CHUNK)
                .map(|(id, name)| (last_word(name), id as u32))
                .collect();
            par.sort_unstable_by(&mut keys, compare);
            keys
        }
        None => {
            let mut keys: Vec<Key> = (0..count).map(key).collect();
            keys.sort_unstable_by(compare);
            keys
        }
    };
    pack(par, names, &sorted, start)
}

/// `f` of each of `items`, on the pool if there is one.
fn map<T: Send, R: Send>(par: Option<&Par>, items: Vec<T>, f: impl Fn(T) -> R + Send + Sync) -> Vec<R> {
    match par {
        Some(par) => par.into_iter(items).map(f).collect(),
        None => items.into_iter().map(f).collect(),
    }
}

/// Run `f` on each of `rooms` and its number, on the pool if there is one.
#[expect(clippy::explicit_counter_loop, reason = "Aeneas gives `enumerate` a wrong type for owned borrows")]
fn each(par: Option<&Par>, rooms: Vec<&mut [Room]>, f: impl Fn((usize, &mut [Room])) + Send + Sync) {
    match par {
        Some(par) => par.into_iter(rooms).enumerate().for_each(f),
        None => {
            let mut at = 0;
            for room in rooms {
                f((at, room));
                at += 1;
            }
        }
    }
}

/// Lay out sorted names: those that end the one before them share its tail.
/// (A name that ends any earlier name ends the one before it, as all names
/// sorted between them end with it too.)
fn pack(par: Option<&Par>, names: &[&[u8]], sorted: &[Key], start: usize) -> (Vec<u8>, Vec<u64>) {
    let name = |at: usize| names[sorted[at].1 as usize];
    let owner = |at: usize| at == 0 || !name(at - 1).ends_with(name(at));
    let chunks: Vec<_> = (0..sorted.len()).step_by(CHUNK).map(|first| first..sorted.len().min(first + CHUNK)).collect();
    // The bytes that each chunk's own names add. A chunk may start with
    // names that share the tail of an earlier chunk's last owner.
    let sizes: Vec<usize> =
        map(par, chunks.clone(), |chunk| chunk.filter(|&at| owner(at)).map(|at| name(at).len() + 1).sum());
    let mut strings = UninitVec::<u8>::new(start + sizes.iter().sum::<usize>());
    let mut offsets = UninitVec::<u64>::new(names.len());
    let placed = offsets.writer();
    let (prefix, mut room) = strings.slots_mut().split_at_mut(start);
    prefix.fill(MaybeUninit::new(0));
    let mut rooms = Vec::with_capacity(chunks.len());
    let mut bases = Vec::with_capacity(chunks.len());
    let mut base = start;
    for size in sizes {
        rooms.push(room.split_off_mut(..size).expect("room for every name"));
        bases.push(base);
        base += size;
    }
    let write = |(at, room): (usize, &mut [Room])| {
        let (chunk, base) = (chunks[at].clone(), bases[at]);
        let mut used = 0;
        for at in chunk {
            let name = name(at);
            if owner(at) {
                room[used..used + name.len()].write_copy_of_slice(name);
                used += name.len() + 1;
                room[used - 1].write(0);
            }
            // The last owner's NUL is the last byte written, by this chunk or
            // before it, and every name that shares its tail ends there.
            let offset = base + used - 1 - name.len();
            // SAFETY: `sorted` holds each index of `names` once.
            unsafe { placed.write(sorted[at].1 as usize, offset as u64) };
        }
        assert_eq!(used, room.len());
    };
    each(par, rooms, write);
    // SAFETY: each chunk filled its part of `strings` (asserted), after the
    // prefix, and wrote its names' offsets; the chunks cover all names.
    unsafe { (strings.assume_init(), offsets.assume_init()) }
}

/// `a` and `b` compared from their last byte back, as reversed byte
/// sequences, eight bytes at a time. Rust symbol names share long tails (a
/// ripgrep link's 25,000 names have 3,700 distinct last eight bytes).
fn reversed_cmp(a: &[u8], b: &[u8]) -> Ordering {
    let (mut a, mut b) = (a, b);
    // Eight bytes from each end at once: the last byte is most significant.
    while let (Some((a_rest, a_word)), Some((b_rest, b_word))) = (a.split_last_chunk::<8>(), b.split_last_chunk::<8>())
    {
        match u64::from_le_bytes(*a_word).cmp(&u64::from_le_bytes(*b_word)) {
            Ordering::Equal => (a, b) = (a_rest, b_rest),
            order @ (Ordering::Less | Ordering::Greater) => return order,
        }
    }
    // Under eight bytes left on one side: no name holds NUL, so padding with
    // it orders the shorter side first, as a shorter sequence does.
    last_word(a).cmp(&last_word(b)).then_with(|| a.len().cmp(&b.len()))
}

/// The last eight bytes, the last one most significant, padded with NUL.
#[inline(always)]
fn last_word(name: &[u8]) -> u64 {
    let tail = &name[name.len().saturating_sub(8)..];
    let mut word = [0; 8];
    word[8 - tail.len()..].copy_from_slice(tail);
    u64::from_le_bytes(word)
}

#[cfg(test)]
mod tests {
    /// Tables of several chunks: every name is found at its offset, and the
    /// layout is the one a serial pass over the sorted names makes.
    #[test]
    fn chunked_tables_match_a_serial_layout() {
        for count in [0, 1, 100, 60_000] {
            let mut names: Vec<Vec<u8>> = Vec::new();
            for i in 0..count as u64 {
                let hash = i.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 40;
                // Long runs that share one owner's tail, repeats and others.
                let name = match i % 3 {
                    0 => "x".repeat((hash % 90) as usize),
                    1 => format!("{:x}_common_tail", hash % 5000),
                    _ => format!("{hash:x}"),
                };
                names.push(name.into_bytes());
            }
            let slices: Vec<&[u8]> = names.iter().map(Vec::as_slice).collect();
            let (strings, offsets) = bald_test_support_par::par(|par| super::lay_out(Some(par), &slices, 4));
            assert!((strings.clone(), offsets.clone()) == super::lay_out(None, &slices, 4));
            let mut sorted: Vec<Vec<u8>> = names.iter().map(|name| name.iter().rev().copied().collect()).collect();
            sorted.sort_unstable_by(|a, b| b.cmp(a));
            let mut expected = vec![0; 4];
            let mut owner: Option<&[u8]> = None;
            for name in &sorted {
                if !owner.is_some_and(|owner| owner.starts_with(name)) {
                    expected.extend(name.iter().rev());
                    expected.push(0);
                    owner = Some(name);
                }
            }
            assert!(strings == expected);
            assert_eq!(offsets.len(), names.len());
            for (name, &at) in names.iter().zip(&offsets) {
                assert_eq!(&strings[at as usize..][..name.len()], name);
                assert_eq!(strings[at as usize + name.len()], 0);
            }
        }
    }

    #[test]
    fn reversed_order_matches_a_reversed_byte_comparison() {
        let names: [&[u8]; 12] = [
            b"",
            b"a",
            b"ab",
            b"b",
            b"xab",
            b"abcdefgh",
            b"zabcdefgh",
            b"bcdefgh",
            b"0123456789abcdefgh",
            b"1123456789abcdefgh",
            b"23456789abcdefgh",
            b"abcdefghabcdefghabcdefgh",
        ];
        for a in names {
            for b in names {
                assert_eq!(super::reversed_cmp(a, b), a.iter().rev().cmp(b.iter().rev()), "{a:?} {b:?}");
            }
        }
    }
}
