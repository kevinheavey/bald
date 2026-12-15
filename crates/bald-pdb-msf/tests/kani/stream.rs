// Scale the cutoff and page groups only. The source-backed and mapped
// loops, capacity reservation, clipping and publication all come from
// the production reader.
const PARALLEL_BYTES: usize = 5;
const GROUP_BYTES: usize = 4;
use std::cell::Cell;

type Result<T> = std::result::Result<T, ()>;
macro_rules! ensure {
    ($ok:expr, $message:literal) => {
        if !$ok {
            return Err(());
        }
    };
}
struct Jobs<T>(T, T);
impl<T> Jobs<T> {
    fn zip<U>(self, other: Jobs<U>) -> Jobs<(T, U)> {
        Jobs((self.0, other.0), (self.1, other.1))
    }
    fn for_each(self, mut f: impl FnMut(T)) {
        f(self.0);
        f(self.1);
    }
}
struct Par;
impl Par {
    // Two nonempty disjoint groups, the latter partial.
    fn chunks_mut<'a, T>(&self, values: &'a mut [T], n: usize) -> Jobs<&'a mut [T]> {
        assert!(n < values.len() && values.len() <= n * 2);
        let (a, b) = values.split_at_mut(n);
        Jobs(a, b)
    }
    fn chunks<'a, T>(&self, values: &'a [T], n: usize) -> Jobs<&'a [T]> {
        assert!(n < values.len() && values.len() <= n * 2);
        let (a, b) = values.split_at(n);
        Jobs(a, b)
    }
}
struct Source<'a> {
    bytes: &'a [u8],
    read: Cell<u8>,
    noted: Cell<u8>,
}
impl Source<'_> {
    fn read(&self, at: u64, out: &mut [u8]) -> Result<()> {
        let begin = at as usize;
        assert!(begin + out.len() <= 7 && !out.is_empty());
        let range = ((1u8 << out.len()) - 1) << begin;
        assert!(self.read.get() & range == 0);
        self.read.set(self.read.get() | range);
        out.copy_from_slice(&self.bytes[begin..begin + out.len()]);
        Ok(())
    }
    fn note(&self, page: usize, bytes: &[u8]) {
        assert!(page < 3 && bytes == &self.bytes[page * 2..page * 2 + 2]);
        self.noted.set(self.noted.get() | (1 << page));
    }
}
struct Reader<'a> {
    bytes: &'a [u8],
    block_size: super::BlockSize,
    streams: [Option<(usize, [u32; 3])>; 1],
    source: Option<Source<'a>>,
}
include!("../../src/stream.rs");

#[kani::proof]
#[kani::unwind(3)]
fn reserved_gather_uses_only_the_stream_prefix() {
    let data: [u8; 8] = kani::any();
    let file: bool = kani::any();
    let gap: bool = kani::any();
    let pages = [0, if gap { 2 } else { 1 }, 3];
    let len = 5;
    let reader = Reader {
        bytes: &data,
        block_size: super::BlockSize(2),
        streams: [Some((len, pages))],
        source: file.then_some(Source { bytes: &data, read: Cell::new(0), noted: Cell::new(0) }),
    };
    let spare = 2;
    let out = reader
        .stream_reserving(&Par, 0, |n| {
            assert!(n == len);
            spare
        })
        .unwrap()
        .unwrap();
    let second = if gap { 4 } else { 2 };
    let expected = [data[0], data[1], data[second], data[second + 1], data[6]];
    assert!(out.len() == len && out.capacity() >= len + spare);
    let probe = kani::any_where(|i: &usize| *i < len);
    assert!(out[probe] == expected[probe]);
    if let Some(src) = reader.source {
        assert!(src.read.get() == if gap { 0b0111_0011 } else { 0b0100_1111 });
        assert!(src.noted.get() == if gap { 5 } else { 3 });
    }
    kani::cover!(file && gap, "file reads across a gap");
    kani::cover!(file && !gap, "file reads one full run and a partial page");
    kani::cover!(!file && !gap, "mapped full run and clipped last group");
    kani::cover!(!file && gap, "mapped copies across a gap");
}
