use super::{Parsed, Record, Reference, is_precompiled_end};
use bald_codeview_types::{
    Space,
    framing::{Context, Result, record_iter, u32_at},
};

// Supply the leaf parser's result for the three supported record kinds
// in this stream. Framing, PCH diversion, scheduling, local offsets,
// publication and the final rebasing use the production code.
fn parse_record<'a>(bytes: &'a [u8], refs: &mut Vec<Reference>) -> Result<Record<'a>> {
    let n = match (bytes[2], bytes.len()) {
        (1, 8) | (2, 12) => 1,
        (8, 16) => 2,
        (9, 16) => return Err(()),
        _ => panic!(),
    };
    let start = refs.len() as u32;
    refs.push(Reference { at: 4, space: Space::Type });
    if n == 2 {
        refs.push(Reference { at: 12, space: Space::Type });
    }
    Ok(Record { bytes, refs_start: start, refs_len: n, space: Space::Type })
}
const RECORDS: usize = 2;

mod bald_par {
    pub struct Par(pub bool);
    pub struct Chunks<I>(I, bool);
    impl Par {
        pub fn chunks_mut<'a, T>(&self, data: &'a mut [T], n: usize) -> Chunks<std::slice::ChunksMut<'a, T>> {
            Chunks(data.chunks_mut(n), self.0)
        }
        pub fn windows<'a, T>(&self, data: &'a [T], n: usize) -> std::slice::Windows<'a, T> {
            data.windows(n)
        }
    }
    impl<I: Iterator> Chunks<I> {
        pub fn zip<J: Iterator>(self, other: J) -> Chunks<std::iter::Zip<I, J>> {
            Chunks(self.0.zip(other), self.1)
        }
    }
    // Both worker completion orders, preserving Rayon's indexed collection order.
    impl<I: Iterator> Chunks<I> {
        pub fn map<T>(mut self, mut f: impl FnMut(I::Item) -> T) -> std::array::IntoIter<T, 2> {
            let first = self.0.next().unwrap();
            let last = self.0.next().unwrap();
            assert!(self.0.next().is_none());
            if self.1 {
                let done = f(last);
                [f(first), done]
            } else {
                [f(first), f(last)]
            }
            .into_iter()
        }
    }
}

include!("parse.rs");

// Three record boundaries or at most four references. Avoid verifying
// allocator growth and assert every push fits its reserved allocation.
#[allow(dead_code, reason = "used by kani::stub")]
fn reserved<T>() -> Vec<T> {
    Vec::with_capacity(4)
}

#[allow(dead_code, reason = "used by kani::stub")]
fn push_bounded<T, A: std::alloc::Allocator>(v: &mut Vec<T, A>, item: T) {
    assert!(v.push_within_capacity(item).is_ok());
}

#[kani::proof]
#[kani::stub(std::vec::Vec::new, reserved)]
#[kani::stub(std::vec::Vec::push, push_bounded)]
#[kani::unwind(4)]
fn scaled_chunks_keep_records_and_rebase_references() {
    // Lengths including the prefix are 8, 12 and 16. Their type references
    // are at [4], [4] and [4,12], respectively.
    let mut bytes = [0u8; 40];
    bytes[0] = 4;
    for (at, len, kind) in [(4, 6u8, 1u8), (12, 10, 2), (24, 14, 8)] {
        bytes[at] = len;
        bytes[at + 2] = kind;
        bytes[at + 3] = 0x10;
        bytes[at + 4] = kani::any();
    }
    let mode = kani::any::<u8>() & 3;
    match mode {
        1 => {
            bytes[26] = 0x14;
            bytes[27] = 0;
        }
        2 => bytes[24] = 15,
        3 => bytes[26] = 9, // valid framing, too short for LF_MFUNCTION
        _ => {}
    }
    let reverse: bool = kani::any();
    let result = parse(&bald_par::Par(reverse), &bytes);
    assert!(result.is_err() == (mode == 3));
    if let Ok(parsed) = result {
        assert!(parsed.is_some() == (mode == 0));
        if let Some((rows, refs)) = parsed {
            assert!(rows.len() == 3 && refs.len() == 4);
            for (i, (offset, len)) in [(4, 8), (12, 12), (24, 16)].into_iter().enumerate() {
                assert!(rows[i].bytes.as_ptr() == bytes[offset..].as_ptr() && rows[i].bytes.len() == len);
                assert!(rows[i].refs_start == i as u32 && rows[i].refs_len == 1 + u16::from(i == 2));
            }
            assert!(refs[0].at == 4 && refs[1].at == 4 && refs[2].at == 4 && refs[3].at == 12);
        }
    }
    kani::cover!(mode == 0 && reverse, "second chunk finishes first");
    kani::cover!(mode == 1, "PCH marker diverts");
    kani::cover!(mode == 2, "truncated final record");
    kani::cover!(mode == 3, "worker error after a complete chunk");
}
