//! Append a module's custom sections: with `-g`, most of its bytes.

use bald_par::ParIteratorExt as _;
use bald_wasm_binary::binary::Custom;
use rayon::prelude::*;
use std::borrow::Cow;

pub mod parts;
pub mod rows;

/// Below this, one thread copies the sections as fast.
const PARALLEL_BYTES: usize = 4 << 20;
/// Bytes that a thread copies at once.
const CHUNK: usize = 1 << 20;

/// Write `sections` after `output`, on `pool` if there is one. A module that
/// has to move is given `room` for more sections, which are then written in
/// place.
pub fn append(
    par: &bald_par::Par,
    pool: Option<&rayon::ThreadPool>,
    output: &mut Vec<u8>,
    sections: Vec<Custom<'_>>,
    room: usize,
) {
    let size: usize = sections.iter().map(Custom::size).sum();
    let Some(pool) = pool.filter(|_| size >= PARALLEL_BYTES) else {
        Custom::reserve(output, sections.iter());
        for section in sections {
            section.write(output);
        }
        return;
    };
    let mut pieces = Vec::new();
    for section in sections {
        pieces.push(section.header().into());
        pieces.extend(section.into_pieces());
    }
    let size: usize = pieces.iter().map(|piece: &Cow<'_, [u8]>| piece.len()).sum();
    if output.capacity() - output.len() < size {
        // The bytes before the sections move with them: growing `output`
        // would copy them on one thread. A quarter more, not touched until
        // used, is for the metadata sections that follow.
        let all = output.len() + size;
        let before = std::mem::replace(output, Vec::with_capacity(all + all / 4 + room));
        pieces.insert(0, before.into());
    }
    par.install_in(pool, |par| extend(par, output, pieces));
}

/// Append `pieces` within the capacity of `output`, freeing each once it is
/// copied.
fn extend(par: &bald_par::Par, output: &mut Vec<u8>, pieces: Vec<Cow<'_, [u8]>>) {
    let size: usize = pieces.iter().map(|piece| piece.len()).sum();
    let mut room = &mut output.spare_capacity_mut()[..size];
    let mut jobs = Vec::with_capacity(pieces.len());
    for piece in pieces {
        jobs.push((room.split_off_mut(..piece.len()).expect("room for every piece"), piece));
    }
    par.into_iter(jobs).for_each_par(|par, (room, piece)| {
        par.chunks_mut(room, CHUNK).zip(par.chunks(&piece, CHUNK)).for_each(|(to, from)| {
            to.write_copy_of_slice(from);
        });
    });
    // SAFETY: the pieces, each copied whole, fill `size` more bytes.
    unsafe { output.set_len(output.len() + size) };
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_pool_writes_the_same_module() {
        let large: Vec<u8> = (0..3 * CHUNK + 5).map(|i| (i % 251) as u8).collect();
        let sections = || {
            let mut info = Custom::named(".debug_info");
            info.push(large.as_slice().into());
            info.push(vec![7; 10].into());
            info.push(large[..2 * CHUNK].to_vec().into());
            [info, Custom::named("empty")].into_iter().collect::<Vec<_>>()
        };
        assert!(sections()[0].size() >= PARALLEL_BYTES);
        let pool = rayon::ThreadPoolBuilder::new().num_threads(3).build().unwrap();
        let [serial, parallel] = [None, Some(&pool)].map(|pool| {
            let mut output = vec![1, 2, 3];
            bald_test_support_par::par(|par| {
                append(par, pool, &mut output, sections(), 2 * large.len() * 3);
                let start = output.as_ptr();
                append(par, pool, &mut output, sections(), 0);
                assert!(pool.is_none() || output.as_ptr() == start, "written in place");
            });
            output
        });
        assert!(serial == parallel);
    }
}
