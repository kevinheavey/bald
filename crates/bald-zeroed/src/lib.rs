//! Large zeroed buffers, zeroed in parallel.

use rayon::prelude::*;

/// `size` zero bytes with room for `room`.
///
/// The allocator zeroes memory that an earlier phase used and freed, the room
/// too, on one thread: 80-340 ms of a debug LLD. So a large image is zeroed
/// here, in parallel, and its room not at all.
pub fn bytes(par: &bald_par::Par, size: usize, room: usize) -> Vec<u8> {
    const CHUNK: usize = 1 << 20;
    if size < 16 * CHUNK {
        let mut bytes = vec![0; room];
        bytes.truncate(size);
        return bytes;
    }
    let mut bytes = Vec::with_capacity(room);
    let fresh = &mut bytes.spare_capacity_mut()[..size];
    par.chunks_mut(fresh, CHUNK).for_each(|chunk| chunk.fill(std::mem::MaybeUninit::new(0)));
    // SAFETY: the chunks, each filled, cover the first `size` bytes.
    unsafe { bytes.set_len(size) };
    bytes
}

#[cfg(test)]
mod tests {
    #[test]
    fn buffers_are_zero_and_have_their_room() {
        bald_test_support_par::par(|par| {
            for size in [0, 1, (16 << 20) - 1, 16 << 20, (17 << 20) + 5] {
                let bytes = super::bytes(par, size, size + 100);
                assert_eq!(bytes.len(), size);
                assert!(bytes.capacity() >= size + 100);
                assert!(bytes.iter().all(|&byte| byte == 0));
            }
        });
    }
}
