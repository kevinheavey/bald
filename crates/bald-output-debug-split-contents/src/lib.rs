//! What the two files of `--separate-debug-file` hold: which sections are
//! debugging ones, the link between the files, and where a debug file's
//! allocated contents go.
pub mod pieces;
use anyhow::{Result, bail};
use bald_binary_read::endian::Endian;
use std::ops::Range;

/// bfd's debugging sections, which `objcopy --strip-debug` removes.
pub fn is_debug_name(name: &[u8]) -> bool {
    [b".debug".as_slice(), b".zdebug", b".line", b".stab", b".gnu.linkonce.wi.", b".gnu.debuglto_.debug_"]
        .iter()
        .any(|prefix| name.starts_with(prefix))
        || name == b".gdb_index"
}

/// The `.gnu_debuglink` payload: the debug file's name, NUL-terminated and
/// padded to a four-byte boundary, then the CRC of its contents.
pub fn debuglink_body(name: &[u8], crc: u32, endian: Endian) -> Result<Vec<u8>> {
    if name.contains(&0) {
        bail!("debuglink file name contains a NUL byte");
    }
    let mut body = name.to_vec();
    body.push(0);
    while !body.len().is_multiple_of(4) {
        body.push(0);
    }
    body.extend_from_slice(&endian.bytes32(crc));
    Ok(body)
}

// A debug file's allocated contents, its notes, are brought together.
//
// GNU ld's layout puts `.note.ABI-tag` after the code and read-only data.
// At its own offset it would keep the whole program's extent in the debug
// file: 193 of 220 MB for Clang. As objcopy does, move it towards the start.

/// Content this close to what is already kept stays where it is.
const NEAR: u64 = 64 << 10;
/// A moved offset stays congruent to the old one, and so to the address.
const PAGE: u64 = 4096;

/// Contents at `old` in the image, `shift` bytes earlier in the debug file.
pub struct Run {
    pub old: Range<u64>,
    pub shift: u64,
}

/// Move the runs of `allocated` that lie far past `end`, the end of the
/// contents before them, and leave `end` at the end of those that do not.
pub fn plan(end: &mut u64, mut allocated: Vec<Range<u64>>) -> Vec<Run> {
    allocated.retain(|range| !range.is_empty());
    allocated.sort_unstable_by_key(|range| (range.start, range.end));
    let mut moved: Vec<Run> = Vec::new();
    for range in allocated {
        let last = match moved.last_mut() {
            Some(run) => &mut run.old.end,
            None => &mut *end,
        };
        if range.start <= last.saturating_add(NEAR) {
            *last = range.end.max(*last);
            continue;
        }
        let packed = moved.last().map_or(*end, |run| run.old.end - run.shift);
        let start = packed + (range.start % PAGE + PAGE - packed % PAGE) % PAGE;
        moved.push(Run { shift: range.start - start, old: range });
    }
    moved
}

/// How much earlier content at `offset` lies in the debug file.
pub fn shift(moved: &[Run], offset: u64) -> u64 {
    moved.iter().find(|run| run.old.contains(&offset)).map_or(0, |run| run.shift)
}

/// The distance the unloaded sections of a large image move down in its debug
/// file when they keep their places among themselves: from after the loaded
/// contents, which end at `loaded_end`, to after the debug file's `head`.
/// The writer can then store them into the debug file directly, through one
/// mapping of both files. The move is by whole huge pages: Linux maps a large
/// folio of the page cache at once only where address and file offset agree
/// that far, and Godot's debug link took 2.4 s instead of 0.5 s without.
///
/// `sections` are the offset, size and alignment of each in file order. The
/// answer depends on nothing else, so that every way of making the file
/// agrees. `None` packs them instead: a small image, or one with room between
/// its sections.
pub fn block_shift(head: u64, loaded_end: u64, sections: impl IntoIterator<Item = (u64, u64, u64)>) -> Option<u64> {
    const PAGES: u64 = 2 << 20;
    const LARGE: u64 = 64 << 20;
    const GAPS: u64 = 1 << 20;
    let (mut first, mut end, mut gaps, mut total) = (None, loaded_end, 0u64, 0u64);
    for (offset, size, align) in sections.into_iter().filter(|section| section.1 != 0) {
        if offset < end || align > PAGES {
            return None;
        }
        gaps += if first.is_some() { offset - end } else { 0 };
        first.get_or_insert(offset);
        total = total.checked_add(size)?;
        end = offset.checked_add(size)?;
    }
    let room = first?.checked_sub(head)?;
    (total >= LARGE && gaps <= GAPS).then_some(room & !(PAGES - 1))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn far_contents_move_next_to_the_near_ones() {
        let mut end = 0x3dc;
        let far = 0xb80_af3c;
        let moved =
            plan(&mut end, vec![far..far + 32, 0x3e0..0x400, far + 100..far + 120, 5..5, 0x900_0010..0x900_0020]);
        assert_eq!(end, 0x400);
        let runs: Vec<_> = moved.iter().map(|run| (run.old.clone(), run.old.start - run.shift)).collect();
        assert_eq!(runs, [(0x900_0010..0x900_0020, 0x1010), (far..far + 120, 0x1f3c)]);
        assert_eq!([0x3e0, far + 110, far + 120].map(|at| shift(&moved, at)), [0, far - 0x1f3c, 0]);
    }

    #[test]
    fn near_contents_stay() {
        let mut end = 100;
        assert!(plan(&mut end, vec![200..300, 60_000..70_000, 130_000..130_001]).is_empty());
        assert_eq!(end, 130_001);
    }

    #[test]
    fn debuglink_body_is_padded_then_crc() {
        let body = debuglink_body(b"prog.dbg", 0x1234_5678, Endian::Little).unwrap();
        assert_eq!(body.len(), 16);
        assert_eq!(&body[..9], b"prog.dbg\0");
        assert_eq!(&body[12..], &0x1234_5678u32.to_le_bytes());
        assert!(debuglink_body(b"bad\0name", 0, Endian::Little).is_err());
    }
    #[test]
    fn a_large_block_moves_by_whole_pages_and_others_are_packed() {
        const M: u64 = 1 << 20;
        let shift = |head, sections: &[(u64, u64, u64)]| block_shift(head, 10 * M, sections.iter().copied());
        let large = [(10 * M + 5, 40 * M, 1), (50 * M + 8, 0, 8), (50 * M + 8, 30 * M, 8)];
        assert_eq!(shift(900, &large), Some(8 * M));
        assert_eq!(shift(5, &large), Some(10 * M));
        assert_eq!(shift(11 * M, &large), None);
        assert_eq!(shift(900, &large[..1]), None);
        assert_eq!(shift(900, &[(9 * M, 80 * M, 1)]), None);
        assert_eq!(shift(900, &[(10 * M, 80 * M, 4 * M)]), None);
        assert_eq!(shift(900, &[(10 * M, 40 * M, 1), (60 * M, 40 * M, 1)]), None);
        assert_eq!(shift(900, &[]), None);
    }
}
