//! The `--incremental` layouts' slot sizes, shared by layout and the cache's
//! size-drift patcher, which must recompute the exact same slots.

/// The --incremental slot rule. Lives in this lowest-layer crate because the
/// cache's size-drift patcher must recompute the exact same quantized
/// slot: a patch is sound only while slot(new) == slot(old).
pub fn incremental_slot_of(size: u64) -> u64 {
    // At layout sites an unrepresentable reservation leaves the section
    // unpadded. Patch admission separately requires a representable rung.
    checked_incremental_slot(size).unwrap_or(size)
}

/// PE contributions from this size grow in place by a quarter instead of
/// on the slot ladder, and take no share of the tail reserve: the ladder
/// and that share made a 100 MiB array 400 MiB of image, and a 1 GiB one
/// too large for a PE. An edit outgrowing the quarter links in full.
pub const LARGE_PE_SLOT: u64 = 16 << 20;

/// A slotted PE section's slot: the ladder's, or a quarter more for a
/// large one (`LARGE_PE_SLOT`).
pub fn pe_slot_of(size: u64) -> u64 {
    match size {
        LARGE_PE_SLOT.. => (size + size / 4).next_multiple_of(4096),
        _ => incremental_slot_of(size),
    }
}

/// What an `/INCREMENTAL` PE link reserves for a section of code or
/// initialized data of an object it gives no slots: the section, and past
/// a MiB a quarter more, which a patch grows it into in place. Such
/// sections (a translation table, embedded documentation) change a little
/// at a time, and no reserve holds them: one of Godot's 18 MiB translation
/// tables grew 11% in one sync. Resources (`resource`) get a quarter more
/// at any size: a version bump rewrites the version resource, which a
/// patch builds again.
pub fn cold_slot_of(size: u64, eligible: bool, resource: bool) -> u64 {
    match size {
        _ if resource => (size + size / 4).next_multiple_of(16),
        0x10_0000.. if eligible => (size + size / 4).next_multiple_of(4096),
        _ => size,
    }
}

/// Smallest rung covering size + 50% + 48, or None above the last rung.
#[inline]
pub fn checked_incremental_slot(size: u64) -> Option<u64> {
    if size == 0 {
        return Some(0);
    }
    // The last rung is 3 * 2^62. Invert the headroom rule before adding.
    if size > (1 << 63) - 32 {
        return None;
    }
    let need = size + size / 2 + 48;
    // need >= 49. Between successive powers of two there is one half rung.
    let base = 1u64 << (need - 1).ilog2();
    let half_rung = base + base / 2;
    Some(if need <= half_rung { half_rung } else { base * 2 })
}

/// The code, and the quarter more kept past it, an arm64 `--incremental`
/// image may lay out and still reach its stubs with a branch (128 MiB).
pub const INCREMENTAL_ARM64_CODE: u64 = 120 << 20;

/// The room levels code slots take, roomiest first.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(u8)]
pub enum CodeLevel {
    #[default]
    Ladder,
    Quarter,
    Eighth,
    Sixteenth,
}

const LEVELS: [CodeLevel; 4] = [CodeLevel::Ladder, CodeLevel::Quarter, CodeLevel::Eighth, CodeLevel::Sixteenth];
const _: () = core::assert!(bald_env::MAX_INCREMENTAL_CODE_LEVEL as usize == LEVELS.len() - 1);

/// How a Mach-O `--incremental` layout slots atoms: the thousandths its
/// DWARF frames grow by, and its code's room level.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct IncrementalSlack {
    pub frames: u64,
    pub code: CodeLevel,
}

/// A code slot at room `level`: 0 is `incremental_slot_of`'s ladder, and
/// each later level keeps less headroom (a quarter and 12 bytes, an eighth
/// and 3, a sixteenth), on 16 bytes, for images the ladder would not fit.
pub fn incremental_code_slot(size: u64, level: CodeLevel) -> u64 {
    checked_code_slot(size, level).unwrap_or(size)
}

#[inline]
fn checked_code_slot(size: u64, level: CodeLevel) -> Option<u64> {
    match level {
        CodeLevel::Ladder => checked_incremental_slot(size),
        _ if size == 0 => Some(0),
        CodeLevel::Quarter | CodeLevel::Eighth | CodeLevel::Sixteenth => {
            let shift = level as u8;
            let extra = (size >> (shift + 1)) + (48 >> (2 * shift)) + 15;
            Some(size.checked_add(extra)? & !15)
        }
    }
}

/// Room a Mach-O incremental image may keep in its code slots, or at the end
/// of a section, whatever its size. macOS scans every byte of a new image
/// before its first run, at 5-6 ms per MB: room costs a build more than a
/// patch saves it once it is a large share of a large image.
const FREE_ROOM: u64 = 1 << 20;

/// The room kept at the end of a Mach-O section of `size` bytes for atoms a
/// patch moves or adds: a quarter, or past `FREE_ROOM` a sixteenth, and at
/// least 16 KiB.
pub fn incremental_section_room(size: u64) -> u64 {
    (size / 4).min((size / 16).max(FREE_ROOM)).max(16 << 10)
}

/// The roomiest level at which code of `sizes` keeps at most `FREE_ROOM` or
/// an eighth of itself in slots, and, with the reserve a layout
/// keeps past it (a quarter more, but at least room for the largest slot
/// to move once, as `incremental_reserve` keeps), stays within a branch's
/// reach on arm64 (other targets reach further than any image's size
/// limit); else the tightest.
/// `BALD_INTERNAL_TEST_INCREMENTAL_CODE_LEVEL` picks one, for tests of small images.
pub fn incremental_code_level(sizes: &[u64], arm64: bool) -> CodeLevel {
    if let Some(level) = bald_env::incremental_code_level() {
        return LEVELS[usize::from(level)];
    }
    let budget = if arm64 { INCREMENTAL_ARM64_CODE } else { u64::MAX };
    let fits = |level| {
        let slots = sizes.iter().try_fold((0u64, 0u64, 0u64), |(total, largest, room), &size| {
            let slot = checked_code_slot(size, level)?;
            Some((total.checked_add(slot)?, largest.max(slot), room + (slot - size)))
        });
        slots
            .filter(|&(total, _, room)| room <= FREE_ROOM.max((total - room) / 8))
            .map(|(total, largest, _)| (total, largest))
            .and_then(|(n, largest)| n.checked_add((n / 4).max(16 << 10).max(largest.checked_add(largest / 8)?)))
            .is_some_and(|n| n <= budget)
    };
    LEVELS[..3].iter().copied().find(|&level| fits(level)).unwrap_or(CodeLevel::Sixteenth)
}

#[test]
fn large_images_keep_little_room() {
    assert_eq!(incremental_section_room(100), 16 << 10);
    assert_eq!(incremental_section_room(400 << 10), 100 << 10);
    assert_eq!(incremental_section_room(8 << 20), 1 << 20);
    assert_eq!(incremental_section_room(64 << 20), 4 << 20);
    // Small programs keep the ladder's room, large ones an eighth at most.
    assert_eq!(incremental_code_level(&[300; 1000], true), CodeLevel::Ladder);
    assert_eq!(incremental_code_level(&[300; 100_000], true), CodeLevel::Sixteenth);
    assert_eq!(incremental_code_level(&[300; 100_000], false), CodeLevel::Sixteenth);
}

#[test]
fn smallest_slot_at_every_transition() {
    assert_eq!(checked_incremental_slot(0), Some(0));
    // Invert the headroom rule at each representable capacity. The first
    // byte past it must move up one rung, or refuse the final reservation.
    let mut first = 1;
    for power in 6..=63 {
        for rung in [1u64 << power, 3u64 << (power - 1)] {
            let last = (rung - 48) / 3 * 2 + u64::from((rung - 48) % 3 != 0);
            assert_eq!(checked_incremental_slot(first), Some(rung));
            assert_eq!(checked_incremental_slot(last), Some(rung));
            first = last + 1;
        }
    }
    assert_eq!(checked_incremental_slot(first), None);
    assert_eq!(incremental_slot_of(first), first);
    assert_eq!(checked_incremental_slot(u64::MAX), None);
}
