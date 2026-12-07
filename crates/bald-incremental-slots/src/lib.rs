//! The `--incremental` layouts' slot sizes, shared by layout and the cache's
//! size-drift patcher, which must recompute the exact same slots.

/// The --incremental slot rule. Lives in this lowest-layer crate because the
/// cache's size-drift patcher must recompute the exact same quantized
/// slot: a patch is sound only while slot(new) == slot(old).
pub fn incremental_slot_of(size: u64) -> u64 {
    if size == 0 {
        return 0;
    }
    // 1-1.5-2 ladder (64, 96, 128, 192, 256, 384, ...): the smallest rung
    // that fits the section plus 50% + 48 bytes of headroom. The ladder —
    // rather than plain rounding — keeps the growth tolerance PROPORTIONAL
    // at every size (~22-33%): a fixed alignment quantum left a 20-byte
    // function 3 bytes of drift room and a 10 KB function 40, both useless.
    let need = size + size / 2 + 48;
    let mut v = 64u64;
    loop {
        if v >= need {
            return v;
        }
        let v2 = v + v / 2;
        if v2 >= need {
            return v2;
        }
        v *= 2;
    }
}

/// The code, and the quarter more kept past it, an arm64 `--incremental`
/// image may lay out and still reach its stubs with a branch (128 MiB).
pub const INCREMENTAL_ARM64_CODE: u64 = 120 << 20;

/// The room levels code slots take, roomiest first.
const INCREMENTAL_CODE_LEVELS: u8 = 4;
// bald-env refuses a forced level past the last.
const _: () = assert!(bald_env::MAX_INCREMENTAL_CODE_LEVEL == INCREMENTAL_CODE_LEVELS - 1);

/// How a Mach-O `--incremental` layout slots atoms: the thousandths its
/// DWARF frames grow by, and its code's room level.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct IncrementalSlack {
    pub frames: u64,
    pub code: u8,
}

/// A code slot at room `level`: 0 is `incremental_slot_of`'s ladder, and
/// each later level keeps less headroom (a quarter and 12 bytes, an eighth
/// and 3, a sixteenth), on 16 bytes, for images the ladder would not fit.
pub fn incremental_code_slot(size: u64, level: u8) -> u64 {
    match level {
        _ if size == 0 => 0,
        0 => incremental_slot_of(size),
        _ => (size + (size >> (level + 1)) + (48 >> (2 * level))).next_multiple_of(16),
    }
}

/// The roomiest level at which code of `sizes`, with the quarter more a
/// layout keeps past it, stays within a branch's reach on arm64 (other
/// targets reach further than any image's size limit); else the tightest.
/// `BALD_INTERNAL_TEST_INCREMENTAL_CODE_LEVEL` picks one, for tests of small images.
pub fn incremental_code_level(sizes: &[u64], arm64: bool) -> u8 {
    if let Some(level) = bald_env::incremental_code_level() {
        return level;
    }
    let budget = if arm64 { INCREMENTAL_ARM64_CODE } else { u64::MAX };
    let fits = |level| {
        let slots: u64 = sizes.iter().map(|&size| incremental_code_slot(size, level)).sum();
        slots.saturating_add(slots / 4) <= budget
    };
    (0..INCREMENTAL_CODE_LEVELS - 1).find(|&level| fits(level)).unwrap_or(INCREMENTAL_CODE_LEVELS - 1)
}
