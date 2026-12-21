//! Locating retained relocations in rebuilt unwind records.
use bald_input_types::InputSectionId;
use bald_layout_script_types::{EhFrames, Frag};

/// Successive relocations usually land in the same record or the next
/// one. Keep the upper bound from the preceding lookup and search again
/// only for jumps, including backward jumps in unsorted input tables.
#[inline]
pub fn offsets(frames: &EhFrames, input: InputSectionId) -> impl FnMut(u64) -> Option<u64> + '_ {
    let mut end = 0;
    move |offset| {
        let records = &frames.frags;
        let before = |f: &Frag| (f.section, u64::from(f.in_off)) <= (input, offset);
        if end != 0 && !before(&records[end - 1]) {
            end = records[..end - 1].partition_point(before);
        } else if records.get(end).is_some_and(before) {
            end += 1;
            if records.get(end).is_some_and(before) {
                end += records[end..].partition_point(before);
            }
        }
        frames.relocation_in(records.get(end.checked_sub(1)?)?, input, offset)
    }
}

#[cfg(test)]
mod tests {
    use super::offsets;
    use bald_input_types::InputSectionId;
    use bald_layout_script_types::{EhFrames, Frag, FragKind};

    #[test]
    fn relocation_cursor_matches_binary_search_across_gaps_and_reversed_runs() {
        let id = |file| InputSectionId::from_usize_unchecked(file, 1);
        let mut eh = EhFrames { base: 19, ..Default::default() };
        for file in [0, 1, 3] {
            for i in 0..33u32 {
                std::sync::Arc::make_mut(&mut eh.frags).push(Frag {
                    section: id(file),
                    in_off: 16 * i,
                    len: 12,
                    out_off: (file * 2048) as u64 + 8 * u64::from(i),
                    kind: FragKind::Cie { relative_at: 4 },
                });
            }
        }
        for file in 0..5 {
            let mut cursor = offsets(&eh, id(file));
            let ascending = 0..560;
            for off in ascending.clone().chain(ascending.rev()).chain([u64::MAX, 0, 1, 1, 0, 48, 96, 47, 512]) {
                assert_eq!(cursor(off), eh.relocation_offset(id(file), off), "file {file} offset {off}");
            }
        }
    }
}
