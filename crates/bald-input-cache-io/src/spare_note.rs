//! A large output's spare (`bald_output_spare::name`) is a second hard link
//! to it, which moves the output's ctime after the relink cache recorded it.
//! Where the output stays in place for its next link (nothing deletes it, as
//! rustc does), that read as a change outside the linker. The link notes the
//! move beside the spare, and the next proof accepts exactly that move.
//! On Windows the retained copy of the output (`bald_output_retain`) is such
//! a hard link, and its link notes its move in the same place.
use crate::side_file;
use bald_output_stat::OutputStat;
use std::path::{Path, PathBuf};

/// The note beside `spare`: inode, device, size, mtime, ctime before and
/// after the name, little-endian.
pub fn spare_note(spare: &Path) -> PathBuf {
    side_file(spare, ".ctime")
}

/// Note that naming `spare` moved only the output's ctime, `before` to `after`.
pub fn note_spare_name(spare: &Path, before: &OutputStat, after: &OutputStat) {
    let (was, now) = (before.identity, after.identity);
    if was != now || before.change_ns == after.change_ns {
        return;
    }
    let fields = [was.inode, was.device, was.size, was.mtime_ns, before.change_ns, after.change_ns];
    let _ = crate::write_regular(&spare_note(spare), &fields.map(u64::to_le_bytes).concat());
}

/// Run `copy`, which remakes `kept`, the copy of `output` beside a relink
/// cache (`bald_output_retain`). On Windows that copy is a hard link, so
/// remaking it moves the output's change time after the cache recorded it:
/// note the move, as a spare's name is noted, for the next link to accept.
pub fn noting_kept(output: &Path, kept: &Path, copy: impl FnOnce()) {
    let before = cfg!(windows).then(|| bald_output_stat::stat_output(output)).flatten();
    copy();
    if let Some(before) = before
        && let Some(after) = bald_output_stat::stat_output(output)
    {
        note_spare_name(&side_file(kept, ".spare"), &before, &after);
    }
}

/// Whether `output` is the one `recorded` (inode, device, size, mtime,
/// ctime) but for the ctime its spare beside `cache` moved.
pub fn moved_by_spare(cache: &Path, recorded: [u64; 5], output: &OutputStat) -> bool {
    let Ok(bytes) = crate::read_regular(&spare_note(&side_file(cache, ".output.spare"))) else {
        return false;
    };
    let Ok(bytes) = <[u8; 48]>::try_from(bytes.as_slice()) else {
        return false;
    };
    let note: [u64; 6] = std::array::from_fn(|i| u64::from_le_bytes(bytes[i * 8..][..8].try_into().unwrap()));
    let now = output.identity;
    note[..5] == recorded
        && [now.inode, now.device, now.size, now.mtime_ns] == recorded[..4]
        && note[5] == output.change_ns
}
