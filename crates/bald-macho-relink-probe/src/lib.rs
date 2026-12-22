mod incremental;
use bald_args_common::Input;
use bald_fast_relink_plan::{ForeignVerdict, ResizeProof};
use bald_input_cache_state::CacheRead;
use bald_macho_patch_snapshot::fingerprint::{structure, supported};
use bald_macho_patch_snapshot::{FileRecord, MemberKind, Snapshot};
use bald_par::Once;

pub fn cached_foreign_relink(
    par: &bald_par::Par,
    cache: CacheRead<'_>,
    inputs: &[Input<'_>],
    fixed: bool,
) -> ForeignVerdict {
    let check = Check { cache, snapshot: Once::new(), fixed };
    bald_fast_relink_probe::cached_foreign_relink(par, cache, inputs, &check)
}

struct Check<'link> {
    fixed: bool,
    cache: CacheRead<'link>,
    snapshot: Once<Option<Snapshot>>,
}

impl ResizeProof for Check<'_> {
    fn fixed_objects(&self) -> bool {
        self.fixed
    }
    fn permits(&self, par: &bald_par::Par, path: &str, data: &[u8]) -> bool {
        if data.len() < 1 << 20
            || (self.fixed && !data.starts_with(bald_ar::ARCHIVE_MAGIC))
            || (!self.fixed && !incremental::large_object(data))
        {
            return true;
        }
        let cache = self.cache;
        let snapshot = self.snapshot.get_or_init(move || {
            let loaded = cache.loaded()?;
            let path = bald_macho_patch_snapshot::path_beside(cache.cache_path()?);
            let bytes = bald_output_side::read_bounded::<{ 256 << 10 }>(&path)?;
            let snapshot = Snapshot::decode(&bytes)?;
            (snapshot.generation == loaded.generation).then_some(snapshot)
        });
        let Some(file) = snapshot.as_ref().and_then(|snapshot| snapshot.files.iter().find(|file| file.path == path))
        else {
            return true;
        };
        if !self.fixed {
            return incremental::permits(par, self.cache, snapshot.as_ref().unwrap(), file, data);
        }
        // Header parsing must pay for itself: leave archives full of small
        // objects to the ordinary hash/proof path, whose work is parallel.
        if !file.archive || file.members.len() > 8 || data.len() / file.members.len().max(1) < 1 << 20 {
            return true;
        }
        fits_archive(file, data)
    }
    /// What every patch reads, and the head of the state, read while the inputs are hashed. Started
    /// sooner, a link that declines before needing it (its command line
    /// changed) reads its inputs under these reads: on rust-analyzer, 140 MB
    /// a large build had pushed out of the cache took its parse from ~40 to
    /// ~83 ms.
    fn output_proven(&self) {
        #[cfg(unix)]
        if !self.fixed
            && let Some(cache) = self.cache.cache_path()
        {
            bald_macho_incr_read_ahead::read_state_ahead(cache, bald_macho_incr_read_ahead::StatePart::Head);
            bald_macho_patch_snapshot_ahead::decode_ahead(bald_macho_patch_snapshot::path_beside(cache));
        }
    }
    /// The rest of the state, which only the general placer reads whole.
    /// A patch of plain bytes changes no size: under the read of all of
    /// rust-analyzer's 119 MB, its patch waited for the disk and a one-byte
    /// edit's link took 41 ms, against 13 without.
    fn resized(&self) {
        #[cfg(unix)]
        if !self.fixed
            && let Some(cache) = self.cache.cache_path()
        {
            bald_macho_incr_read_ahead::read_state_ahead(cache, bald_macho_incr_read_ahead::StatePart::Rest);
        }
    }
}

/// Refusal only: the ordinary proof still checks member order/renames,
/// selection, loading metadata, content, relocation windows and output identity.
fn fits_archive(record: &FileRecord, data: &[u8]) -> bool {
    let mut at = bald_ar::ARCHIVE_MAGIC.len();
    let mut names = &[][..];
    while at < data.len() {
        let Ok(header) = bald_ar::Header::at(data, at) else {
            return true;
        };
        let Some(member) = header.regular_member(data, &mut names) else {
            return true;
        };
        if member.next <= at {
            return true;
        }
        at = member.next;
        let Some(name) = member.name else {
            continue;
        };
        if name.starts_with(b"__.SYMDEF") {
            continue;
        }
        let Ok(name) = std::str::from_utf8(name) else {
            return true;
        };
        let Some(recorded) = record.members.iter().find(|member| member.name == name) else {
            continue;
        };
        if let MemberKind::Linked(object) = &recorded.kind {
            // Unknown geometry cannot prove a resize. An unchanged selected
            // member can still be skipped by the authoritative content hash.
            let Some(recorded) = object.structure else {
                continue;
            };
            let Ok(parsed) = bald_macho_input::parse_bytes(name.to_owned(), member.data) else {
                // Transformed or malformed members need the ordinary reader.
                continue;
            };
            if !supported(&parsed) || structure(&parsed) != recorded.get() {
                return false;
            }
        }
    }
    true
}

#[cfg(test)]
mod tests;
