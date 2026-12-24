//! The cached link's inputs that have to be read again, told by their sizes and times.

use bald_fast_relink_plan::input::{Candidate, CandidateKind, FileCheck, InputManifest};
use bald_input_cache_io::stat_id;
use bald_input_generation_note::path_note;
use bald_input_name::{MetadataIdentity, NoteTime};

#[derive(Clone, Copy, Eq, PartialEq)]
enum FileVerdict {
    Unchanged,
    Candidate(CandidateKind),
}

/// The inputs whose contents have to be compared, or nothing if one is missing or a file that the
/// cached link looked for in vain has appeared.
pub fn sweep<'a, 'link>(
    par: &bald_par::Par,
    manifest: &'a InputManifest<'link>,
    fixed: bool,
    ordinary_elf: Option<&bald_input_cache_format::Loaded<'_>>,
) -> Option<Vec<Candidate<'a, 'link>>> {
    if parallel(manifest.files.len()) {
        use rayon::prelude::*;
        let verdicts = par.iter(&manifest.files).map(|file| file_verdict(file, fixed, ordinary_elf)).collect();
        changed(manifest, verdicts, bald_fast_relink_absent::hold(Some(par), &manifest.misses))
    } else {
        let verdicts = manifest.files.iter().map(|file| file_verdict(file, fixed, ordinary_elf)).collect();
        changed(manifest, verdicts, bald_fast_relink_absent::hold(None, &manifest.misses))
    }
}

/// One statx per input dominates large null links, so large manifests use
/// the existing Rayon pool. Small lists stay serial to avoid wakeup cost.
fn parallel(files: usize) -> bool {
    bald_performance_policy::fast_relink::PRODUCTION.parallel_stat_sweep(files)
        && rayon::current_thread_index().is_some()
        && rayon::current_num_threads() > 1
}

type Swept = (FileVerdict, Option<MetadataIdentity>);

/// The files whose verdict asks for their contents.
fn changed<'a, 'link>(
    manifest: &'a InputManifest<'link>,
    verdicts: Option<Vec<Swept>>,
    misses_ok: bool,
) -> Option<Vec<Candidate<'a, 'link>>> {
    let verdicts = verdicts?;
    if !misses_ok {
        return None;
    }
    Some(
        manifest
            .files
            .iter()
            .zip(verdicts)
            .filter_map(|(check, (verdict, observed))| match verdict {
                FileVerdict::Candidate(kind) => Some(Candidate { check, kind, observed }),
                FileVerdict::Unchanged => None,
            })
            .collect(),
    )
}

fn file_verdict(
    check: &FileCheck<'_>,
    fixed: bool,
    ordinary_elf: Option<&bald_input_cache_format::Loaded<'_>>,
) -> Option<(FileVerdict, Option<MetadataIdentity>)> {
    if check.size == bald_input_cache_notes::directory::SIZE {
        return directory_verdict(check);
    }
    #[cfg(windows)]
    if !check.renamed
        && bald_input_name::path_note_time(std::path::Path::new(check.disk_path.as_ref()))
            .is_some_and(|(size, time)| size == check.size && time == check.time())
    {
        return Some((FileVerdict::Unchanged, None));
    }
    let Ok(metadata) = std::fs::metadata(check.disk_path.as_ref()) else {
        return None;
    };
    // A stream must be opened exactly once by its loader, never by cache inspection.
    if !metadata.is_file() {
        return None;
    }
    let identity = stat_id(&metadata);
    if !check.renamed
        && identity.size != check.size
        && ordinary_elf.is_some_and(|loaded| {
            bald_elf_archive_patch::resize::rejects_small_resize(
                loaded,
                check.cache_path,
                &check.disk_path,
                identity.size,
            )
        })
    {
        return None;
    }
    // Archives retain their authoritative selected-member inspection.
    if fixed && identity.size != check.size && is_macho(&check.disk_path) {
        return None;
    }
    let time = path_note(std::path::Path::new(check.disk_path.as_ref()), &metadata);
    let verdict = judge(check, identity.size, time);
    #[cfg(windows)]
    let (identity, verdict) = if matches!(verdict, FileVerdict::Candidate(_)) {
        use bald_input_cache_io::stat_file;
        let opened = std::fs::File::open(check.disk_path.as_ref()).ok().and_then(|file| stat_file(&file))?;
        let kind = if opened.size != check.size { CandidateKind::SizeChanged } else { CandidateKind::SameSize };
        (opened, FileVerdict::Candidate(kind))
    } else {
        (identity, verdict)
    };
    Some((verdict, Some(identity)))
}

/// What the size and times of a file say of the one that the cached link read.
#[inline(always)]
fn judge(check: &FileCheck<'_>, size: u64, time: NoteTime) -> FileVerdict {
    if size != check.size {
        FileVerdict::Candidate(CandidateKind::SizeChanged)
    } else if (!check.renamed || renamed_unit(check)) && time == check.time() {
        FileVerdict::Unchanged
    } else {
        FileVerdict::Candidate(CandidateKind::SameSize)
    }
}

fn is_macho(path: &str) -> bool {
    let mut magic = [0; 4];
    std::fs::File::open(path).and_then(|mut f| std::io::Read::read_exact(&mut f, &mut magic)).is_ok()
        && magic == [0xcf, 0xfa, 0xed, 0xfe]
}

#[cold]
fn directory_verdict(check: &FileCheck<'_>) -> Option<(FileVerdict, Option<MetadataIdentity>)> {
    let listing = bald_input_cache_notes::directory::read(std::path::Path::new(&*check.disk_path)).ok()?;
    (!check.renamed && listing.hash != 0 && listing.hash == check.chash).then_some((FileVerdict::Unchanged, None))
}

/// rustc links each reused codegen unit into its directory under a new
/// session name. A note that still matches is the same inode, unwritten:
/// on APFS its write generation, which a link or rename does not move;
/// elsewhere its ctime, which they do. Archives are excluded, as renaming
/// them changes their member keys, and so are moves to another directory.
fn renamed_unit(check: &FileCheck<'_>) -> bool {
    let unit = |path: &str| path.ends_with(".rcgu.o");
    unit(check.path)
        && unit(check.cache_path)
        && std::path::Path::new(check.path).parent() == std::path::Path::new(check.cache_path).parent()
}
