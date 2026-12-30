//! An incremental Mach-O relink whose command line differs from the cached
//! link's only in rustc's codegen-unit objects, as when rustc repartitions a
//! crate after an edit: the units that came and went are proved as the ELF
//! and WebAssembly re-placing patches prove them (`bald_elf_replace_churn`),
//! and the incremental patch removes and adds them as loose objects. The
//! snapshot the next patch reads follows the inputs here.

use bald_args_common::Input;
use bald_elf_replace_churn::Record;
use bald_fast_relink_plan::{Churn, FastRelinkMiss, ForeignChanges, ForeignVerdict};
use bald_input_cache_state::CacheRead;
use bald_macho_incr_changed::by_name::ByName;
use bald_macho_patch_snapshot::loading::Loading;
use bald_macho_patch_snapshot::{FileRecord, MemberKind, MemberRecord, ObjectRecord, Snapshot};
use std::io::Write as _;

/// This link's record of its arguments, left for the next; the previous
/// link's, which a churned relink is proved against.
pub fn exchange(cache: CacheRead<'_>) -> Option<Record> {
    bald_elf_replace_churn::exchange(cache)
}

/// `verdict`, or the changes of a link whose command line differs from the
/// cached one's only in codegen units: `previous` is that link's record
/// ([`exchange`]), and None for a link that is not incremental, which only
/// an incremental patch could follow. `stats` says why not.
pub fn churned(
    par: &bald_par::Par,
    cache: CacheRead<'_>,
    previous: Option<Option<Record>>,
    verdict: ForeignVerdict,
    inputs: &[Input<'_>],
    stats: bool,
) -> ForeignVerdict {
    let Some(previous) = previous else {
        return verdict;
    };
    if !matches!(verdict, ForeignVerdict::Full(FastRelinkMiss::CommandChanged | FastRelinkMiss::ManifestRejected)) {
        return verdict;
    }
    match bald_elf_replace_churn::churned(par, cache, previous, inputs) {
        Ok(changes) => ForeignVerdict::Changed(changes),
        Err(why) => {
            if stats {
                let _ = writeln!(std::io::stderr(), "bald: codegen units changed, but cannot be patched: {why}");
            }
            verdict
        }
    }
}

/// Bring `snapshot`, whose paths already follow the retained inputs' renames,
/// to the patched link's inputs: the units that are gone leave it, the new
/// ones join it, and each direct input's position finds its file by path.
fn follow(snapshot: &mut Snapshot, changes: &ForeignChanges) {
    let Some(churn) = &changes.churn else {
        return;
    };
    let Churn { direct, removed, added } = churn;
    snapshot.files.retain(|file| file.archive || !removed.contains(&file.path));
    for input in changes.files.iter().filter(|input| added.contains(&input.path)) {
        let member = MemberRecord {
            name: String::new(),
            content: input.content_hash,
            loading: Loading::of(input.data).unwrap_or(Loading::UNKNOWN),
            providers: Default::default(),
            kind: MemberKind::Linked(ObjectRecord { structure: None, sections: Vec::new() }),
        };
        snapshot.files.push(FileRecord { path: input.path.clone(), archive: false, members: vec![member] });
    }
    let positions: std::collections::HashMap<&str, usize> =
        snapshot.files.iter().enumerate().map(|(index, file)| (file.path.as_str(), index)).collect();
    snapshot.direct_files = direct.iter().map(|path| positions.get(path.as_str()).copied()).collect();
}

/// The same-size snapshot's file paths and member hashes, which find the
/// next patch's changed members, follow the inputs, and the codegen units
/// that came and went.
pub fn update_snapshot(
    snapshot: &mut Snapshot,
    changes: &ForeignChanges,
    archives: &[(String, Vec<bald_macho_incr_changed::ArchiveMember>)],
    renamed: &[(String, String)],
) {
    let previous: rustc_hash::FxHashMap<_, _> = renamed.iter().map(|(old, new)| (new.as_str(), old.as_str())).collect();
    let recorded: Vec<Option<usize>> = {
        let files = ByName::new(snapshot.files.len(), |index| snapshot.files[index].path.as_str());
        (changes.files.iter())
            .map(|changed| files.first(previous.get(changed.path.as_str()).copied().unwrap_or(&changed.path)))
            .collect()
    };
    for (changed, recorded) in changes.files.iter().zip(recorded) {
        let Some(index) = recorded else {
            continue;
        };
        let file = &mut snapshot.files[index];
        if let Some((_, members)) = archives.iter().find(|(path, _)| *path == file.path) {
            // Members now, each keeping what was recorded of the member it
            // was; a new one is linked, and no same-size patch's to take.
            let mut was: Vec<Option<MemberRecord>> = std::mem::take(&mut file.members).into_iter().map(Some).collect();
            file.members = (members.iter())
                .map(|member| {
                    let previous =
                        member.recorded.and_then(|index| was.get_mut(index)?.take()).map(|recorded| recorded.kind);
                    let kind = match member.unlinked {
                        Some(symbols) => MemberKind::Unlinked { symbols },
                        None => previous.unwrap_or_else(|| {
                            MemberKind::Linked(ObjectRecord { structure: None, sections: Vec::new() })
                        }),
                    };
                    MemberRecord {
                        name: member.name.clone(),
                        content: member.content,
                        loading: member.loading,
                        providers: member.providers.clone(),
                        kind,
                    }
                })
                .collect();
        } else if let Some(member) = file.members.first_mut() {
            member.content = changed.content_hash;
            // It may have gained its first class, which is no reason to decline.
            member.loading = Loading::of(changed.data).unwrap_or(Loading::UNKNOWN);
        }
    }
    let current: rustc_hash::FxHashMap<_, _> = renamed.iter().map(|(old, new)| (old.as_str(), new)).collect();
    for file in &mut snapshot.files {
        if let Some(new) = current.get(file.path.as_str()) {
            file.path.clone_from(new);
        }
    }
    follow(snapshot, changes);
}
