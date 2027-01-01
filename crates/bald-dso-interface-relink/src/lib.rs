//! Changed shared libraries whose interface did not change.
//!
//! A program takes from a library only its interface (see `bald-dso-interface`), so the output that a
//! cache describes is also the output of a link with the library's new contents. This says so in the
//! cache, before anything compares the inputs: the library's note gets the size, times and content hash
//! of the new file. Every later step then finds an input that did not change, and the usual rules decide
//! whether the output stays, is patched for other inputs, or is linked in full. The cache is true
//! whichever they choose.
use bald_args_types::Args;
use bald_dso_interface_record as record;
use bald_env::CacheMode;
use bald_failure::Failure;
use bald_input_cache_format::{CacheHeader, Loaded};
use bald_input_cache_io::{open_loaded_cache, read_stable_patch_candidate, stat_path, write_all_at};
use bald_input_cache_notes::{CacheNoteView, note_stamp_field_offset, null_only};
use bald_input_cache_state::CacheSession;
use bald_input_fingerprint::probe_hash;
use bald_input_name::NoteTime;
use bald_input_storage::LinkStorage;
use std::path::Path;

/// A larger library is left to a full link, which reads no more of it than it needs.
const LARGEST: u64 = 1 << 30;

/// [`bald_input_cache_state::open_for_output`] for `args`, after bringing the cache up to date with the
/// libraries whose interface is as it was.
pub fn open_for_output<'link>(
    storage: &'link LinkStorage,
    mode: &CacheMode,
    args: &Args<'_>,
    (strict, rename, churn): (u64, u64, u64),
    elf: bool,
) -> Option<CacheSession<'link>> {
    let incremental = elf && args.elf.linking.incremental && !args.common.relocatable;
    let open = || {
        bald_input_cache_state::open_for_output(storage, mode, &args.common.output, strict, rename, churn, incremental)
    };
    let session = open()?;
    let amended = elf
        && reads_interfaces_only(args)
        && session
            .loaded()
            .is_some_and(|loaded| amend(session.cache_path(), loaded, args.common.chroot.as_deref()).is_ok());
    if amended { open() } else { Some(session) }
}

/// Whether this command reads a shared library only as one, and reports nothing else of it.
fn reads_interfaces_only(args: &Args<'_>) -> bool {
    !args.common.relocatable
        && args.elf.linking.just_symbols.is_empty()
        && !args.common.inputs.iter().any(|input| input.binary)
        && !bald_driver_reports::reports_reading_inputs(args)
}

/// A note's new fields, and where they go.
struct Amended {
    size: (usize, u64),
    time: (usize, NoteTime),
    hash: (usize, u64),
}

/// Write the new identity of each changed library to the cache at `path`. None if there is none, or if
/// any of them has another interface: then the link is full, whatever the others are.
fn amend(path: &Path, loaded: &Loaded<'_>, chroot: Option<&Path>) -> Result<(), Failure> {
    // Most links have no library of the build's own.
    memchr::memmem::find(loaded.notes, null_only::INTERFACE_RECORD.as_bytes()).ok_or(Failure::Unproven)?;
    let mut decoded = loaded.decode_notes().ok_or(Failure::Unproven)?;
    let notes = (0..decoded.counts.notes)
        .map(|_| decoded.cursor.next_note())
        .collect::<Option<Vec<_>>>()
        .ok_or(Failure::Unproven)?;
    let mut amended = Vec::new();
    for _ in 0..decoded.counts.misses {
        let miss = decoded.cursor.next_path().ok_or(Failure::Unproven)?.path;
        if !miss.starts_with(null_only::INTERFACE_RECORD) {
            continue;
        }
        let (library, detail, interface) = record::parse(miss).ok_or(Failure::Unproven)?;
        let note = notes
            .iter()
            .find(|note| note.path.len() == library.len() && note.path == library)
            .ok_or(Failure::Unproven)?;
        amended.extend(changed(note, (detail, interface), chroot).ok_or(Failure::Unproven)?);
    }
    if amended.is_empty() {
        return Err(Failure::Unproven);
    }
    write(path, loaded, &amended)
}

/// The new fields of a library's note if its file is another one now. The outer None says that its
/// interface is another too, or cannot be told.
fn changed(
    note: &CacheNoteView<'_>,
    (detail, interface): (bald_dso_interface::Detail, u128),
    chroot: Option<&Path>,
) -> Option<Option<Amended>> {
    let path = bald_chroot::resolve(chroot, Path::new(note.path));
    let (metadata, identity) = stat_path(&path)?;
    let time = bald_input_generation_note::path_note(&path, &metadata);
    // A note without a stamp is of a file written just before the link. If its size and time are the
    // same, its contents most likely are: the comparison that follows this one tells.
    if identity.size == note.size && time.mtime_ns == note.mtime_ns && (note.stamp == 0 || time.stamp == note.stamp) {
        return Some(None);
    }
    if !metadata.is_file() {
        return None;
    }
    // The bytes compared are those of one file that stood still while they were read. If it is replaced
    // now, its times are not the ones written below, and the comparison that follows sees that.
    let (data, time) = read_stable_patch_candidate(path.to_str()?, identity, LARGEST)?;
    if bald_dso_interface::hash(&data, detail)? != interface {
        return None;
    }
    Some(Some(Amended {
        size: (note.size_field_offset, data.len() as u64),
        time: (note.mtime_field_offset, time),
        hash: (note.content_hash_field_offset, probe_hash(&data)),
    }))
}

/// Write `amended` to the file that `loaded` came from. A cache whose notes do not match their check
/// proves nothing, so one written in part leads to a full link.
fn write(path: &Path, loaded: &Loaded<'_>, amended: &[Amended]) -> Result<(), Failure> {
    let mut notes = loaded.notes.to_vec();
    let mut writes: Vec<(usize, Vec<u8>)> = Vec::with_capacity(4 * amended.len());
    for one in amended {
        writes.push((one.size.0, one.size.1.to_le_bytes().to_vec()));
        writes.push((one.time.0, one.time.1.mtime_ns.to_le_bytes().to_vec()));
        writes.push((note_stamp_field_offset(one.time.0), one.time.1.stamp.to_le_bytes().to_vec()));
        writes.push((one.hash.0, one.hash.1.to_le_bytes().to_vec()));
    }
    for (offset, bytes) in &writes {
        let at = offset.checked_sub(loaded.notes_off).ok_or(Failure::DoesNotFit)?;
        notes
            .get_mut(at..at.checked_add(bytes.len()).ok_or(Failure::DoesNotFit)?)
            .ok_or(Failure::Unproven)?
            .copy_from_slice(bytes);
    }
    let file = open_loaded_cache(path, loaded.file).ok_or(Failure::Unproven)?;
    for (offset, bytes) in &writes {
        write_all_at(&file, bytes, *offset as u64).map_err(|_| Failure::Io)?;
    }
    let check = CacheHeader::notes_check_patch(&notes);
    write_all_at(&file, check.bytes(), check.offset() as u64).map_err(|_| Failure::Io)
}
