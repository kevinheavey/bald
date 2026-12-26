#![cfg(any(unix, windows))]
use bald_fast_relink_plan::{ChangedInput, ForeignChanges};
use bald_input_fingerprint::UNKNOWN_CONTENT_HASH;
use bald_input_load::InputContext;
use bald_macho_incr_image::image::read_exact_at;
use bald_macho_input::MachoObject;
use bald_macho_patch_pages::{EarlyBody, OutputImage, Pages, Prepared, Signed};
use bald_macho_patch_saved::{Edit, Saved};
use bald_macho_patch_snapshot::fingerprint::{
    can_omit_member_hash, content, raw_bytes, structure, supported, window_bytes, windows,
};
use bald_macho_patch_snapshot::loading::Loading;
use bald_macho_patch_snapshot::record::{member_name, selection_digest};
use bald_macho_patch_snapshot::{DebugName, FileRecord, MemberRecord, ObjectRecord, Snapshot, path_beside};
use rayon::prelude::*;
use std::path::Path;

/// Old and new names.
pub type NamePairs = Vec<(String, String)>;

/// The patch and private body can only be consumed together.
///
/// ```compile_fail,E0616
/// use bald_macho_patch_proof::Plan;
/// fn swap<'a, T>(a: &mut Plan<'a, T>, b: &mut Plan<'a, T>) {
///     std::mem::swap(&mut a.prepared, &mut b.prepared);
/// }
/// ```
pub struct Plan<'input, T> {
    patch: Patch<'input>,
    prepared: Option<Prepared<T>>,
}

pub struct Adopted {
    pub file: std::fs::File,
    pub remaining: (usize, usize),
}

impl<'input, T> Plan<'input, T> {
    pub fn patch(&self) -> &Patch<'input> {
        &self.patch
    }

    /// Only adoption of this plan's body permits skipping its data pages.
    pub fn adopt<E>(
        self,
        adopt: impl FnOnce(T) -> Result<std::fs::File, E>,
    ) -> Result<(Patch<'input>, Option<Adopted>), E> {
        let adopted = match self.prepared {
            Some(Prepared { artifact, remaining }) => Some(Adopted { file: adopt(artifact)?, remaining }),
            None => None,
        };
        Ok((self.patch, adopted))
    }
}

pub struct Patch<'input> {
    pub source: std::fs::File,
    pub snapshot: Snapshot,
    pub writes: Vec<(usize, std::borrow::Cow<'input, [u8]>)>,
    pub uuid: [u8; 16],
    pub code_limit: usize,
    pub zeros: Vec<(u64, u64)>,
    /// Inputs renamed by path, and archive members as `archive(member)`:
    /// incremental state also records their names.
    pub renamed: (NamePairs, NamePairs),
    /// Whether a literal nothing live uses changed: a link map lists it.
    pub literals: bool,
}

/// Prove a patch that uses the old output coordinates directly.
pub fn prove<'link, T>(
    par: &bald_par::Par,
    context: &InputContext<'link>,
    cache_path: &Path,
    output: &Path,
    changes: &ForeignChanges,
    early: Option<&EarlyBody<'_, T>>,
) -> Result<Plan<'link, T>, String> {
    prove_or_return::<false, T>(par, context, cache_path, output, changes, early).map_err(|(reason, _)| reason)
}

/// As [`prove`], and a refusal returns the snapshot as it was decoded,
/// which the general placer reads too: but for one the proof refuses past
/// the changed files, which it may have renamed or signed.
pub fn prove_or_return<'link, const RETAIN_MEMBER_HASHES: bool, T>(
    par: &bald_par::Par,
    context: &InputContext<'link>,
    cache_path: &Path,
    output: &Path,
    changes: &ForeignChanges,
    early: Option<&EarlyBody<'_, T>>,
) -> Result<Plan<'link, T>, (String, Option<Box<Snapshot>>)> {
    let mut snapshot = bald_macho_patch_snapshot_ahead::read(&path_beside(cache_path))
        .ok_or_else(|| (String::from("no patch snapshot"), None))?;
    let mut trial = Some(Saved::new(&mut snapshot));
    let proved = prove_with(par, context, output, changes, (RETAIN_MEMBER_HASHES, early), &mut trial);
    match (proved, trial) {
        (Ok(plan), _) => Ok(plan),
        (Err(reason), None) => Err((reason, None)),
        (Err(reason), Some(saved)) => {
            saved.restore();
            Err((reason, Some(Box::new(snapshot))))
        }
    }
}

fn prove_with<'link, T>(
    par: &bald_par::Par,
    context: &InputContext<'link>,
    output: &Path,
    changes: &ForeignChanges,
    (retain_member_hashes, early): (bool, Option<&EarlyBody<'_, T>>),
    trial: &mut Option<Saved<'_>>,
) -> Result<Plan<'link, T>, String> {
    let saved = trial.as_mut().expect("proof starts recoverable");
    let snapshot = saved.snapshot();
    let file = std::fs::OpenOptions::new()
        .read(true)
        .write(!cfg!(target_os = "macos"))
        .open(output)
        .map_err(|_| String::from("the output cannot be opened"))?;
    let loaded = context.cache_read().loaded().ok_or_else(|| String::from("no relink cache"))?;
    if snapshot.generation != loaded.generation {
        return Err("the patch snapshot describes another cache generation".into());
    }
    let incoming = changes.cache.rename.as_ref().map_or(&[][..], |rename| rename.renamed.as_slice());
    let renamed = snapshot
        .input_renames(loaded.notes, loaded.notes_off, incoming)
        .ok_or("the snapshot input positions do not match the cache")?
        .paths;
    let previous: rustc_hash::FxHashMap<_, _> = renamed.iter().map(|(old, new)| (new.as_str(), old.as_str())).collect();
    let output = bald_output_stat::stat_output_file(&file).ok_or_else(|| String::from("the output cannot be read"))?;
    // Retention restores the cache's validated image to a fresh inode.
    if !bald_input_cache_io::is_loaded_output(
        loaded,
        &output,
        changes.cache.output_restored,
        context.cache_read().cache_path(),
    ) {
        return Err("the output changed".into());
    }
    let image = OutputImage::read(&file).ok_or_else(|| String::from("the output is not a signed image bald wrote"))?;
    if image.uuid != snapshot.uuid {
        return Err("the patch snapshot describes another image".into());
    }
    let mut pages = Pages::new(&file, &image, changes.files.iter().all(|input| input.read_time.is_some()));
    // Debug-map object names to rewrite: archive members rustc renamed,
    // as `archive(member)` under the archive's old path.
    let mut member_renames = Vec::new();
    let mut literals = false;
    for changed in &changes.files {
        let original = previous.get(changed.path.as_str()).copied().unwrap_or(&changed.path);
        let index = (saved.snapshot().files.iter())
            .position(|file| file.path == original)
            .ok_or_else(|| String::from("a changed input is not an object or archive the snapshot recorded"))?;
        let record = saved.edit(index);
        patch_file(
            par,
            context,
            record,
            changed,
            &mut pages,
            (&mut member_renames, &mut literals),
            retain_member_hashes,
        )?;
    }
    let snapshot = trial.take().expect("proof still recoverable").pass();
    if !renamed.is_empty() || !member_renames.is_empty() {
        rename_debug_map(&file, &image, &renamed, &member_renames, &mut snapshot.debug_map, &mut pages)?;
        for file in &mut snapshot.files {
            if let Some((_, new)) = renamed.iter().find(|(old, _)| *old == file.path) {
                file.path.clone_from(new);
            }
        }
    }
    let Signed { writes, uuid, zeros, prepared, unsigned_hashes } = pages
        .sign(par, &image, early, &mut snapshot.unsigned_hashes)
        .ok_or_else(|| String::from("the output's signature cannot be updated"))?;
    if let Some(hashes) = unsigned_hashes {
        snapshot.unsigned_hashes = hashes;
    }
    // Byte patches and same-length renames keep every string where it was.
    if snapshot.debug_map.image == image.uuid {
        snapshot.debug_map.image = uuid;
    }
    let patch = Patch {
        source: file,
        snapshot: std::mem::take(snapshot),
        writes,
        uuid,
        code_limit: image.code_limit,
        zeros,
        renamed: (renamed, member_renames),
        literals,
    };
    Ok(Plan { patch, prepared })
}
fn patch_file<'link>(
    par: &bald_par::Par,
    context: &InputContext<'link>,
    mut record: Edit<'_, FileRecord>,
    changed: &ChangedInput,
    pages: &mut Pages<'_, 'link>,
    (member_renames, literals): (&mut Vec<(String, String)>, &mut bool),
    retain_member_hashes: bool,
) -> Result<(), String> {
    if !record.archive {
        let mut members = record.members_mut();
        if members.len() != 1 {
            return Err("a changed object has no record".into());
        }
        let mut member = members.next().expect("one member");
        if bald_macho_dylib_interface::is_dylib(changed.data) {
            if Loading::of(changed.data) != Some(member.loading) {
                return Err(bald_macho_dylib_interface::DYLIB_CHANGED.into());
            }
            member.set_content(changed.content_hash);
            return Ok(());
        }
        return patch_member(member, &changed.path, changed.data, changed.content_hash, pages, literals);
    }
    if !changed.data.starts_with(bald_ar::ARCHIVE_MAGIC) {
        return Err("a changed archive is no longer an archive".into());
    }
    // The archive parser names members for the life of the link.
    let name: &'static str = Box::leak(changed.path.clone().into_boxed_str());
    let data: &'static [u8] = changed.data;
    let members = bald_input_archive::parse_archive::<false>(par, context, name, data)
        .map_err(|_| String::from("a changed archive does not parse"))?;
    if members.len() != record.members.len() {
        return Err("a changed archive gained or lost members".into());
    }
    // Members match by codegen unit (`bald_rustc_unit_name`), in the order that placed them: a rustc rebuild
    // renames only each unit's per-invocation component, keeping its length.
    let now_names: Vec<String> = (members.iter()).map(|member| member_name(name, member.name)).collect();
    let pairs = bald_rustc_unit_name::match_units(
        record.members.iter().map(|member| member.name.as_str()),
        now_names.iter().map(String::as_str),
    );
    if (pairs.iter().enumerate()).any(|(index, &pair)| pair != Some(index)) {
        return Err("a changed archive's members were replaced or reordered".into());
    }
    // The general placer keeps member digests, which an ordinary snapshot may omit; the archive's hash noted most.
    let hash = bald_input_fingerprint::archive::member_hash(data, changed.content_hash);
    let content = |member: &[u8], kind: &_| match !retain_member_hashes && can_omit_member_hash(kind, member) {
        true => UNKNOWN_CONTENT_HASH,
        false => hash(member),
    };
    let contents: Vec<u64> =
        par.iter(&members).zip(par.iter(&record.members)).map(|(m, r)| content(m.data, &r.kind)).collect();
    for (((member, mut recorded), now), content) in
        members.iter().zip(record.members_mut()).zip(now_names).zip(contents)
    {
        if now != recorded.name {
            if now.len() != recorded.name.len() {
                return Err("a changed archive's member was renamed to another length".into());
            }
            let path = &changed.cache_path;
            member_renames.push((format!("{path}({})", recorded.name), format!("{path}({now})")));
            recorded.rename(now);
        }
        patch_member(recorded, member.name, member.data, content, pages, literals)?;
    }
    Ok(())
}

fn patch_member<'input>(
    mut record: Edit<'_, MemberRecord>,
    name: &str,
    data: &'input [u8],
    content: u64,
    pages: &mut Pages<'_, 'input>,
    literals: &mut bool,
) -> Result<(), String> {
    // Zero is unknown, never an equality proof, including two successive
    // ordinary archive patches whose large members were not hashed.
    if content != UNKNOWN_CONTENT_HASH && content == record.content {
        return Ok(());
    }
    if Loading::of(data) != Some(record.loading) {
        return Err("a changed input's architecture, Objective-C roots or autolink commands changed".into());
    }
    match record.object() {
        Err(symbols) => {
            // Selection reads only external names: the member stays out.
            if selection_digest(name, data, None) != Some(symbols) {
                return Err("an archive member the link left out now defines or needs other symbols".into());
            }
        }
        Ok(object) => {
            let parsed = bald_macho_input::parse_bytes(name.to_owned(), data)
                .map_err(|_| String::from("a changed object does not parse"))?;
            patch_object(object, &parsed, pages, literals)?;
        }
    }
    record.set_content(content);
    Ok(())
}

fn patch_object<'input>(
    mut record: Edit<'_, ObjectRecord>,
    object: &MachoObject<'input>,
    pages: &mut Pages<'_, 'input>,
    literals: &mut bool,
) -> Result<(), String> {
    let Some(recorded) = record.structure.filter(|_| supported(object)) else {
        return Err("a changed object is of a kind a patch cannot rewrite".into());
    };
    if structure(object) != recorded.get() || object.sections.len() != record.sections.len() {
        return Err("a changed object's symbols, relocations or section shapes changed".into());
    }
    for (section, mut recorded) in object.sections.iter().zip(record.sections_mut()) {
        // Placed plain bytes are compared with the validated output pages.
        // Zero never proves equality: retain hashes for derived/unplaced data.
        let now = if recorded.patchable && !recorded.atoms.is_empty() { 0 } else { content(object, section) };
        if now != 0 && now == recorded.content {
            continue;
        }
        *literals |= matches!(section.sect_type(), 2..=5 | 0xe);
        // These inputs feed generated tables even when they have no placed
        // atoms: compact unwind is consumed, frames may be pruned, and all
        // but the first Objective-C image-info record are coalesced away.
        // Their edits must run the corresponding planner and validation.
        if section.is_section(bald_macho_types::SectionKind::CompactUnwind)
            || section.is_section(bald_macho_types::SectionKind::EhFrame)
            || section.is_section(bald_macho_types::SectionKind::ObjcImageInfo)
        {
            return Err(format!("changed {} metadata needs regenerated tables", section.sectname));
        }
        let windows_now = window_bytes(object, section);
        // A section with no placed atoms (debug info, dead code) never
        // reaches the output.
        if !recorded.atoms.is_empty() {
            let place = || format!("{}({},{})", object.name, section.segname, section.sectname);
            if !recorded.patchable {
                return Err(format!("changed bytes in {} are in a section a patch cannot rewrite", place()));
            }
            if windows_now != recorded.windows {
                return Err(format!("changed bytes in {} are under a relocation or optimization hint", place()));
            }
            let bytes = raw_bytes(object, section);
            let windows = windows(object, section);
            let widest = windows.iter().map(|&(_, width)| width).max().unwrap_or(0);
            for atom in recorded.atoms.iter() {
                copy_atom(bytes, (&windows, widest), &atom, pages)?;
            }
        }
        recorded.update(now, windows_now);
    }
    Ok(())
}

/// The windows that can reach into `start..end`: they are sorted, and none
/// is wider than `widest`.
fn near(windows: &[(u64, u64)], widest: u64, (start, end): (u64, u64)) -> &[(u64, u64)] {
    let first = windows.partition_point(|&(offset, _)| offset + widest <= start);
    let windows = &windows[first..];
    &windows[..windows.partition_point(|&(offset, _)| offset < end)]
}

/// Copy an atom's bytes into place, leaving each window's output bytes:
/// those hold what the linker made of the relocation, which is unchanged.
fn copy_atom<'input>(
    bytes: &'input [u8],
    (windows, widest): (&[(u64, u64)], u64),
    atom: &bald_macho_incr_slots_state::atom_slots::AtomRecord,
    pages: &mut Pages<'_, 'input>,
) -> Result<(), String> {
    let end = atom.start + atom.size;
    let mut at = atom.start;
    let copy = |from: u64, to: u64, pages: &mut Pages<'_, 'input>| -> Result<(), String> {
        if from < to {
            let source = bytes
                .get(from as usize..to as usize)
                .ok_or_else(|| String::from("an atom lies outside its section"))?;
            pages
                .write_input((atom.output + from - atom.start) as usize, source)
                .ok_or_else(|| String::from("an atom lies outside the signed image"))?;
        }
        Ok(())
    };
    for &(offset, width) in near(windows, widest, (atom.start, end)) {
        if offset + width <= at {
            continue;
        }
        copy(at, offset.max(at), pages)?;
        at = (offset + width).min(end);
    }
    copy(at, end, pages)
}

/// Whether the output's debug map names an input `renamed` moves away: a
/// null link leaves the output as it is, so its `N_OSO` (and `N_SO`) paths
/// would keep the old names a full link no longer writes. An output that
/// cannot be read counts as naming them.
pub fn debug_map_names(output: &Path, renamed: &[(String, String)]) -> bool {
    const N_SO: u8 = 0x64;
    const N_OSO: u8 = 0x66;
    if renamed.is_empty() {
        return false;
    }
    let names = || -> Option<bool> {
        let file = std::fs::File::open(output).ok()?;
        let (symoff, nsyms, stroff, strsize) = OutputImage::read(&file)?.symtab;
        let mut symbols = vec![0u8; nsyms.checked_mul(16)?];
        read_exact_at(&file, &mut symbols, symoff as u64).ok()?;
        let mut strings = vec![0u8; strsize];
        read_exact_at(&file, &mut strings, stroff as u64).ok()?;
        let mut resolver = bald_macho_debug::OsoPathResolver::default();
        let old: rustc_hash::FxHashSet<Vec<u8>> = (renamed.iter())
            .flat_map(|(old, _)| {
                [Some(bald_input_file_name::restore(old.as_bytes()).into_owned()), resolver.resolve(old).ok()]
            })
            .flatten()
            .collect();
        Some(symbols.as_chunks::<16>().0.iter().any(|symbol| {
            let strx = u32::from_le_bytes([symbol[0], symbol[1], symbol[2], symbol[3]]) as usize;
            let name = strings.get(strx..).unwrap_or_default();
            // A path ends at its NUL, or at an archive member's '('.
            let path = &name[..(name.iter()).position(|&byte| byte == 0 || byte == b'(').unwrap_or(name.len())];
            matches!(symbol[4], N_SO | N_OSO) && old.contains(path)
        }))
    };
    names().unwrap_or(true)
}

/// Point the debug map at the renamed inputs. An `N_OSO` names each object
/// by its absolute path, an archive's as `archive(member)`; an `N_SO` names
/// an object without a DWARF source path by its name as given. A rename
/// keeps each one's length.
type NativeRenames = Vec<(Vec<u8>, Vec<u8>)>;

fn rename_debug_map(
    file: &std::fs::File,
    image: &OutputImage,
    renamed: &[(String, String)],
    member_renames: &[(String, String)],
    index: &mut bald_macho_patch_snapshot::DebugMap,
    pages: &mut Pages<'_, '_>,
) -> Result<(), String> {
    let mut resolver = bald_macho_debug::OsoPathResolver::default();
    let mut resolve = |pairs: &[(String, String)]| -> Result<NativeRenames, String> {
        (pairs.iter())
            .map(|(old, new)| {
                let old = resolver.resolve(old).map_err(|error| error.to_string())?;
                let new = resolver.resolve(new).map_err(|error| error.to_string())?;
                if old.len() == new.len() {
                    Ok((old, new))
                } else {
                    Err("a rename changes a debug map path's length".into())
                }
            })
            .collect()
    };
    let (paths, members) = (resolve(renamed)?, resolve(member_renames)?);
    let resolved = Renames::new(&paths, &members);
    let native = |pairs: &[(String, String)]| {
        pairs
            .iter()
            .map(|(old, new)| {
                (
                    bald_input_file_name::restore(old.as_bytes()).into_owned(),
                    bald_input_file_name::restore(new.as_bytes()).into_owned(),
                )
            })
            .collect::<Vec<_>>()
    };
    let (raw_paths, raw_members) = (native(renamed), native(member_renames));
    let raw = Renames::new(&raw_paths, &raw_members);
    let longest = resolved.longest.max(raw.longest);
    let (symoff, nsyms, stroff, strsize) = image.symtab;
    let end = stroff + strsize;
    // Finding the names reads the whole symbol table and every name; later
    // patches of this image's successors read only names a rename may change.
    if index.image != image.uuid {
        let mut symbols = vec![0u8; nsyms * 16];
        read_exact_at(file, &mut symbols, symoff as u64)
            .map_err(|_| String::from("the output's symbol table cannot be read"))?;
        index.names =
            bald_macho_patch_snapshot::debug_names::find(&symbols, stroff, end, |at, end| name_at(pages, at, end))
                .ok_or_else(|| String::from("the output's string table cannot be read"))?;
        index.image = image.uuid;
    }
    for entry in &mut index.names {
        let renames = if entry.at & 1 != 0 { &resolved } else { &raw };
        if !renames.may_apply(entry) {
            continue;
        }
        let at = usize::try_from(entry.at >> 1).map_err(|_| String::from("a debug-map name is out of range"))?;
        let len = (longest + 1).min(end.saturating_sub(at));
        let name = pages.peek(at, len).ok_or_else(|| String::from("the output's string table cannot be read"))?;
        for new in renames.apply(&name) {
            pages.write(at, new).ok_or_else(|| String::from("the output's string table cannot be written"))?;
            let now =
                name_at(pages, at, end).ok_or_else(|| String::from("the output's string table cannot be read"))?;
            (entry.whole, entry.path) = bald_macho_patch_snapshot::debug_names::name_hashes(&now);
        }
    }
    Ok(())
}

/// The NUL-terminated name at `at`, short of the string table's `end`.
fn name_at(pages: &Pages<'_, '_>, at: usize, end: usize) -> Option<Vec<u8>> {
    let mut len = 256;
    loop {
        let bytes = pages.peek(at, len.min(end.saturating_sub(at)))?;
        if let Some(nul) = bytes.iter().position(|&byte| byte == 0) {
            return Some(bytes[..nul].to_vec());
        }
        if at + len >= end {
            return Some(bytes);
        }
        len *= 4;
    }
}

/// Old and new object names: whole archive-member names, spelled under the
/// archive's old path, and input paths.
struct Renames<'a> {
    members: rustc_hash::FxHashMap<&'a [u8], &'a [u8]>,
    paths: rustc_hash::FxHashMap<&'a [u8], &'a [u8]>,
    longest: usize,
    /// `name_hashes` of the old names, which say what `apply` may change.
    hashes: (rustc_hash::FxHashSet<u64>, rustc_hash::FxHashSet<u64>),
}

impl<'a> Renames<'a> {
    fn new(paths: &'a [(Vec<u8>, Vec<u8>)], members: &'a [(Vec<u8>, Vec<u8>)]) -> Self {
        let map = |pairs: &'a [(Vec<u8>, Vec<u8>)]| {
            (pairs.iter()).map(|(old, new)| (old.as_slice(), new.as_slice())).collect::<rustc_hash::FxHashMap<_, _>>()
        };
        Self {
            members: map(members),
            paths: map(paths),
            longest: (paths.iter().chain(members)).map(|(old, _)| old.len()).max().unwrap_or(0),
            hashes: (
                members.iter().map(|(old, _)| bald_input_fingerprint::probe_hash(old)).collect(),
                paths.iter().map(|(old, _)| bald_input_fingerprint::probe_hash(old)).collect(),
            ),
        }
    }

    /// Whether `apply` may change the name `name` records: a whole member
    /// name or a path one of the renames spells.
    fn may_apply(&self, name: &DebugName) -> bool {
        self.hashes.0.contains(&name.whole) || self.hashes.1.contains(&name.path)
    }

    /// What to write over the start of `name` (read up to its NUL), in
    /// order: a renamed member's whole name, then a renamed path, which ends
    /// at the string's end or at an archive member's '('.
    fn apply(&self, name: &[u8]) -> impl Iterator<Item = &'a [u8]> {
        let whole = name.iter().position(|&byte| byte == 0).unwrap_or(name.len());
        let path = (name.iter()).position(|&byte| byte == 0 || byte == b'(').unwrap_or(name.len());
        (self.members.get(&name[..whole]).copied().into_iter()).chain(self.paths.get(&name[..path]).copied())
    }
}

#[cfg(test)]
mod tests;
