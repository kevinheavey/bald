//! Patch a WebAssembly output in place when only function bodies and data
//! payloads changed (`crates/bald-wasm/README.md`, "Relinks").
use bald_wasm_incr_state::stamp::OutputStamp;
pub mod build_id;
mod map;
mod reflow;
mod window;

use bald_fast_relink_plan::{ChangedInput, ForeignChanges};
use bald_input_cache_state::CacheCommit;
use bald_input_load::InputContext;
use bald_wasm_incr_fingerprint::{code_relocations, content, definitions, padded, slot, structure_for, windows};
use bald_wasm_incr_snapshot::{
    Change, ChunkRecord, CodeRecord, FileKind, FileRecord, MemberKind, ObjectRecord, Place, Stored, path_beside,
};
use bald_wasm_object::object::{Chunk, Object, Reloc};
use bald_wasm_options::Options;
use window::Window;

/// Output bytes to write: (file offset, bytes).
type Writes = Vec<(u64, Vec<u8>)>;

/// Patch the output for `changes` and commit the cache, or say why the
/// link must run in full. Nothing is written unless every change is proven.
/// A supplied map must describe the old output. Prepare its replay before
/// changing the image, keeping the old report available for rollback.
pub fn patch<T>(
    par: &bald_par::Par,
    context: &InputContext<'_>,
    cache: CacheCommit<'_>,
    opts: &Options,
    changes: &ForeignChanges,
    map: Option<&[u8]>,
    prepare_report: impl FnOnce(Option<&[u8]>) -> Result<T, String>,
) -> Result<T, bald_relink_reason::Decline> {
    let cache_path = cache.cache_path().ok_or_else(|| String::from("no relink cache"))?;
    let snapshot_path = path_beside(cache_path);
    let mut bytes = Stored::read(&snapshot_path).ok_or("no patch snapshot")?;
    let payload_size = bytes.payload_size();
    let mut snapshot = bytes.view_for_patch(par).ok_or("no patch snapshot")?;
    shared_output(&opts.module.output, cache_path)?;
    let mut file = std::fs::OpenOptions::new()
        .read(true)
        .write(true)
        .open(&opts.module.output)
        .map_err(|_| String::from("the output cannot be opened"))?;
    let stat = bald_output_stat::stat_output_file(&file).ok_or("the output cannot be read")?;
    let identity = OutputStamp::new(stat.identity, stat.change_ns);
    // rustc deletes its output before each link; the proof put the kept copy
    // back, the cached output's bytes as a new file.
    let restored = bald_output_retain::restored(cache.read(), &opts.module.output)
        && (identity.identity.size, identity.identity.mtime_ns)
            == (snapshot.output.identity.size, snapshot.output.identity.mtime_ns);
    let named_spare = || {
        let [size, mtime, inode, device, ctime] = snapshot.output.words();
        cfg!(target_os = "linux")
            && bald_input_cache_io::spare_note::moved_by_spare(cache_path, [inode, device, size, mtime, ctime], &stat)
    };
    if identity != snapshot.output && !restored && !named_spare() {
        return Err("the patch snapshot describes another output".into());
    }
    let mut writes = Writes::new();
    let mut bodies = std::collections::BTreeMap::new();
    let mut fields = bald_wasm_incr_reframe::Fields::new();
    let mut patch = Patch {
        opts,
        output: Window::new(&file, identity.identity.size),
        writes: &mut writes,
        bodies: &mut bodies,
        fields: &mut fields,
        offsets: snapshot.offsets,
        deltas: Vec::new(),
        reframe: false,
        member_changed: false,
        members: Vec::new(),
    };
    for changed in &changes.files {
        let mut found = false;
        for record in (snapshot.files.iter_mut()).filter(|file| file.path == changed.cache_path) {
            found = true;
            patch_file(par, context, &mut patch, record, changed)?;
        }
        if !found {
            return Err("a changed input is not one the snapshot recorded".into());
        }
    }
    let renamed = changes.cache.rename.as_ref().map_or(&[][..], |rename| &rename.renamed[..]);
    // A patch of a loose object often changes just the output stamp.
    let old_output = snapshot.output;
    let Patch { reframe, deltas, member_changed, members, mut output, .. } = patch;
    let before = bald_input_cache_io::stat_path(&opts.module.output).map(|(_, id)| (id.size, id.mtime_ns));
    let tail = if reframe && opts.reserves_room() && map.is_none() && !snapshot.code_offsets && deltas.is_empty() {
        bald_wasm_incr_reframe::tail::plan(&mut &file, identity.identity.size, &bodies, snapshot.offsets, |name| {
            reflow::known(name, &snapshot.customs)
        })
    } else {
        None
    };
    let (reframed, next) = if let Some(tail) = tail {
        for member in snapshot.files.iter_mut().flat_map(|f| &mut f.members) {
            let MemberKind::Linked(object) = &mut member.kind else { continue };
            for code in &mut object.code {
                if let Place::At(at) = &mut code.chunk.place
                    && let Some(next) = tail.moved(*at)
                {
                    (*at, code.span) = next;
                }
            }
        }
        writes.extend(tail.writes);
        snapshot.rename(renamed);
        (
            reflow::Reflow { size: identity.identity.size, map: None },
            Some(snapshot.changed_files_with_size(payload_size)),
        )
    } else if reframe || !deltas.is_empty() {
        let mut snapshot = snapshot.expand();
        for (i, delta) in deltas {
            snapshot.offsets[i].delta = delta;
        }
        let frame = reflow::finish(&mut file, &mut snapshot, bodies, &mut writes, fields, opts, map)?;
        snapshot.rename(renamed);
        (frame, Some(Change::Reflow(snapshot)))
    } else {
        // The bodies are distinct and in output order. Only compare after
        // ruling out reflow, which must check every recorded placement.
        for (at, body) in bodies {
            if output.differs(at, &body)? {
                writes.push((at, body));
            }
        }
        let next = (member_changed || !renamed.is_empty() || !fields.is_empty()).then(|| {
            snapshot.rename(renamed);
            snapshot.changed_files_with_size(payload_size)
        });
        (reflow::Reflow { size: identity.identity.size, map: None }, next)
    };
    // Drop the read lock now on the common stamp-only path. Updating
    // records needs the validated table until the new stamp is known.
    let next = next.map(|change| (bytes, change));
    let output_size = reframed.size;
    if writes.iter().any(|(at, bytes)| at.saturating_add(bytes.len() as u64) > output_size) {
        return Err("a patch lies outside the output".into());
    }
    // A `-r` output carries its build ID last too, hashed over the whole
    // image like a final link's; `refresh` checks the recorded section.
    if let Some(id) = &opts.build_id {
        build_id::refresh(id, &mut file, &mut writes, output_size)?;
    }
    let report = prepare_report(reframed.map.as_deref())?;
    write_staged(par, cache, &opts.module.output, file, &writes, output_size)?;
    let dirty: Vec<_> = (writes.iter()).map(|(at, bytes)| *at as usize..*at as usize + bytes.len()).collect();
    bald_fast_relink_commit::commit_foreign(par, cache, changes, &dirty);
    if let Some(before) = before {
        bald_wasm_replace_state::follow_members(cache_path, before, &opts.module.output, members);
    }
    // The snapshot names the output as the commit left it.
    match (bald_output_stat::stat_output(&opts.module.output), next) {
        (Some(stat), None) => {
            let after = OutputStamp::new(stat.identity, stat.change_ns);
            bald_wasm_incr_snapshot::follow(&snapshot_path, old_output, after, &[]);
        }
        (Some(stat), Some((bytes, change))) => {
            let after = OutputStamp::new(stat.identity, stat.change_ns);
            if bytes.save(&snapshot_path, after, change).is_none() {
                let _ = std::fs::remove_file(&snapshot_path);
            }
        }
        (None, next) => {
            drop(next);
            let _ = std::fs::remove_file(&snapshot_path);
        }
    }
    Ok(report)
}

/// Write the proven patch into the output, then publish and stamp it. The
/// output is staged at its working file first (see `bald_output_stage`), so
/// a patch interrupted outright leaves no torn file at `path`; a failed one
/// rolls back, removing the working file, and the fallback full link writes
/// a fresh output.
pub fn write_staged(
    par: &bald_par::Par,
    cache: CacheCommit<'_>,
    path: &std::path::Path,
    file: std::fs::File,
    writes: &[(u64, Vec<u8>)],
    size: u64,
) -> Result<(), String> {
    if let Some(cache) = cache.cache_path() {
        bald_output_retain::release_spare(path, cache);
    }
    let transaction = bald_output_io::OutputTransaction::default();
    // On Windows the kept copy is a hard link of the output, and so is
    // cargo's uplift of an output that rustc deleted and the copy restored.
    let mut names: Vec<_> = cache.cache_path().map(bald_output_retain::path_beside).into_iter().collect();
    if bald_output_retain::restored(cache.read(), path) {
        names.extend(bald_default_cache::cargo_uplift(path));
    }
    let names: Vec<_> = names.iter().map(std::path::PathBuf::as_path).collect();
    // Created as wasm-ld creates it: see `bald_wasm_output::temporary`.
    let mode = bald_output_io::OutputMode::Executable;
    bald_output_io::stage_for_patch_among(path, &file, &transaction, mode, &names)
        .map_err(|error| format!("the output cannot be staged: {error}"))?;
    bald_output_patch_write::write_ranges(&file, writes.iter().map(|(at, bytes)| (*at, bytes.as_slice())), Some(size))
        .map_err(|_| String::from("the output cannot be written"))?;
    drop(file);
    bald_input_cache_store::settle_written(cache, transaction.resolve(path));
    let committed =
        transaction.commit(par).map_err(|failure| format!("the output cannot be published: {}", failure.error))?;
    // The commit of the cache touches an output that is not settled yet.
    bald_wasm_options::remove_superseded(committed);
    Ok(())
}

/// What patching reads and accumulates: the old output, and the writes.
struct Patch<'a, 'file> {
    opts: &'a Options,
    output: Window<'file>,
    writes: &'a mut Writes,
    bodies: &'a mut std::collections::BTreeMap<u64, Vec<u8>>,
    fields: &'a mut bald_wasm_incr_reframe::Fields,
    offsets: bald_wasm_incr_state::offsets::Encoded<'a>,
    deltas: Vec<(usize, i64)>,
    reframe: bool,
    member_changed: bool,
    members: Vec<(String, u64, u64)>,
}

fn patch_file(
    par: &bald_par::Par,
    context: &InputContext<'_>,
    patch: &mut Patch<'_, '_>,
    record: &mut FileRecord,
    changed: &ChangedInput,
) -> Result<(), String> {
    match record.kind {
        FileKind::Opaque => Err("a changed input is a library, stub list or thin archive, or was given twice".into()),
        FileKind::Object => {
            let [member] = record.members.as_mut_slice() else {
                return Err("a changed object has no record".into());
            };
            patch_member(patch, &mut member.kind, &changed.path, changed.data)
        }
        FileKind::Archive => {
            if !changed.data.starts_with(bald_ar::ARCHIVE_MAGIC) {
                return Err("a changed archive is no longer an archive".into());
            }
            // The link named members for its whole life; so does this.
            let name: &'static str = Box::leak(changed.path.clone().into_boxed_str());
            let members = bald_input_archive::parse_archive_with_unique_names_serial(par, context, name, changed.data)
                .map_err(|_| String::from("a changed archive does not parse"))?;
            if members.len() != record.members.len() {
                return Err("a changed archive gained or lost members".into());
            }
            for (member, recorded) in members.iter().zip(&mut record.members) {
                // Members are named with their offset; an earlier member
                // changing size moves a member without renaming it. rustc's
                // units carry a per-build suffix (`stable_input_name`).
                let stable = |unique| {
                    let member = member_name(name, unique);
                    bald_input_name::stable_input_name(member.strip_suffix(')').unwrap_or(member))
                };
                if stable(member.name) != stable(&recorded.name) {
                    return Err("a changed archive's members were renamed or reordered".into());
                }
                // A patch keeps the map, which names members in full.
                if patch.opts.map.is_some() && member_name(name, member.name) != member_name(name, &recorded.name) {
                    return Err("a changed archive's members were renamed, and the map names them".into());
                }
                let now = bald_input_fingerprint::probe_hash(member.data);
                if now != 0 && now == recorded.content {
                    continue;
                }
                patch_member(patch, &mut recorded.kind, member.name, member.data)?;
                if recorded.content != now {
                    patch.member_changed = true;
                    if matches!(recorded.kind, MemberKind::Linked(_)) {
                        let unit = bald_input_name::stable_input_name(&recorded.name);
                        patch.members.push((unit.into_owned(), recorded.content, now));
                    }
                    recorded.content = now;
                }
            }
            Ok(())
        }
    }
}

/// A member's name within `archive`, without the offset its unique name
/// (`archive(at OFFSET:member)`) carries.
fn member_name<'n>(archive: &str, unique: &'n str) -> &'n str {
    unique
        .strip_prefix(archive)
        .and_then(|rest| rest.strip_prefix("(at "))
        .and_then(|rest| rest.split_once(':'))
        .filter(|(offset, _)| offset.bytes().all(|b| b.is_ascii_digit()))
        .map_or(unique, |(_, member)| member)
}

fn patch_member(patch: &mut Patch<'_, '_>, kind: &mut MemberKind, name: &str, data: &[u8]) -> Result<(), String> {
    match kind {
        MemberKind::Unlinked { definitions: recorded } => {
            if definitions(name, data) != *recorded || *recorded == u64::MAX {
                return Err("an input the link left out now defines other symbols".into());
            }
        }
        MemberKind::Linked(object) => {
            let parsed = bald_wasm_parse::parse::parse_for_link(patch.opts, name.to_owned(), data)
                .map_err(|_| String::from("a changed object does not parse"))?;
            patch_object(patch, object, &parsed)?;
        }
    }
    Ok(())
}

fn patch_object(patch: &mut Patch<'_, '_>, record: &mut ObjectRecord, object: &Object<'_>) -> Result<(), String> {
    if record.structure == 0 {
        return Err("a changed object is of a kind a patch cannot rewrite".into());
    }
    if structure_for(object, patch.opts) != record.structure
        || object.code.len() != record.code.len()
        || object.data.len() != record.data.len()
    {
        return Err("a changed object's symbols, relocations or data sizes changed".into());
    }
    let padded = padded(object, patch.opts.incremental && !patch.opts.relocatable());
    for (index, (chunk, recorded)) in object.code.iter().zip(&mut record.code).enumerate() {
        patch_code(patch, object, index, chunk, recorded, &record.segments, padded)?;
    }
    for (index, (chunk, recorded)) in object.data.iter().zip(&mut record.data).enumerate() {
        patch_chunk(patch, object, index, chunk, recorded)?;
    }
    Ok(())
}

/// Rewrite a function's span in the output: its new bytes, filled up
/// to its span (`fill_slot`), and each relocated field's old output
/// bytes moved to where the field now is. Wasm code relocations do not
/// depend on their position, so what the link wrote for one still holds.
fn patch_code(
    patch: &mut Patch<'_, '_>,
    object: &Object<'_>,
    index: usize,
    chunk: &Chunk<'_>,
    recorded: &mut CodeRecord,
    segments: &bald_wasm_incr_state::segments::Plan,
    padded: bool,
) -> Result<(), String> {
    let output = match recorded.chunk.place {
        Place::Dead => {
            if bald_wasm_incr_fingerprint::direct_call_relocations(object, chunk) != recorded.relocations {
                return Err("a collected function's direct-call relocations changed".into());
            }
            return Ok(());
        }
        Place::Fixed if content(object, chunk) == recorded.chunk.content => return Ok(()),
        Place::Fixed => {
            return Err(format!("changed code in {} is rewritten by the link, not copied", object.name));
        }
        Place::At(output) => output,
    };
    let (rewritten, location) = segments.rewrite(object, index, chunk.bytes).map_err(|e| e.to_string())?;
    let bytes = rewritten.as_ref();
    let len = bytes.len() as u64;
    let span = if padded { slot(len) } else { len };
    // Only rewritten bodies can change a span, field position or mapped
    // addend. Check them here instead of searching every body in the image.
    patch.reframe |= span != recorded.span;
    for (i, reference) in patch.offsets.targeting(output) {
        // A padded body moves no bytes, so another delta is a debug range's
        // end, which covers the slot (`bald_wasm_incr_fingerprint::debug_offset`).
        let delta = if reference.addend < 0 {
            reference.addend
        } else if padded && reference.delta != reference.addend {
            i64::try_from(span).map_err(|_| "a span is too large")?
        } else {
            i64::try_from(location.address(reference.addend).map_err(|e| e.to_string())?)
                .map_err(|_| "function addend overflow")?
        };
        if delta != reference.delta {
            patch.deltas.push((i, delta));
        }
    }
    let moved: Vec<_> = object.relocs(chunk).iter().collect();
    if code_relocations(object, index, chunk) != recorded.relocations || moved.len() != recorded.offsets.len() {
        return Err(format!("a function's relocations in {} changed", object.name));
    }
    let span = usize::try_from(span).map_err(|_| String::from("a span is too large"))?;
    if bytes.last() != Some(&0x0b) {
        return Err(format!("a function in {} does not end", object.name));
    }
    let mut body = vec![0; span];
    body[..bytes.len()].copy_from_slice(bytes);
    bald_wasm_incr_fingerprint::fill_slot(&mut body, bytes.len());
    for (relocation, old) in moved.iter().zip(&mut recorded.offsets) {
        use bald_wasm_incr_reframe::{BodyOffset, Field, OldBody, OldField};
        let current = location
            .address(relocation.offset as i64)
            .and_then(|n| u32::try_from(n).map_err(Into::into))
            .map_err(|e| e.to_string())?;
        let at = output.checked_add(u64::from(*old)).ok_or("relocation offset overflow")?;
        if *old != current {
            // Only relocation tables and function-offset bindings record
            // this field's position outside the body's own snapshot row.
            // Keep the mapping in case a later body changes its span.
            patch.reframe |= patch.opts.emit_relocs || patch.opts.relocatable() || matches!(relocation.kind, 8 | 22);
            patch.fields.insert(OldField(at), Field { body: OldBody(output), offset: BodyOffset(u64::from(current)) });
            *old = current;
        }
        let width = Reloc::width_for(relocation.kind);
        let field = patch.output.read(at, width)?;
        body.get_mut(current as usize..current as usize + width)
            .ok_or_else(|| String::from("a relocation lies outside its function"))?
            .copy_from_slice(field);
    }
    if patch.bodies.insert(output, body).is_some() {
        return Err("ambiguous function placement".into());
    }
    Ok(())
}

/// Copy a changed chunk's bytes into place, leaving each relocated field's
/// output bytes: those hold what the link made of the relocation, which is
/// unchanged.
fn patch_chunk(
    patch: &mut Patch<'_, '_>,
    object: &Object<'_>,
    index: usize,
    chunk: &bald_wasm_object::object::Chunk<'_>,
    recorded: &mut ChunkRecord,
) -> Result<(), String> {
    match recorded.place {
        Place::Dead => {}
        Place::Fixed => {
            if content(object, chunk) != recorded.content {
                return Err(format!("changed bytes in {} are in a chunk a patch cannot rewrite", object.name));
            }
        }
        Place::At(output) => {
            let bytes = chunk.bytes;
            let ranges = windows(object, chunk);
            // A newly zero-filled BSS contribution can remove a segment and
            // change the generated initializer and every later passive index.
            // Test the bytes a patch would actually leave, including retained
            // relocation fields, before accepting the old segment plan.
            if !patch.opts.relocatable()
                && !patch.opts.emit_relocs
                && !bytes.is_empty()
                && !chunk.tls
                && !object.runtime_data(index)
                && object.data_names[index].starts_with(".bss")
            {
                let mut at = 0;
                let mut zero = true;
                for &(start, end) in &ranges {
                    zero &= bytes[at..start].iter().all(|&b| b == 0);
                    if !zero {
                        break;
                    }
                    let field = output.checked_add(start as u64).ok_or("data relocation offset overflow")?;
                    zero &= patch.output.read(field, end - start)?.iter().all(|&b| b == 0);
                    at = end;
                }
                if zero && bytes[at..].iter().all(|&b| b == 0) {
                    return Err("a data contribution becomes zero-fill BSS".into());
                }
            }
            let mut at = 0;
            for (start, end) in ranges {
                if start > at {
                    patch.writes.push((output + at as u64, bytes[at..start].to_vec()));
                }
                at = at.max(end);
            }
            if at < bytes.len() {
                patch.writes.push((output + at as u64, bytes[at..].to_vec()));
            }
        }
    }
    Ok(())
}

/// After a null link moved the output's timestamp: the snapshot and the
/// re-place state follow it, each if it described the output as it was
/// (`before`).
pub fn follow_null(
    cache: CacheCommit<'_>,
    output: &std::path::Path,
    before: OutputStamp,
    renamed: &[(String, String)],
) {
    let Some(cache_path) = cache.cache_path() else {
        return;
    };
    let path = path_beside(cache_path);
    bald_wasm_replace_state::follow(cache_path, (before.identity.size, before.identity.mtime_ns), output);
    match bald_output_stat::stat_output(output) {
        Some(after) => {
            bald_wasm_incr_snapshot::follow(&path, before, OutputStamp::new(after.identity, after.change_ns), renamed);
        }
        None => {
            let _ = std::fs::remove_file(&path);
        }
    }
}

/// A patch writes the output in place, where a full link replaces it. Where
/// the file is also reachable some other way — a symlink to it, or other
/// hard links — writing in place would change those too. Only the spare
/// is removed before staging checks that the output has a single name.
fn shared_output(output: &std::path::Path, cache: &std::path::Path) -> Result<(), String> {
    #[cfg(not(unix))]
    let _ = cache;
    let metadata = std::fs::symlink_metadata(output).map_err(|_| String::from("the output cannot be read"))?;
    if metadata.file_type().is_symlink() {
        return Err("the output is a symlink".into());
    }
    #[cfg(unix)]
    if std::os::unix::fs::MetadataExt::nlink(&metadata) > 1 && !bald_output_retain::only_spare(output, cache, &metadata)
    {
        return Err("the output has other hard links".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_input_name::MetadataIdentity;

    #[cfg(target_os = "linux")]
    #[test]
    fn the_spare_does_not_hide_another_link_to_the_program() {
        let dir = tempfile::tempdir().unwrap();
        let (output, cache) = (dir.path().join("app"), dir.path().join("cache"));
        let spare = dir.path().join("cache.output.spare");
        let user = dir.path().join("copy");
        std::fs::write(&output, b"old").unwrap();
        std::fs::hard_link(&output, &spare).unwrap();
        shared_output(&output, &cache).unwrap();
        std::fs::hard_link(&output, &user).unwrap();
        assert!(shared_output(&output, &cache).is_err());
        bald_output_retain::release_spare(&output, &cache);
        assert!(!spare.exists());
        assert!(shared_output(&output, &cache).is_err());
        assert_eq!(std::fs::read(user).unwrap(), b"old");
    }

    fn output(name: &str) -> (std::path::PathBuf, MetadataIdentity) {
        let path = std::env::temp_dir().join(format!("bald-wasm-patch-{name}-{}", std::process::id()));
        std::fs::write(&path, b"\0asm-old-bytes").unwrap();
        // With the mode a full link creates it with, which a patch requires.
        #[cfg(unix)]
        std::fs::set_permissions(
            &path,
            std::os::unix::fs::PermissionsExt::from_mode(bald_output_stage::output_mode(true)),
        )
        .unwrap();
        let identity = bald_input_cache_io::stat_path(&path).unwrap().1;
        (path, identity)
    }

    #[test]
    fn a_patch_that_cannot_be_written_leaves_no_output() {
        let (path, _) = output("refused");
        // A descriptor that refuses writes fails the patch partway.
        let file = std::fs::File::open(&path).unwrap();
        let writes = vec![(5, b"new".to_vec())];
        let disabled = bald_input_cache_state::CacheHandles::new(None).commit();
        // Staged, then refused at the first write.
        assert_eq!(
            bald_test_support_par::par(|par| write_staged(
                par,
                disabled,
                &path,
                file,
                &writes,
                b"\0asm-new-bytes".len() as u64
            )),
            Err(String::from("the output cannot be written"))
        );
        // The output's storage was reused: no output, and no working file.
        assert!(!path.exists());
        let working = bald_output_stage::working_path_of(&path, std::process::id());
        assert!(!working.unwrap().exists());
    }

    #[test]
    fn a_written_patch_keeps_the_output() {
        let (path, _) = output("written");
        let file = std::fs::OpenOptions::new().write(true).open(&path).unwrap();
        let writes = vec![(5, b"new".to_vec())];
        let disabled = bald_input_cache_state::CacheHandles::new(None).commit();
        bald_test_support_par::par(|par| {
            write_staged(par, disabled, &path, file, &writes, b"\0asm-new-bytes".len() as u64)
        })
        .unwrap();
        assert_eq!(std::fs::read(&path).unwrap(), b"\0asm-new-bytes");
        std::fs::remove_file(&path).unwrap();
    }
}
