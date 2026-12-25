//! Prove regular ELF archive edits against ordered membership and object
//! fingerprints. The archive index is deliberately irrelevant: ELF expands
//! all members and resolves them itself. Thin archives remain separate files.

pub mod resize;
mod thin;

use bald_input_cache_check::{blob_check, rewritten_blob_check};
use bald_input_cache_format::{CacheEntryRecord, Loaded};
use bald_input_cache_patch::{CachedPatch, PatchCandidate, PatchFile, PatchMode};
use bald_input_cache_records::Record;
use bald_input_fingerprint::probe_hash;
use bald_input_name::NoteTime;
use bald_input_note::Note;
use bald_input_patch_bytes::InputBytes;
use rayon::prelude::{IndexedParallelIterator as _, ParallelIterator as _};
use rustc_hash::FxHashSet;
use std::sync::Arc;

struct Member<'a> {
    name: &'a str,
    offset: usize,
    data: &'a [u8],
}

/// The members of a regular archive, each under a name no other has. A
/// library of objects from several directories holds members of one name
/// (`a/util.o` and `b/util.o`): the second of a name is `util.o#2` here, the
/// third `util.o#3`, in archive order, and the cache keeps each under that.
/// None for an archive that names a member as another's told-apart name is.
fn members(data: &[u8]) -> Option<Vec<Member<'_>>> {
    data.strip_prefix(bald_ar::ARCHIVE_MAGIC)?;
    let mut result = Vec::new();
    let mut long = &[][..];
    let mut names: rustc_hash::FxHashMap<&str, u32> = rustc_hash::FxHashMap::default();
    let mut at = 8;
    while at < data.len() {
        let member = bald_ar::Header::at(data, at).ok()?.regular_member(data, &mut long)?;
        if let Some(name) = member.name {
            let name = std::str::from_utf8(name).ok()?;
            if !name.starts_with("__.SYMDEF") {
                if name.is_empty() {
                    return None;
                }
                let count = names.entry(name).or_insert(0);
                *count += 1;
                let name = if *count == 1 { name } else { told_apart(name, *count) };
                result.push(Member { name, offset: member.offset, data: member.data });
            }
        }
        at = member.next;
    }
    let mut unique = FxHashSet::default();
    result.iter().all(|member| unique.insert(member.name)).then_some(result)
}

/// The name of the `count`th member called `name`.
fn told_apart(name: &str, count: u32) -> &'static str {
    kept(format!("{name}#{count}"))
}

/// `text` for as long as the process lives: the names and paths of members
/// told apart are few, and each is kept once.
fn kept(text: String) -> &'static str {
    static KEPT: bald_par::Mutex<Option<FxHashSet<&'static str>>> = bald_par::Mutex::new(None);
    KEPT.with(|kept| {
        let kept = kept.get_or_insert_with(FxHashSet::default);
        match kept.get(text.as_str()) {
            Some(&text) => text,
            None => {
                let text: &'static str = text.leak();
                kept.insert(text);
                text
            }
        }
    })
}

/// Give each record of a member whose name an earlier member of its
/// archive has the path its told-apart name makes (`members`): otherwise
/// the cache keeps one record for both. One the link took alone is told
/// apart too, or a patch would read the first such member in its place.
pub fn tell_apart<'a>(notes: &[Note<'a>], records: &mut [Record<'a>]) {
    let archives: Vec<&Note<'a>> = notes.iter().filter(|note| note.data.starts_with(bald_ar::ARCHIVE_MAGIC)).collect();
    let mut listed: rustc_hash::FxHashMap<usize, Option<Vec<Member<'a>>>> = rustc_hash::FxHashMap::default();
    for record in records.iter_mut().filter(|record| record.path.ends_with(')')) {
        let at = record.data.as_ptr() as usize;
        let within = |note: &&Note<'a>| {
            let start = note.data.as_ptr() as usize;
            start <= at && at < start + note.data.len()
        };
        let Some(archive) = archives.iter().position(within) else {
            continue;
        };
        let members = listed.entry(archive).or_insert_with(|| members(archives[archive].data));
        // (An archive's members are in the order of their bytes.)
        let members = members.as_deref().unwrap_or_default();
        let member = members.binary_search_by_key(&at, |member| member.data.as_ptr() as usize).ok();
        // The first of a name keeps the path it had.
        if let (Some(member), Some((library, name))) = (member.map(|k| &members[k]), record.path.rsplit_once('('))
            && name.strip_suffix(')') != Some(member.name)
        {
            record.path = kept(format!("{library}({})", member.name));
        }
    }
}

/// A regular archive's members, metadata included: (name, bytes).
pub fn regular_members(data: &[u8]) -> Option<Vec<(&str, &[u8])>> {
    Some(members(data)?.into_iter().map(|m| (m.name, m.data)).collect())
}

/// Whether member `key`'s bytes `data` are the ones the cache recorded: an
/// in-place patch of it would change nothing.
/// The bytes live for the rest of the process, as a changed input's do:
/// a rebuilt library's members are gigabytes together, and are not copied.
pub fn member_unchanged(
    par: &bald_par::Par,
    loaded: &Loaded<'_>,
    output: &[u8],
    c: &PatchCandidate<'_>,
    key: &str,
    data: &'static [u8],
) -> bool {
    object(par, loaded, output, c, InputBytes::Lent(data), probe_hash(data), None, key)
        .is_some_and(|file| file.drifted.is_empty())
}

/// Whether `data` is an archive whose members are files of their own.
pub fn is_thin(data: &[u8]) -> bool {
    data.starts_with(bald_ar::THIN_MAGIC)
}

pub fn is_archive(data: &[u8]) -> bool {
    data.starts_with(b"!<arch>\n") || is_thin(data)
}

/// An ordered membership proof, not a digest of member contents. The member
/// fingerprints separately prove symbols, relocations and layout compatibility.
pub fn archive_blob(path: &str, data: &[u8], recorded: impl Fn(&str) -> bool) -> Option<Vec<u8>> {
    if data.starts_with(bald_ar::THIN_MAGIC) {
        return thin::blob(data);
    }
    let members = members(data)?;
    let selected: Vec<bool> = members.iter().map(|member| recorded(&format!("{path}({})", member.name))).collect();
    // GNU ld selects by the symbol index and refuses an archive without one
    // (`ar rcS`). The names an index gives to a member the link selected may
    // change with it, but not those of other members, or of none, as a stale
    // index has. (No member's header is at the end of the archive or past it.)
    let mut order = vec![u8::from(bald_ar::has_index(data))];
    for (name, header) in bald_ar::gnu_symbols(data).into_iter().flatten() {
        let body = header.min(data.len()) + 60;
        // (An archive's members are in the order of their bytes.)
        let at = members.binary_search_by_key(&body, |member| member.offset).ok();
        if at.is_none_or(|at| !selected[at]) {
            order.extend_from_slice(&at.map_or(u64::MAX, |at| at as u64).to_le_bytes());
            order.extend_from_slice(name);
            order.push(0);
        }
    }
    for (member, selected) in members.into_iter().zip(selected) {
        // rustc renames every codegen unit of a rebuilt rlib: membership is
        // the units', not their names in this build.
        let unit = bald_rustc_unit_name::unit_name(member.name);
        order.extend_from_slice(&(unit.len() as u64).to_le_bytes());
        order.extend_from_slice(unit.as_bytes());
        // ELF ignores foreign members (including Rust metadata). Record that
        // classification so changing metadata into ELF/bitcode cannot silently
        // introduce a provider. Unselected native/IR members remain immutable.
        let linkable = member.data.starts_with(b"\x7fELF")
            || member.data.starts_with(b"BC\xc0\xde")
            || member.data.starts_with(b"\xde\xc0\x17\x0b");
        order.push(u8::from(linkable));
        let hash = if !selected && linkable {
            selection_hash(member.data).unwrap_or_else(|| probe_hash(member.data))
        } else {
            0
        };
        order.extend_from_slice(&hash.to_le_bytes());
    }
    let mut blob = b"BELFARCH".to_vec();
    blob.extend_from_slice(&probe_hash(&order).to_le_bytes());
    Some(blob)
}

/// Synthetic archive records carry only the membership proof. Ordinary
/// object records retain all member fingerprints and output placements.
/// A regular archive that a thin one nests has no proof: its members are
/// recorded as the thin archive's, so a proof would count each of them as
/// one the link did not select.
pub fn archive_records<'a>(notes: &'a [Note<'_>]) -> Vec<Record<'a>> {
    let mut nested = FxHashSet::default();
    for note in notes {
        thin::nested(note.data, &mut nested);
    }
    let file_name = |path: &'a str| path.rsplit('/').next().unwrap_or(path).as_bytes();
    notes
        .iter()
        .filter(|note| !nested.contains(file_name(&note.path)))
        .filter(|note| {
            note.data.starts_with(bald_ar::THIN_MAGIC)
                || bald_ar::may_hold_elf(note.data)
                    && members(note.data).is_some_and(|members| members.iter().any(|m| m.data.starts_with(b"\x7fELF")))
        })
        .map(|note| Record {
            path: &note.path,
            size: note.size,
            mtime_ns: note.time.mtime_ns,
            stamp: if note.racy { !note.time.stamp } else { note.time.stamp },
            nsyms: 0,
            first_global: 0,
            strtab_len: 0,
            symtab_hash: 0,
            meta: &[],
            sig: &[],
            seclens: &[],
            gcpre: None,
            mergescan: Vec::new(),
            data: note.data,
            jobs: Vec::new(),
            opaque: Box::default(),
            deletions: Vec::new(),
            sym_slots: Vec::new(),
            fde_slots: Vec::new(),
            dynsym_slots: Vec::new(),
        })
        .collect()
}

#[expect(clippy::too_many_arguments, reason = "the parallel-work token joins the member's existing inputs")]
fn object(
    par: &bald_par::Par,
    loaded: &Loaded<'_>,
    output: &[u8],
    c: &PatchCandidate<'_>,
    data: InputBytes,
    hash: u64,
    time: Option<NoteTime>,
    key: &str,
) -> Option<PatchFile> {
    let input_size = data.len() as u64;
    let aarch64_be = data.get(..6) == Some(b"\x7fELF\x02\x02") && data.get(18..20) == Some(&[0, 183]);
    let transcoded = bald_input_elf32::needs_transcoding(&data);
    let data = if transcoded {
        let storage = bald_input_storage::LinkStorage::new();
        bald_input_elf32::transcode(par, &storage, key, &data).ok()?.to_vec().into()
    } else {
        data
    };
    // An input named twice has no patch, whose place in the file is asked for below.
    let entry = loaded.index.get(key.as_bytes()).filter(|e| e.patch_intact() && !e.patch().is_empty())?;
    if transcoded || data.get(18..20) == Some(&21u16.to_le_bytes()) {
        let old = bald_input_cache_fingerprint::decode_patch_blob(entry.patch())?;
        let new = bald_input_fingerprint::fingerprint(&data)?;
        // Other transcoded targets retain the existing in-place proof.
        // AArch64 BE uses raw ABS/PREL fields and explicit BE size repairs.
        if !aarch64_be && old.incremental && old.sym_sizes != new.sym_sizes {
            return None;
        }
        if let Some(section) = old.eh_shndx
            && old.sechash.get(section.index()) != new.secs.get(section.index()).map(|s| &s.sechash)
        {
            return None;
        }
        if !aarch64_be
            && new.secs.iter().enumerate().any(|(i, s)| {
                matches!(
                    old.check(bald_input_types::SectionId::from_usize_unchecked(i)),
                    bald_input_fingerprint::SectionCheck::Hashed | bald_input_fingerprint::SectionCheck::Output
                ) && old.sizes.get(i).copied() != Some(s.body.len as u32)
            })
        {
            return None;
        }
    }
    let offset = entry.patch().as_ptr() as usize - loaded.base;
    let mut file = bald_input_cache_patch_plan::build_patch_file(
        CachedPatch {
            patch: entry.patch(),
            patch_file_off: offset,
            entry_mtime_off: CacheEntryRecord::mtime_field_offset(entry.entry_off)?,
            incremental: loaded.incremental,
        },
        c,
        data,
        hash,
        time,
        output,
    )?;
    file.input_size = input_size;
    if output.get(4..6) == Some(&[2, 2]) {
        for section in &mut file.secs {
            if let Some(section) = &mut section.output
                && let PatchMode::FieldWrites { writes } = &mut section.mode
            {
                for write in writes {
                    if write.width != 8 {
                        return None;
                    }
                    write.value = u64::from_le_bytes(write.value.to_be_bytes());
                }
            }
        }
    }
    let mut writes: Vec<(usize, Vec<u8>)> =
        file.symsize_commits.iter().map(|c| (c.cache_offset, c.size.to_le_bytes().to_vec())).collect();
    writes.extend(file.additional_checks.iter().map(|(at, word)| (*at, word.to_le_bytes().to_vec())));
    for sec in &file.secs {
        if let Some(update) = &sec.section_hash {
            let at = update.offset;
            writes.push((at, update.value.to_le_bytes().to_vec()));
        }
        if let Some(update) = &sec.window_hash {
            let at = update.offset;
            writes.push((at, update.value.to_le_bytes().to_vec()));
        }
        if let Some(output) = &sec.output
            && let PatchMode::Resize { snapshot_file_off, new_rela, .. } = &output.mode
        {
            writes.push((*snapshot_file_off, new_rela.clone()));
        }
    }
    file.new_patch_check = if writes.is_empty() {
        // patch_intact above already verified every unchanged proof byte.
        entry.patch_check
    } else {
        rewritten_blob_check(entry.patch(), offset, writes.iter().map(|(at, bytes)| (*at, bytes.as_slice())))?
    };
    Some(file)
}

/// Build one transaction for a loose object or a whole regular archive.
/// Every member is proven before any mutation; a torn commit invalidates the
/// shared output identity exactly as a loose-object patch does.
pub fn build(
    par: &bald_par::Par,
    loaded: &Loaded<'_>,
    output: &[u8],
    c: &PatchCandidate<'_>,
    data: InputBytes,
    hash: u64,
    time: Option<NoteTime>,
) -> Option<PatchFile> {
    if data.starts_with(bald_ar::THIN_MAGIC) {
        return thin::build(loaded, c, data, hash, time);
    }
    if !data.starts_with(bald_ar::ARCHIVE_MAGIC) {
        return object(par, loaded, output, c, data, hash, time, c.cache_path);
    }
    // Renamed archives need member cache keys renamed together; until that
    // transaction exists a full link is necessary.
    if c.renamed {
        return None;
    }
    let archive = loaded.index.get(c.cache_path.as_bytes()).filter(|e| e.patch_intact())?;
    let keys = bald_elf_archive_units::RecordedKeys::new(loaded, c.cache_path);
    let recorded_key = |key: &str| keys.get(key);
    if archive.patch() != archive_blob(c.cache_path, &data, |key| recorded_key(key).is_some())? {
        return None;
    }
    // Large native members can retain the original mapping. Small archives
    // keep their existing owned route; conversions append lazily to a copy.
    let (owned, shared) = if data.len() > bald_input_patch_bytes::MAP_ABOVE_BYTES {
        (None, Some(Arc::new(data)))
    } else {
        (Some(data), None)
    };
    let data = shared.as_deref().or(owned.as_ref())?;
    let members = members(data)?;
    let mut source = shared.is_none().then(|| data.to_vec());
    let mut member_drifts = Vec::new();
    let mut files = Vec::new();
    let mut key_renames = Vec::new();
    let mut key_checks = Vec::new();
    for member in members {
        let now = format!("{}({})", c.cache_path, member.name);
        let Some(key) = recorded_key(&now) else {
            continue;
        };
        if key != now {
            // The output names a member only in a FILE symbol it
            // synthesizes, and the other per-member stores of an
            // --incremental link keep the old name.
            let entry = loaded.index.get(key.as_bytes())?;
            if loaded.incremental || key.len() != now.len() || !bald_elf_image_headers::names_own_file(member.data)? {
                return None;
            }
            key_renames.push((entry.path_off, now.as_bytes().into()));
            key_checks.push(loaded.renamed_key_check(entry, key.as_bytes(), now.as_bytes())?);
        }
        let mut file = object(
            par,
            loaded,
            output,
            c,
            match &shared {
                Some(owner) => {
                    InputBytes::view(owner.clone(), member.offset..member.offset.checked_add(member.data.len())?)?
                }
                None => member.data.to_vec().into(),
            },
            hash,
            time,
            &key,
        )?;
        let base = if bald_input_elf32::needs_transcoding(member.data) {
            let source = source.get_or_insert_with(|| data.to_vec());
            let base = source.len();
            source.extend_from_slice(&file.data);
            base
        } else {
            member.offset
        };
        // Retain every changed selected member, including metadata-only
        // edits whose synthesized sections have no ordinary copy job.
        member_drifts.push(bald_elf_drift::Member {
            data: base..base.checked_add(file.data.len())?,
            path: key,
            sections: std::mem::take(&mut file.drifted),
        });
        for sec in file.secs.iter_mut().filter_map(|s| s.output.as_mut()) {
            sec.src_off = sec.src_off.checked_add(base)?;
        }
        files.push(file);
    }
    let mut combined = files.pop()?;
    combined
        .additional_checks
        .push((CacheEntryRecord::patch_check_field_offset(combined.entry_mtime_off), combined.new_patch_check));
    for file in files {
        combined.branches_changed |= file.branches_changed;
        combined.protected_tails.extend(file.protected_tails);
        combined.route_changes.extend(file.route_changes);
        combined.additional_checks.extend(file.additional_checks);
        combined.symbol_sizes_changed |= file.symbol_sizes_changed;
        combined.secs.extend(file.secs);
        combined.symsize_commits.extend(file.symsize_commits);
        combined
            .additional_checks
            .push((CacheEntryRecord::patch_check_field_offset(file.entry_mtime_off), file.new_patch_check));
    }
    combined.additional_checks.extend(key_checks);
    combined.key_renames = key_renames;
    combined.member_drifts = (!member_drifts.is_empty()).then(|| member_drifts.into_boxed_slice());
    // Drift facts retain every member's option-sensitive effects.
    combined.entry_mtime_off = CacheEntryRecord::mtime_field_offset(archive.entry_off)?;
    combined.new_patch_check = blob_check(archive.patch());
    combined.input_size = data.len() as u64;
    combined.data = match source {
        Some(bytes) => bytes.into(),
        None => InputBytes::view(shared?, 0..combined.input_size as usize)?,
    };
    Some(combined)
}

/// What can make an unselected ELF member selected: its global
/// definitions. Its code and data matter only once it is, and rustc wraps
/// an rlib's metadata, which every rebuild changes, in an ELF object that
/// defines nothing.
fn selection_hash(data: &[u8]) -> Option<u64> {
    use bald_elf_types::{ELFCLASS64, ELFDATA2MSB, SHN_ABS, SHN_COMMON, SHN_UNDEF, SHT_SYMTAB};
    let (header, sections) = bald_elf_image_headers::section_table(data).ok()?;
    let (wide, big) = (header.ident[4] == ELFCLASS64, header.ident[5] == ELFDATA2MSB);
    let span = |offset: u64, size: u64| {
        let start = usize::try_from(offset).ok()?;
        data.get(start..start.checked_add(usize::try_from(size).ok()?)?)
    };
    let word = |bytes: &[u8]| {
        let bytes: [u8; 4] = bytes.try_into().ok()?;
        Some(if big { u32::from_be_bytes(bytes) } else { u32::from_le_bytes(bytes) })
    };
    let mut summary = Vec::new();
    for symtab in sections.iter().filter(|s| s.sh_type == SHT_SYMTAB) {
        let strings = sections.get(usize::try_from(symtab.sh_link).ok()?)?;
        let strings = span(strings.sh_offset, strings.sh_size)?;
        let (width, info) = if wide { (24, 4) } else { (16, 12) };
        let rows = span(symtab.sh_offset, symtab.sh_size)?.chunks_exact(width);
        for row in rows.skip(usize::try_from(symtab.sh_info).ok()?) {
            let index = row.get(info + 2..info + 4)?;
            let index = u16::from(index[usize::from(!big)]) << 8 | u16::from(index[usize::from(big)]);
            if index == SHN_UNDEF {
                continue;
            }
            let name = strings.get(usize::try_from(word(&row[..4])?).ok()?..)?;
            summary.extend_from_slice(&name[..name.iter().position(|&b| b == 0)?]);
            summary.extend([0, row[info], u8::from(index == SHN_COMMON) | u8::from(index == SHN_ABS) << 1]);
        }
    }
    Some(probe_hash(&summary))
}

/// Selected members are parsed without a loose-file cache key. Give them
/// recording IDs before output placement is collected, while retaining the
/// parser's original identity and avoiding any synthetic filesystem stat.
#[inline]
pub fn record_members<'a>(
    par: &bald_par::Par,
    storage: &'a bald_input_storage::LinkStorage,
    cache: bald_input_cache_state::CacheRecorder<'a>,
    files: &mut [bald_input_types::FileRef<'a>],
) {
    if cache.is_enabled() {
        record_enabled_members(par, storage, cache, files);
    }
}

// Keep disabled-cache calls outside the enlarged member-recording frame.
// Tens of thousands of thin members are recorded on every worker and
// registered under one lock: one at a time they held up the whole link.
#[inline(never)]
fn record_enabled_members<'a>(
    par: &bald_par::Par,
    storage: &'a bald_input_storage::LinkStorage,
    cache: bald_input_cache_state::CacheRecorder<'a>,
    files: &mut [bald_input_types::FileRef<'a>],
) {
    // An object between `--start-lib` and `--end-lib` is parsed when the
    // link comes to load it, as a member is, and is recorded with them:
    // without a record a patch knew nothing of what it uses or defines.
    let loose = |file: &bald_input_types::FileRef<'a>| {
        file.origin.archive_name_len() == 0 && file.symbols.len() > file.first_global
    };
    let unrecorded = files.iter_mut().filter(|file| file.cache_record.is_none());
    let mut members: Vec<&mut bald_input_types::FileRef<'a>> =
        unrecorded.filter(|file| file.origin.archive_name_len() != 0 || loose(file)).collect();
    if members.is_empty() {
        return;
    }
    let sources = thin::sources(par, cache, storage, members.iter().any(|file| loose(file)));
    // One that is no input file of its own (a generated object) has none.
    members.retain(|file| !loose(file) || sources.get(file, cache, storage).is_some());
    let records: Vec<Record<'a>> = par
        .iter(&members)
        .map(|file| {
            let identity = sources.get(file, cache, storage);
            Record {
                path: identity.map_or(file.name, |identity| identity.path),
                size: identity.map_or(file.data.len() as u64, |identity| identity.size),
                mtime_ns: identity.map_or(0, |identity| identity.time.mtime_ns),
                stamp: identity.map_or(0, |identity| identity.time.stamp),
                nsyms: file.symbols.len() as u32,
                first_global: file.first_global as u32,
                strtab_len: file.strtab.len() as u64,
                symtab_hash: 0,
                meta: file.gsym_meta,
                sig: bald_input_parse_groups::signatures(storage, file),
                seclens: file.sec_name_lens,
                gcpre: None,
                mergescan: Vec::new(),
                data: file.data,
                jobs: Vec::new(),
                opaque: Box::default(),
                deletions: Vec::new(),
                sym_slots: Vec::new(),
                fde_slots: Vec::new(),
                dynsym_slots: Vec::new(),
            }
        })
        .collect();
    let Some(first) = bald_input_cache_state::push_records(cache, records) else {
        return;
    };
    par.iter_mut(&mut members).enumerate().for_each(|(at, file)| {
        let cache_record = bald_input_types::CacheRecordId::from_index(first + at);
        **file = storage.retain_no_drop(bald_input_types::ObjectFile { cache_record, ..(***file).clone() });
    });
}

/// The physical member hashes already computed for archive notes during
/// this cache write. Reuse a digest only for the corresponding whole raw
/// view and an exact member span inside it. A member without its BSD
/// inline name or a converted object still needs its own digest.
pub fn member_digests<'a>(notes: impl Iterator<Item = (&'a Note<'a>, u64)>) -> impl Fn(&[u8]) -> Option<u64> {
    use bald_input_fingerprint::archive::{LEAST, recorded};
    let mut archives: Vec<_> = notes
        .filter_map(|(note, hash)| {
            let data = note.data;
            if note.racy
                || data.len() < LEAST
                || data.len() as u64 != note.size
                || !data.starts_with(bald_ar::ARCHIVE_MAGIC)
                || hash == bald_input_fingerprint::UNKNOWN_CONTENT_HASH
            {
                return None;
            }
            Some((data.as_ptr() as usize, recorded(data, hash)?))
        })
        .collect();
    archives.sort_unstable_by_key(|r| r.0);
    move |bytes: &[u8]| {
        let start = bytes.as_ptr() as usize;
        let at = archives.partition_point(|r| r.0 <= start).checked_sub(1)?;
        archives[at].1(bytes)
    }
}

/// Backing identities and selected-member keys, indexed once per cache write.
/// Avoid a scan of every archive for each of a large link's object records.
pub struct ArchiveInputs<'a> {
    ranges: Vec<(usize, usize, &'a Note<'a>)>,
    recorded: FxHashSet<&'a str>,
    records: usize,
    sources: std::collections::HashMap<&'a str, &'a Note<'a>>,
}

impl<'a> ArchiveInputs<'a> {
    pub fn new(notes: &'a [Note<'a>], records: &'a [Record<'a>]) -> Self {
        let mut ranges: Vec<_> = notes
            .iter()
            .filter(|n| n.data.starts_with(bald_ar::ARCHIVE_MAGIC))
            .map(|n| {
                let start = n.data.as_ptr() as usize;
                (start, start + n.data.len(), n)
            })
            .collect();
        ranges.sort_unstable_by_key(|r| r.0);
        Self {
            ranges,
            recorded: records.iter().map(|r| r.path).collect(),
            records: records.len(),
            sources: notes.iter().map(|n| (n.path.as_str(), n)).collect(),
        }
    }

    /// A live archive mapping can change underneath the output it certified.
    /// Refuse its fingerprints unless the backing input kept its read identity.
    pub fn stable_data<'b>(&self, record: &Record<'b>) -> &'b [u8] {
        let start = record.data.as_ptr() as usize;
        let before = self.ranges.partition_point(|range| range.0 <= start);
        if let Some(&(_, end, note)) = before.checked_sub(1).and_then(|i| self.ranges.get(i))
            && start.checked_add(record.data.len()).is_some_and(|last| last <= end)
        {
            return if std::fs::metadata(&note.path).is_ok_and(|md| {
                md.len() == note.size
                    && bald_input_generation_note::path_note(std::path::Path::new(&note.path), &md) == note.time
            }) {
                record.data
            } else {
                &[]
            };
        }
        // Native loose views already receive the store's final identity check.
        // Keep the extra backing-file proof for archives and conversions.
        if self.sources.get(record.path).is_some_and(|note| {
            std::ptr::eq(note.data, record.data)
                && !note.data.starts_with(bald_ar::THIN_MAGIC)
                && !note.data.starts_with(bald_ar::ARCHIVE_MAGIC)
        }) {
            return record.data;
        }
        let note = self.sources.get(record.path).copied().or_else(|| {
            let mut matches = record.path.match_indices('(').filter_map(|(at, _)| {
                self.sources.get(&record.path[..at]).copied().filter(|n| n.data.starts_with(bald_ar::ARCHIVE_MAGIC))
            });
            let found = matches.next()?;
            matches.next().is_none().then_some(found)
        });
        if let Some(note) = note
            && !std::fs::metadata(&note.path).is_ok_and(|md| {
                md.len() == note.size
                    && bald_input_generation_note::path_note(std::path::Path::new(&note.path), &md) == note.time
            })
        {
            return &[];
        }
        record.data
    }

    pub fn record_blob(&self, record: &Record<'_>) -> Option<Vec<u8>> {
        // A repeated whole archive can place several copies of one member.
        // The path index retains only one record, so it cannot prove them all.
        if self.recorded.len() != self.records {
            return None;
        }
        archive_blob(record.path, self.stable_data(record), |key| self.recorded.contains(key))
    }
}
