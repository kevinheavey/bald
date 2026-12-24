//! What symbol resolution looks up in one object: a hash of each global
//! name, and the section groups by the hash of their signature.
use anyhow::Result;
use bald_elf_abi::{Shdr, Sym};
use bald_elf_types::{GRP_COMDAT, SHN_XINDEX, SHT_GROUP, STT_SECTION};
use bald_error::implementation::{anyhow_context_message as context_error, message as msg};
use bald_input_name::{NameHashKeys, c_str, c_str_hash2, name_key};
use bald_input_parse_tables::{Headers, SymbolTables};
use bald_input_storage::LinkStorage;
use bald_input_types::{
    COMDAT_OFFSETS_ZERO, ComdatGroup, ComdatGroupId, GsymMeta, NAME_SHARDS, ObjectFile, SectionId, aligned_slice,
};
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};

#[inline(always)]
fn global_row(keys: &NameHashKeys, names: &[u8], symbol: &Sym) -> GsymMeta {
    let (name, h, c) = c_str_hash2(keys, names, symbol.st_name);
    GsymMeta {
        len: name.len() as u32,
        flags: GsymMeta::replace_flags(u32::from(symbol.st_shndx), symbol.st_info, symbol.st_other),
        h,
        c,
    }
}
fn hash_run(keys: &NameHashKeys, names: &[u8], globals: &[Sym], rows: &mut [GsymMeta]) {
    let rows = &mut rows[..globals.len()];
    for (i, symbol) in globals.iter().enumerate() {
        rows[i] = global_row(keys, names, symbol);
    }
}
/// Hash the names of these symbols. Most objects already run in parallel.
/// Split an unusually large symbol table as well, keeping each hash beside
/// the symbol that produced it.
pub fn hash_globals(par: &bald_par::Par, keys: &NameHashKeys, names: &[u8], globals: &[Sym], rows: &mut [GsymMeta]) {
    const RUN: usize = 8_192;
    if globals.len() <= RUN {
        return hash_run(keys, names, globals, rows);
    }
    par.chunks_mut(rows, RUN)
        .zip(par.chunks(globals, RUN))
        .for_each(|(rows, globals)| hash_run(keys, names, globals, rows));
}

/// The groups of one object, in the order of the file.
pub struct ComdatTables<'link> {
    pub groups: &'link [ComdatGroup<'link>],
    /// The groups of each shard, one shard after the other.
    pub order: &'link [ComdatGroupId],
    /// Where each shard starts in `order`.
    pub offsets: &'link [u32; NAME_SHARDS + 1],
    /// A row for each signature, for the record of a relink cache.
    pub signatures: &'link [GsymMeta],
}
/// The object that the groups belong to.
#[derive(Clone, Copy)]
pub struct Object<'link, 'a> {
    pub storage: &'link LinkStorage,
    pub keys: &'a NameHashKeys,
    pub name: &'a str,
    pub headers: Headers<'link>,
    pub symbols: SymbolTables<'link>,
    /// The hash of each global.
    pub globals: &'a [GsymMeta],
    /// The signatures that a relink cache kept, in the order of the groups.
    pub cached: Option<&'a [GsymMeta]>,
}
#[inline]
fn group_bytes(data: &[u8], offset: u64, count: usize) -> Option<&[u8]> {
    let offset = usize::try_from(offset).ok()?;
    let end = bald_binary_read::array_end(data, offset, count, size_of::<u32>())?;
    Some(&data[offset..end])
}
fn is_aligned(bytes: &[u8]) -> bool {
    bytes.as_ptr().cast::<u32>().is_aligned()
}
/// Where the words of one group are.
#[derive(Clone, Copy)]
struct Place {
    section: SectionId,
    /// Their start in the buffer of copies, if they cannot be borrowed.
    copy: Option<usize>,
}
/// The sections that hold a group, and how many words need a copy. LLD
/// refuses the sections without a word, so they stay in its list.
fn places(headers: Headers<'_>, sections: &[SectionId], lld: bool) -> (Vec<Place>, usize) {
    let mut places = Vec::with_capacity(sections.len());
    let mut words = 0;
    for &section in sections {
        let header = &headers.sections[section.index()];
        let count = (header.sh_size / 4) as usize;
        if count == 0 && !lld {
            continue;
        }
        let copy = match group_bytes(headers.data, header.sh_offset, count) {
            Some(bytes) if !is_aligned(bytes) => Some(words),
            _ => None,
        };
        if copy.is_some() {
            words += count;
        }
        places.push(Place { section, copy });
    }
    (places, words)
}
fn copy_words(bytes: &[u8], out: &mut [u32]) {
    let words = bytes.as_chunks::<4>().0;
    let out = &mut out[..words.len()];
    for (i, word) in words.iter().enumerate() {
        out[i] = u32::from_le_bytes(*word);
    }
}
/// One aligned buffer for every group table that cannot be borrowed as
/// `u32`s (members of 2-aligned archives), instead of one arena copy each.
fn copies<'link>(storage: &'link LinkStorage, headers: Headers<'link>, places: &[Place], words: usize) -> &'link [u32] {
    if words == 0 {
        return &[];
    }
    let out = storage.slice_zeroed::<u32>(words);
    for place in places {
        let header = &headers.sections[place.section.index()];
        if let Some(start) = place.copy
            && let Some(bytes) = group_bytes(headers.data, header.sh_offset, (header.sh_size / 4) as usize)
        {
            copy_words(bytes, &mut out[start..]);
        }
    }
    out
}
/// The words of a group section.
#[inline(always)]
fn group_words<'link>(
    object: &Object<'link, '_>,
    header: &Shdr,
    place: Place,
    copies: &'link [u32],
) -> Result<&'link [u32]> {
    let count = (header.sh_size / 4) as usize;
    if let Some(start) = place.copy {
        return Ok(&copies[start..start + count]);
    }
    match aligned_slice::<u32>(object.storage, object.headers.data, header.sh_offset, count, "section group") {
        Ok(words) => Ok(words),
        Err(error) => Err(context_error(error, format!("{}: bad section group", object.name))),
    }
}
#[inline(always)]
fn missing_member(members: &[u32], sections: usize) -> bool {
    for &member in members {
        if member.wrapping_sub(1) as usize >= sections - 1 {
            return true;
        }
    }
    false
}
/// The hash that is already known for the signature of group `n`, if its
/// name fits into the string table.
#[inline(always)]
fn known_signature(object: &Object<'_, '_>, n: usize, symbol: usize, start: usize) -> Option<GsymMeta> {
    let cached = object.cached.and_then(|rows| rows.get(n).copied());
    let known = match cached {
        Some(row) => row,
        None if symbol >= object.symbols.first_global => object.globals[symbol - object.symbols.first_global],
        None => return None,
    };
    let rest = object.symbols.strtab.get(start..)?;
    (known.len as usize <= rest.len()).then_some(known)
}
fn hashed(keys: &NameHashKeys, names: &[u8], offset: u32) -> GsymMeta {
    let (name, h, c) = c_str_hash2(keys, names, offset);
    GsymMeta { len: name.len() as u32, flags: 0, h, c }
}
/// The hash of the signature of group `n`, the name of this symbol.
#[inline(always)]
fn signature(object: &Object<'_, '_>, n: usize, index: usize) -> Result<GsymMeta> {
    let (name, symbols) = (object.name, &object.symbols);
    if index >= symbols.symbols.len() {
        return Err(msg(format!("{name}: group signature symbol index out of range")));
    }
    let symbol = &symbols.symbols[index];
    let start = symbol.st_name as usize;
    if start >= symbols.strtab.len() {
        return Err(msg(format!("{name}: group signature name offset out of range")));
    }
    if let Some(known) = known_signature(object, n, index, start) {
        return Ok(GsymMeta { flags: 0, ..known });
    }
    // An unnamed section symbol stands for its section's name,
    // as lld reads old gold `-r` output.
    if symbol.sym_type() == STT_SECTION && symbols.strtab[start] == 0 {
        let extended = if symbol.st_shndx == SHN_XINDEX { symbols.shndx_ext.get(index) } else { None };
        let section = extended.map_or(usize::from(symbol.st_shndx), |&index| index as usize);
        if let Some(section) = object.headers.sections.get(section) {
            return Ok(hashed(object.keys, object.headers.shstrtab, section.sh_name));
        }
    }
    Ok(hashed(object.keys, symbols.strtab, symbol.st_name))
}
/// The signature of each group of a parsed object, as [`ComdatTables`] has them for
/// an object that a relink cache records while it is read. An archive's
/// members are recorded after the link.
pub fn signatures<'link>(storage: &'link LinkStorage, file: &ObjectFile<'link>) -> &'link [GsymMeta] {
    if file.comdat_groups.is_empty() {
        return &[];
    }
    let groups = file.sections.iter().filter(|section| section.sh_type == SHT_GROUP);
    let rows = groups.filter_map(|section| {
        let index = section.sh_info as usize;
        let symbol = file.symbols.get(index)?;
        let name = c_str(file.strtab, symbol.st_name);
        if name.is_empty() && symbol.sym_type() == STT_SECTION {
            let section = file.sym_real_section(index)?.index();
            let (len, h, c) = name_key(storage.name_hash().keys(), file.section_name(file.sections.get(section)?));
            return Some(GsymMeta { len, flags: 0, h, c });
        }
        let global = index.checked_sub(file.first_global).and_then(|at| file.gsym_meta.get(at));
        if let Some(&known) = global {
            return Some(GsymMeta { flags: 0, ..known });
        }
        let (len, h, c) = name_key(storage.name_hash().keys(), name);
        Some(GsymMeta { len, flags: 0, h, c })
    });
    storage.copy_slice(&rows.collect::<Vec<_>>())
}
/// Group `n` of the object from the words of its section, and the hash of its signature.
#[inline(always)]
fn read_group<'link>(
    object: &Object<'link, '_>,
    n: usize,
    place: Place,
    copies: &'link [u32],
) -> Result<(ComdatGroup<'link>, GsymMeta)> {
    let header = &object.headers.sections[place.section.index()];
    let words = group_words(object, header, place, copies)?;
    if object.storage.lld_input_validation() {
        let shape = (header.sh_entsize, header.sh_size);
        bald_input_groups::check(object.name, place.section.index(), shape, words.first().copied())?;
    }
    let Some((&flags, members)) = words.split_first() else {
        return Err(msg(format!("{}: empty section group", object.name)));
    };
    if missing_member(members, object.headers.sections.len()) {
        return Err(msg(format!("{}: section group references a missing section", object.name)));
    }
    let row = signature(object, n, header.sh_info as usize)?;
    let group = ComdatGroup {
        confirm: row.c,
        members: bytemuck::cast_slice(members),
        sig_len: row.len,
        shard: (row.h as usize & (NAME_SHARDS - 1)) as u8,
        comdat: flags & GRP_COMDAT != 0,
    };
    Ok((group, row))
}
#[inline(always)]
fn group<'link>(
    object: &Object<'link, '_>,
    n: usize,
    place: Place,
    copies: &'link [u32],
) -> Result<ComdatGroup<'link>> {
    Ok(read_group(object, n, place, copies)?.0)
}
fn group_row<'link>(object: &Object<'link, '_>, n: usize, place: Place, copies: &'link [u32]) -> Result<GsymMeta> {
    Ok(read_group(object, n, place, copies)?.1)
}
/// Read the groups in these sections.
pub fn comdat_tables<'link>(
    object: &Object<'link, '_>,
    sections: &[SectionId],
    record_signatures: bool,
) -> Result<ComdatTables<'link>> {
    if sections.is_empty() {
        return Ok(ComdatTables { groups: &[], order: &[], offsets: &COMDAT_OFFSETS_ZERO, signatures: &[] });
    }
    let storage = object.storage;
    let (places, words) = places(object.headers, sections, storage.lld_input_validation());
    let copies = copies(storage, object.headers, &places, words);
    let groups = storage.try_fill(places.len(), |n| group(object, n, places[n], copies))?;
    // The signature copy exists only for the relink cache's record.
    let signatures = if record_signatures {
        storage.try_fill(places.len(), |n| group_row(object, n, places[n], copies))?
    } else {
        &[]
    };
    let (order, offsets) = by_shard(storage, groups);
    Ok(ComdatTables { groups, order, offsets, signatures })
}
/// The groups of each shard in the order of the file, one shard after the
/// other, and where each shard starts.
fn by_shard<'link>(
    storage: &'link LinkStorage,
    groups: &[ComdatGroup<'_>],
) -> (&'link [ComdatGroupId], &'link [u32; NAME_SHARDS + 1]) {
    let mut counts = [0u32; NAME_SHARDS];
    for group in groups {
        counts[group.shard_index()] += 1;
    }
    let mut offsets = [0u32; NAME_SHARDS + 1];
    for shard in 0..NAME_SHARDS {
        let end = offsets[shard] + counts[shard];
        offsets[shard + 1] = end;
    }
    let order = storage.slice_zeroed::<ComdatGroupId>(groups.len());
    let mut cursor = offsets;
    for (index, group) in groups.iter().enumerate() {
        let shard = group.shard_index();
        order[cursor[shard] as usize] = ComdatGroupId::from_usize_unchecked(index);
        cursor[shard] += 1;
    }
    (order, storage.boxed(offsets))
}
