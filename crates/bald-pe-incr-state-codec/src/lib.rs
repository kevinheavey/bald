#![forbid(unsafe_code)]
use bald_cache_codec::{Cursor, write_blob as blob, write_usize as put};
use bald_pe_incr_model::ObjectState;
pub fn put_indexes<'a>(
    out: &mut Vec<u8>,
    indexes: impl ExactSizeIterator<Item = &'a bald_pe_write_plan::ArchiveIndex>,
) {
    put(out, indexes.len());
    for (path, rest, index) in indexes {
        blob(out, path.as_bytes());
        out.extend_from_slice(rest);
        put(out, index.len());
        for &(member, digest) in index {
            out.extend_from_slice(&member.to_le_bytes());
            out.extend_from_slice(&digest.to_le_bytes());
        }
    }
}

pub fn read_indexes(c: &mut Cursor<'_>) -> Option<Vec<bald_pe_write_plan::ArchiveIndex>> {
    c.list::<32, _>(|c| {
        let path = c.string()?;
        let rest = c.array::<16>()?;
        // Import libraries have thousands of rows: check their extent once.
        let count = c.count::<16>()?;
        let rows = c.take(count * 16)?.as_chunks::<16>().0;
        let row = |row: &[u8; 16]| {
            let words = u128::from_le_bytes(*row);
            (words as u64, (words >> 64) as u64)
        };
        let index = rows.iter().map(row).collect();
        Some((path, rest, index))
    })
}

pub fn put_importable(out: &mut Vec<u8>, importable: &bald_pe_write_plan::Importable) {
    put(out, importable.specs.len());
    for spec in &importable.specs {
        blob(out, spec.dll.as_slice());
        put(out, usize::from(spec.name.is_some()));
        blob(out, spec.name.as_ref().map_or(b"".as_slice(), |s| s.as_slice()));
        put(out, usize::from(spec.hint));
        blob(out, spec.library.as_bytes());
    }
    put(out, importable.names.len());
    for &(key, spec) in &importable.names {
        out.extend_from_slice(&key.to_le_bytes());
        out.extend_from_slice(&spec.to_le_bytes());
    }
}

pub fn read_importable(c: &mut Cursor<'_>) -> Option<bald_pe_write_plan::Importable> {
    let specs = c.list::<40, _>(|c| {
        let dll = c.blob()?.into();
        let named = c.flag()?;
        let name = c.blob()?.into();
        let hint = u16::try_from(c.num()?).ok()?;
        let library = c.string()?;
        Some(bald_pe_write_plan::ImportSpec { dll, name: named.then_some(name), hint, library })
    })?;
    let names = c.list::<20, _>(|c| {
        let key = u128::from_le_bytes(c.array::<16>()?);
        let spec = u32::from_le_bytes(c.array::<4>()?);
        if (spec >> 1) as usize >= specs.len() {
            return None;
        }
        Some((key, spec))
    })?;
    Some(bald_pe_write_plan::Importable { specs, names })
}

/// Optional authenticated root; zero denotes unavailable binding facts.
pub fn put_binding_root(out: &mut Vec<u8>, root: [u8; 16]) {
    out.push(u8::from(root != [0; 16]));
    if root != [0; 16] {
        out.extend_from_slice(&root);
    }
}
pub fn read_binding_root(c: &mut Cursor<'_>) -> Option<[u8; 16]> {
    match c.take(1)?[0] {
        0 => Some([0; 16]),
        1 => {
            let root = c.array()?;
            (root != [0; 16]).then_some(root)
        }
        _ => None,
    }
}

/// An archive member with export directives: (object, the names it
/// defines, the other objects that refer to any of them).
pub type Exporter = (u32, Vec<u128>, Option<Vec<u32>>);

pub fn put_exporters(out: &mut Vec<u8>, exporters: &[Exporter]) {
    put(out, exporters.len());
    for (object, keys, users) in exporters {
        out.extend_from_slice(&object.to_le_bytes());
        put(out, keys.len());
        for key in keys {
            out.extend_from_slice(&key.to_le_bytes());
        }
        put(out, users.as_ref().map_or(0, |u| u.len() + 1));
        for user in users.iter().flatten() {
            out.extend_from_slice(&user.to_le_bytes());
        }
    }
}

pub fn read_exporters(c: &mut Cursor<'_>) -> Option<Vec<Exporter>> {
    let mut exporters = Vec::new();
    for _ in 0..c.count::<6>()? {
        let object = u32::from_le_bytes(c.array::<4>()?);
        let keys = (0..c.count::<16>()?).map(|_| Some(u128::from_le_bytes(c.array::<16>()?))).collect::<Option<_>>()?;
        let users = match c.num()? {
            0 => None,
            n => Some((1..n).map(|_| Some(u32::from_le_bytes(c.array::<4>()?))).collect::<Option<_>>()?),
        };
        exporters.push((object, keys, users));
    }
    Some(exporters)
}

/// One object of a state.
pub fn put_object(out: &mut Vec<u8>, object: &ObjectState) {
    blob(out, object.name.as_bytes());
    out.extend_from_slice(&object.digest);
    out.extend_from_slice(&object.invariants.to_le_bytes());
    out.extend_from_slice(&object.discarded_comdats.to_le_bytes());
    out.extend_from_slice(&object.contents_comdats.to_le_bytes());
    put(
        out,
        usize::from(object.has_directives)
            | (usize::from(object.private_weak) << 1)
            | ((object.origin as usize) << 2)
            | (usize::from(object.no_pdb_module) << 4),
    );
    bald_pe_incr_refs::policy::write_flags(out, &object.section_flags);
    let Some(detail) = &object.detail else {
        put(out, 0);
        put(out, object.ranges.len());
        for &(o, off, len) in &object.ranges {
            put(out, o as usize);
            put(out, off as usize);
            put(out, len as usize);
        }
        return;
    };
    put(out, 1);
    put(out, detail.sections.len());
    for s in &detail.sections {
        blob(out, &s.key);
        for n in [s.out as u64, s.off, s.len, s.capacity] {
            put(out, n as usize);
        }
    }
    put(out, detail.pinned.len());
    for p in &detail.pinned {
        out.extend_from_slice(&p.key.to_le_bytes());
        put(out, p.rva as usize);
        put(out, p.thunk_room as usize);
    }
    blob(out, &detail.pdb_state);
}
