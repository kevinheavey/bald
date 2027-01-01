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

/// The objects loaded on demand that export names: what each defines, and
/// the objects that refer to that. The members of a library share inline
/// functions, so each name has its users once, not each member.
#[derive(Debug, Default, PartialEq)]
pub struct Exporters {
    /// Each name any of them defines, and where its users end in `users`.
    pub names: Vec<(u128, u32)>,
    pub users: Vec<u32>,
    /// Sorted: each object with the index in `names` of a name it defines.
    pub defines: Vec<(u32, u32)>,
}

impl Exporters {
    /// Each object, with the names it defines and their users, among which
    /// it is if it refers to one itself.
    pub fn members(&self) -> impl Iterator<Item = (u32, impl Iterator<Item = (u128, &[u32])> + Clone)> {
        let name = |&(_, at): &(u32, u32)| {
            let start = (at as usize).checked_sub(1).map_or(0, |before| self.names[before].1);
            let (key, end) = self.names[at as usize];
            (key, &self.users[start as usize..end as usize])
        };
        self.defines.chunk_by(|a, b| a.0 == b.0).map(move |names| (names[0].0, names.iter().map(name)))
    }
}

pub fn put_exporters(out: &mut Vec<u8>, exporters: &Exporters) {
    let Exporters { names, users, defines } = exporters;
    put(out, names.len());
    for (key, end) in names {
        out.extend_from_slice(&key.to_le_bytes());
        out.extend_from_slice(&end.to_le_bytes());
    }
    put(out, users.len());
    out.extend(users.iter().flat_map(|user| user.to_le_bytes()));
    put(out, defines.len());
    out.extend(defines.iter().flat_map(|(object, name)| [object.to_le_bytes(), name.to_le_bytes()]).flatten());
}

pub fn read_exporters(c: &mut Cursor<'_>) -> Option<Exporters> {
    let names =
        c.list::<20, _>(|c| Some((u128::from_le_bytes(c.array::<16>()?), u32::from_le_bytes(c.array::<4>()?))))?;
    let users = c.list::<4, _>(|c| Some(u32::from_le_bytes(c.array::<4>()?)))?;
    let defines =
        c.list::<8, _>(|c| Some((u32::from_le_bytes(c.array::<4>()?), u32::from_le_bytes(c.array::<4>()?))))?;
    let whole = names.is_sorted_by_key(|name| name.1)
        && names.last().map_or(0, |name| name.1 as usize) == users.len()
        && defines.iter().all(|&(_, name)| (name as usize) < names.len());
    whole.then_some(Exporters { names, users, defines })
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
    bald_pe_incr_section_flags::write_flags(out, &object.section_flags);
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

#[test]
fn exporters_share_the_users_of_a_name() {
    let exporters = Exporters {
        names: vec![(40, 0), (30, 2), (50, 3)],
        users: vec![1, 2, 7],
        defines: vec![(1, 1), (2, 0), (2, 1), (2, 2)],
    };
    let members: Vec<_> = exporters.members().map(|(object, names)| (object, names.collect::<Vec<_>>())).collect();
    let shared = &[1, 2][..];
    assert_eq!(members, [(1, vec![(30, shared)]), (2, vec![(40, &[][..]), (30, shared), (50, &[7])])]);

    let encode = |exporters: &Exporters| {
        let mut bytes = Vec::new();
        put_exporters(&mut bytes, exporters);
        bytes
    };
    assert_eq!(read_exporters(&mut Cursor::new(&encode(&exporters))).as_ref(), Some(&exporters));
    for (names, defines) in [(vec![(40, 3), (30, 2)], vec![]), (vec![(40, 2)], vec![]), (vec![(40, 3)], vec![(1, 1)])] {
        let bytes = encode(&Exporters { names, users: vec![1, 2, 7], defines });
        assert_eq!(read_exporters(&mut Cursor::new(&bytes)), None);
    }
}
