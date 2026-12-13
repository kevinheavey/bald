//! Treat version numbers as image-local aliases. Prove the version name,
//! hash and owning file, without imposing a particular numbering.
use crate::providers::{Imports, Version};
use crate::{Dependency, half, string, word};
use bald_validate_elf::{ReadError, dynamic, hash};
use object::elf;
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct Versions<'a> {
    rows: Option<&'a [u8]>,
    names: BTreeMap<u16, Version<'a>>,
}

impl<'a> Versions<'a> {
    pub fn matches_local(&self, index: u16, local: bool) -> bool {
        self.rows.is_none() || (index == elf::VER_NDX_LOCAL) == local
    }

    pub fn lookup(&self, row: usize) -> Result<(u16, Option<Version<'a>>), ReadError> {
        let index = self.rows.map_or(elf::VER_NDX_GLOBAL, |v| half(&v[row * 2..]));
        let version = match index {
            elf::VER_NDX_LOCAL | elf::VER_NDX_GLOBAL => None,
            _ => Some(*self.names.get(&index).ok_or("unknown client version index")?),
        };
        Ok((index, version))
    }
}

/// Packed glibc links require an ABI version even though no imported
/// symbol refers to it. Require the exact version marker in the frozen
/// provider, not a string found in the candidate executable.
pub(super) fn relr_requirement(
    libraries: &[Dependency<'_>],
    needed: &[usize],
) -> Result<Option<Version<'static>>, ReadError> {
    const ABI: &[u8] = b"GLIBC_ABI_DT_RELR";
    let Some(&index) = needed.iter().find(|&&i| libraries[i].library.soname() == b"libc.so.6") else {
        return Ok(None);
    };
    let marker = libraries[index].library.lookup(ABI, Some(ABI));
    if !marker.is_some_and(|e| {
        let s = e.symbol;
        e.default
            && (s.bind, s.kind, s.vis, s.section, s.value, s.size)
                == (elf::STB_GLOBAL, elf::STT_OBJECT, elf::STV_DEFAULT, usize::from(elf::SHN_ABS), 0, 0)
    }) {
        return Err(ReadError::Unsupported("libc without a GLIBC_ABI_DT_RELR provider marker".into()));
    }
    Ok(Some((index, ABI)))
}

pub(super) fn read<'a>(
    view: &mut dynamic::Tables<'a>,
    libraries: &[Dependency<'_>],
    imports: &Imports<'_>,
    abi: Option<Version<'_>>,
    lld: bool,
) -> Result<Versions<'a>, ReadError> {
    let mut expected = imports.keys().filter_map(|&(_, version)| version).collect::<BTreeSet<_>>();
    expected.extend(abi);
    // LLD 23 and Bald's LLD personality mark a requirement weak only
    // when every use is weak. GNU ld 2.44 leaves this flag clear.
    let mut strong = BTreeSet::new();
    for (&(_, version), import) in imports {
        if import.info >> 4 != elf::STB_WEAK {
            strong.extend(version);
        }
    }
    strong.extend(abi);
    let mut versions = Versions { rows: None, names: BTreeMap::new() };
    let rows = view.section(b".gnu.version");
    let needs = view.section(b".gnu.version_r");
    if expected.is_empty() {
        if rows.is_some() || needs.is_some() {
            return Err("unexpected client version tables".into());
        }
        return Ok(versions);
    }
    let rows = rows.ok_or("missing client versions")?;
    let needs = needs.ok_or("missing client version requirements")?;
    view.tags.require(elf::DT_VERSYM, rows.addr)?;
    view.tags.require(elf::DT_VERNEED, needs.addr)?;
    view.tags.require(elf::DT_VERNEEDNUM, needs.info as u64)?;
    if rows.size / 2 != view.symbols.size / 24 || rows.data.get(..2) != Some(&[0; 2]) {
        return Err("invalid client version index table".into());
    }
    versions.rows = Some(rows.data);
    let strings = view.strings.data;
    let (records, tail) = needs.data.as_chunks::<16>();
    let mut entries = records.iter();
    let mut seen = BTreeSet::new();
    for file in 0..needs.info {
        let header = entries.next().ok_or("short version requirement")?;
        let count = usize::from(half(&header[2..]));
        let next = if file + 1 == needs.info { 0 } else { (count + 1) * 16 };
        if half(header) != elf::VER_NEED_CURRENT
            || count == 0
            || word(&header[8..]) != 16
            || word(&header[12..]) as usize != next
        {
            return Err("wrong version requirement header".into());
        }
        let soname = string(strings, u64::from(word(&header[4..])))?;
        let provider = libraries.iter().position(|d| d.library.soname() == soname).ok_or("unknown version provider")?;
        if !seen.insert(provider) {
            return Err("duplicate version provider".into());
        }
        for i in 0..count {
            let aux = entries.next().ok_or("short version auxiliary record")?;
            let index = half(&aux[6..]);
            let name = string(strings, u64::from(word(&aux[8..])))?;
            let next = if i + 1 == count { 0 } else { 16 };
            let flags = if lld && !strong.contains(&(provider, name)) { elf::VER_FLG_WEAK } else { 0 };
            if word(aux) != hash::sysv(name)
                || half(&aux[4..]) != flags
                || word(&aux[12..]) != next
                || !(2..=elf::VERSYM_VERSION).contains(&index)
                || !expected.remove(&(provider, name))
                || versions.names.insert(index, (provider, name)).is_some()
            {
                return Err("wrong required version or provider".into());
            }
        }
    }
    if !expected.is_empty() || entries.next().is_some() || !tail.is_empty() {
        return Err("missing or surplus version requirements".into());
    }
    Ok(versions)
}
