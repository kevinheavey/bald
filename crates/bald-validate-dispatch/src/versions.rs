//! Treat version numbers as image-local aliases. Prove the version name,
//! hash and owning file, without imposing a particular numbering.
use crate::word;
use bald_validate_elf::{ReadError, dynamic, hash};
use object::elf;
use std::collections::{BTreeMap, BTreeSet};

/// Provider index and required version name.
pub type Version<'a> = (usize, &'a [u8]);

fn half(bytes: &[u8]) -> u16 {
    u16::from_le_bytes(bytes[..2].try_into().unwrap())
}

pub struct Versions<'a> {
    rows: Option<&'a [[u8; 2]]>,
    names: BTreeMap<u16, Version<'a>>,
}

impl<'a> Versions<'a> {
    pub fn matches_local(&self, index: u16, local: bool) -> bool {
        self.rows.is_none() || (index == elf::VER_NDX_LOCAL) == local
    }

    /// Includes the hidden bit for a non-default definition.
    pub fn index(&self, row: usize) -> Result<u16, ReadError> {
        match self.rows {
            None => Ok(elf::VER_NDX_GLOBAL),
            Some(rows) => Ok(half(rows.get(row).ok_or("missing client version index")?)),
        }
    }

    /// Imports may never name one of this same image's version definitions.
    pub fn lookup(&self, row: usize) -> Result<(u16, Option<Version<'a>>), ReadError> {
        let index = self.index(row)?;
        let version = match index {
            elf::VER_NDX_LOCAL | elf::VER_NDX_GLOBAL => None,
            _ => Some(*self.names.get(&index).ok_or("unknown client version index")?),
        };
        Ok((index, version))
    }
}

/// Match all obligations to the DT_VERNEED records. Each input pair
/// contains the required version and whether that use is weak.
pub fn read<'a, 'b>(
    view: &mut dynamic::Tables<'a>,
    provider: impl Fn(&[u8]) -> Option<usize>,
    requirements: impl Iterator<Item = (Version<'b>, bool)>,
    lld: bool,
    definitions: usize,
) -> Result<Versions<'a>, ReadError> {
    let mut expected = BTreeMap::<_, bool>::new();
    for (version, weak) in requirements {
        // LLD 23 and Bald's LLD personality mark a requirement weak only
        // when every use is weak. GNU ld 2.44 leaves this flag clear.
        *expected.entry(version).or_insert(true) &= weak;
    }
    let mut versions = Versions { rows: None, names: BTreeMap::new() };
    let rows = view.section(b".gnu.version");
    let needs = view.section(b".gnu.version_r");
    if expected.is_empty() && definitions == 0 {
        if rows.is_some() || needs.is_some() {
            return Err("unexpected client version tables".into());
        }
        return Ok(versions);
    }
    let rows = rows.ok_or("missing client versions")?;
    view.tags.require(elf::DT_VERSYM, rows.addr)?;
    if rows.size / 2 != view.symbols.size / 24 || rows.data.get(..2) != Some(&[0; 2]) {
        return Err("invalid client version index table".into());
    }
    versions.rows = Some(rows.data.as_chunks::<2>().0);
    if expected.is_empty() && needs.is_none() {
        return Ok(versions);
    }
    let needs = needs.ok_or("missing client version requirements")?;
    if needs.info == 0 {
        return Err("empty client version requirements".into());
    }
    view.tags.require(elf::DT_VERNEED, needs.addr)?;
    view.tags.require(elf::DT_VERNEEDNUM, needs.info as u64)?;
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
        let soname = dynamic::string(strings, word(&header[4..]))?;
        let provider = provider(soname).ok_or("unknown version provider")?;
        if !seen.insert(provider) {
            return Err("duplicate version provider".into());
        }
        for i in 0..count {
            let aux = entries.next().ok_or("short version auxiliary record")?;
            let index = half(&aux[6..]);
            let name = dynamic::string(strings, word(&aux[8..]))?;
            let next = if i + 1 == count { 0 } else { 16 };
            let weak = expected.remove(&(provider, name)).ok_or("wrong required version or provider")?;
            let flags = if lld && weak { elf::VER_FLG_WEAK } else { 0 };
            if word(aux) != hash::sysv(name)
                || half(&aux[4..]) != flags
                || word(&aux[12..]) != next
                || !(2..=elf::VERSYM_VERSION).contains(&index)
                || usize::from(index) - 2 < definitions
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
