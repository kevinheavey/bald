//! The versions that the output needs from its libraries, and their numbers.
use anyhow::Result;
use bald_dynamic::SharedObject;
use bald_elf_hash::elf_hash;
use bald_elf_types::{VER_NDX_GLOBAL, VER_NDX_LOCAL, VERSYM_HIDDEN};
use bald_input_types::{DsoId, GlobalId};
use bald_layout_types::{DynStringOffset, VerNeed, VersionRequirement};
use bald_resolve_types::Global;
use rustc_hash::FxHashMap;
use std::hash::Hash;

use crate::base::append_string;

const VER_FLG_WEAK: u16 = 2;

/// A version of a library. The names are `&[u8]`. Aeneas can't follow a map in a loop whose keys are references, only one with keys of any type.
pub(crate) type Version<N> = (DsoId, N);

pub(crate) trait Name: AsRef<[u8]> + Copy + Eq + Hash {}

impl Name for &[u8] {}

pub(crate) struct Need<N> {
    pub(crate) version: Version<N>,
    pub(crate) record: VersionRequirement,
}

pub(crate) struct Needs<N> {
    numbers: FxHashMap<Version<N>, u16>,
    /// In the order of the numbers, from `first` on.
    pub(crate) list: Vec<Need<N>>,
    first: u16,
}

impl<N: Name> Needs<N> {
    /// Definitions and needs share the numbers. Those below `first` are taken.
    pub(crate) fn after_definitions(first: u16) -> Self {
        Self { numbers: FxHashMap::default(), list: Vec::new(), first }
    }

    /// The number of the version. A new one gets the next number, a record and its name in `dynstr`.
    /// The record stays weak while all uses are.
    pub(crate) fn number(&mut self, dynstr: &mut Vec<u8>, version: Version<N>, weak: bool) -> Result<u16> {
        if let Some(&index) = self.numbers.get(&version) {
            if !weak {
                self.list[(index - self.first) as usize].record.flags = 0;
            }
            return Ok(index);
        }
        let index = self.first as usize + self.list.len();
        validate_version_count(index + 1)?;
        let index = index as u16;
        let text = version.1.as_ref();
        let name = append_checked(dynstr, text)?;
        let flags = if weak { VER_FLG_WEAK } else { 0 };
        self.numbers.insert(version, index);
        self.list.push(Need { version, record: VersionRequirement { hash: elf_hash(text), index, flags, name } });
        Ok(index)
    }

    /// One record for each library that a version comes from, in the order of the libraries.
    fn records(
        self,
        dynstr: &mut Vec<u8>,
        dsos: &[SharedObject],
        needed_names: &[DynStringOffset],
    ) -> Result<Vec<VerNeed>> {
        let mut by_library = vec![Vec::new(); dsos.len()];
        for need in self.list {
            by_library[need.version.0.index()].push(need.record);
        }
        let mut records = Vec::new();
        for (object, auxes) in dsos.iter().zip(by_library) {
            if !auxes.is_empty() {
                let name = object.soname.as_slice();
                let soname_off = match find_name(dynstr, needed_names, name) {
                    Some(offset) => offset,
                    None => append_checked(dynstr, name)?,
                };
                records.push(VerNeed { soname_off, auxes });
            }
        }
        Ok(records)
    }
}

pub(crate) fn validate_version_count(next_index: usize) -> Result<()> {
    anyhow::ensure!(next_index <= VERSYM_HIDDEN as usize, "ELF version index count exceeds the 15-bit namespace");
    Ok(())
}

fn append_checked(dynstr: &mut Vec<u8>, text: &[u8]) -> Result<DynStringOffset> {
    anyhow::ensure!(
        text.len() < u32::MAX as usize && dynstr.len() < u32::MAX as usize - text.len(),
        "version requirement string table exceeds 4 GiB"
    );
    Ok(append_string(dynstr, text))
}

/// The first of the `offsets` with this name.
fn find_name(dynstr: &[u8], offsets: &[DynStringOffset], name: &[u8]) -> Option<DynStringOffset> {
    for &offset in offsets {
        let tail = &dynstr[offset.index()..];
        if tail.starts_with(name) && tail.get(name.len()) == Some(&0) {
            return Some(offset);
        }
    }
    None
}

/// GNU ld prepends each new file and each new version to its list
/// (`_bfd_elf_link_find_version_dependencies`): the latest first.
fn latest_first(records: &mut [VerNeed]) {
    for need in records.iter_mut() {
        need.auxes.reverse();
    }
    records.sort_by_key(|need| std::cmp::Reverse(need.auxes.last().map(|aux| aux.index)));
}

/// What has to have a number.
pub(crate) struct Uses<'a, N> {
    pub(crate) lld: bool,
    /// The version of each of `dynsyms` in its library, or the number of an own one.
    pub(crate) provided: &'a [Result<Version<N>, u16>],
    pub(crate) dynsyms: &'a [GlobalId],
    pub(crate) globals: &'a [Global<'a>],
    /// Those of the other names of copied variables.
    pub(crate) aliases: &'a [Option<Version<N>>],
    /// Versions of glibc that no symbol has: see [`number_features`].
    pub(crate) features: &'a [N],
}

/// The numbers for `.gnu.version`, and the records of the libraries.
/// `named` definitions have the numbers from 2 on.
pub(crate) fn assign<N: Name>(
    dynstr: &mut Vec<u8>,
    dsos: &[SharedObject],
    needed_names: &[DynStringOffset],
    named: u16,
    uses: &Uses<'_, N>,
) -> Result<(Vec<u16>, Vec<VerNeed>)> {
    let mut needs = Needs::after_definitions(2 + named);
    let mut symbols = Vec::with_capacity(1 + uses.provided.len() + uses.aliases.len());
    symbols.push(VER_NDX_LOCAL);
    number_symbols(dynstr, &mut needs, uses, &mut symbols)?;
    number_aliases(dynstr, &mut needs, uses.aliases, &mut symbols)?;
    number_features(dynstr, &mut needs, dsos, uses)?;
    let mut records = needs.records(dynstr, dsos, needed_names)?;
    if !uses.lld {
        latest_first(&mut records);
    }
    Ok((symbols, records))
}

fn number_symbols<N: Name>(
    dynstr: &mut Vec<u8>,
    needs: &mut Needs<N>,
    uses: &Uses<'_, N>,
    symbols: &mut Vec<u16>,
) -> Result<()> {
    for (provided, global) in uses.provided.iter().zip(uses.dynsyms) {
        let number = match *provided {
            Ok(version) => {
                needs.number(dynstr, version, uses.lld && uses.globals[global.index()].strong_ref().is_none())?
            }
            Err(number) => number,
        };
        symbols.push(number);
    }
    Ok(())
}

pub(crate) fn number_aliases<N: Name>(
    dynstr: &mut Vec<u8>,
    needs: &mut Needs<N>,
    versions: &[Option<Version<N>>],
    symbols: &mut Vec<u16>,
) -> Result<()> {
    for version in versions {
        let number = match *version {
            Some(version) => needs.number(dynstr, version, false)?,
            None => VER_NDX_GLOBAL,
        };
        symbols.push(number);
    }
    Ok(())
}

/// The versions of glibc that mark packed relocations and marked PLTs: the first ones whose loader reads them.
static MARKS: [&[u8]; 2] = [b"GLIBC_ABI_DT_RELR", b"GLIBC_2.36"];

/// Those for what the output uses.
pub(crate) fn features(relr: bool, marked_plt: bool) -> &'static [&'static [u8]] {
    match (relr, marked_plt) {
        (true, true) => &MARKS,
        (true, false) => &MARKS[..1],
        (false, true) => &MARKS[1..],
        (false, false) => &[],
    }
}

/// The libraries `libc.so.*` that the output already needs a version `GLIBC_2.*` of.
fn glibcs<N: Name>(needs: &[Need<N>], dsos: &[SharedObject]) -> Vec<DsoId> {
    let mut found: Vec<DsoId> = Vec::new();
    for need in needs {
        if is_glibc(need, dsos) {
            add_once(&mut found, need.version.0);
        }
    }
    found.sort_unstable();
    found
}

fn is_glibc<N: Name>(need: &Need<N>, dsos: &[SharedObject]) -> bool {
    let (dso, name) = need.version;
    name.as_ref().starts_with(b"GLIBC_2.") && dsos[dso.index()].soname.starts_with(b"libc.so.")
}

fn add_once(found: &mut Vec<DsoId>, dso: DsoId) {
    if !found.contains(&dso) {
        found.push(dso);
    }
}

/// GNU ld and lld ask a libc for a version that marks a feature, such as packed relocations,
/// only if the output already requires a GLIBC_2.* version of it (one dropped by --as-needed,
/// or needed without versioned references, gets no bare requirement), even one that lacks
/// the version: an older glibc then refuses the output instead of
/// leaving RELR words unrelocated. lld asks every such libc, GNU ld the first.
fn number_features<N: Name>(
    dynstr: &mut Vec<u8>,
    needs: &mut Needs<N>,
    dsos: &[SharedObject],
    uses: &Uses<'_, N>,
) -> Result<()> {
    if uses.features.is_empty() {
        return Ok(());
    }
    let mut libcs = glibcs(&needs.list, dsos);
    if !uses.lld {
        libcs.truncate(1);
    }
    for &version in uses.features {
        number_feature(dynstr, needs, &libcs, version)?;
    }
    Ok(())
}

fn number_feature<N: Name>(dynstr: &mut Vec<u8>, needs: &mut Needs<N>, libcs: &[DsoId], version: N) -> Result<()> {
    for &dso in libcs {
        needs.number(dynstr, (dso, version), false)?;
    }
    Ok(())
}
