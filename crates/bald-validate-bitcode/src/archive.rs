//! Indexed GNU archives containing LLVM modules only. Admit the case
//! where exactly one member is demanded per archive at each step. This makes the
//! resulting backend order independent of the archive scan strategy.
use crate::{Binding, Module, Result, Stage, read};
use object::archive::Header;
use object::read::archive::{ArchiveFile, ArchiveKind};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy)]
pub struct Member<'a> {
    pub name: &'a str,
    pub offset: u64,
    pub data: &'a [u8],
}

struct Archive<'a> {
    files: Vec<(Member<'a>, Module<'a>)>,
    exports: BTreeMap<&'a str, usize>,
}

fn inspect(bytes: &[u8], stage: Stage) -> Result<Archive<'_>> {
    let invalid = |_: object::Error| "malformed LLVM archive";
    let archive = ArchiveFile::parse(bytes).map_err(invalid)?;
    if archive.kind() != ArchiveKind::Gnu || archive.is_thin() || stage == Stage::PostImport {
        return Err("expected regular GNU archive of original modules");
    }
    let mut index = archive.symbols().map_err(invalid)?.ok_or("missing LLVM archive index")?;
    let mut names = BTreeSet::new();
    let mut exports = BTreeMap::new();
    let mut files = Vec::new();
    for item in archive.members() {
        let member = item.map_err(invalid)?;
        let name = std::str::from_utf8(member.name()).map_err(|_| "invalid LLVM member name")?;
        if !name.ends_with(".o")
            || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b"._-".contains(&b))
            || !names.insert(name)
        {
            return Err("expected unique simple LLVM member names");
        }
        let offset = member
            .file_range()
            .0
            .checked_sub(std::mem::size_of::<Header>() as u64)
            .ok_or("invalid LLVM member offset")?;
        let data = member.data(bytes).map_err(invalid)?;
        let module = read(data, stage)?;
        for &(symbol, binding) in &module.symbols {
            if binding == Binding::Undefined {
                continue;
            }
            let row = index.next().ok_or("missing LLVM archive export")?.map_err(invalid)?;
            if row.name() != symbol.as_bytes()
                || row.offset().0 != offset
                || exports.insert(symbol, files.len()).is_some()
            {
                return Err("wrong or ambiguous LLVM archive index");
            }
        }
        files.push((Member { name, offset, data }, module));
    }
    if index.next().is_some() || files.is_empty() {
        return Err("unexpected LLVM archive index rows");
    }
    Ok(Archive { files, exports })
}

/// Resolve a chain of outstanding IR declarations. Native references and
/// definitions of candidate archive names need order-sensitive selection
/// and are explicitly outside this profile.
pub fn select<'a>(
    archives: &[&'a [u8]],
    stage: Stage,
    direct: &[Module<'_>],
    native: &BTreeSet<&[u8]>,
) -> Result<Vec<(usize, Member<'a>)>> {
    let mut files = Vec::new();
    let mut exports = BTreeMap::new();
    for (i, &archive) in archives.iter().enumerate() {
        let archive = inspect(archive, stage)?;
        for (name, member) in archive.exports {
            if native.contains(name.as_bytes()) {
                return Err("mixed native and IR archive demand");
            }
            if exports.insert(name, (i, member)).is_some() {
                return Err("ambiguous cross-archive LLVM export");
            }
        }
        files.push(archive.files);
    }
    let mut pending = BTreeSet::new();
    let mut seen = BTreeSet::new();
    let direct = direct.iter().flat_map(|m| &m.symbols);
    let defined =
        direct.clone().filter_map(|&(name, b)| (b != Binding::Undefined).then_some(name)).collect::<BTreeSet<_>>();
    let needed = |name: &str| exports.get(name).copied().filter(|_| !defined.contains(name));
    for &(name, b) in direct {
        if b == Binding::Undefined
            && let Some(index) = needed(name)
        {
            pending.insert(index);
        }
    }
    let mut result = Vec::new();
    // GNU scans the archives in command order. A backwards demand
    // could be selected by LLD but missed by GNU. Admit neither case.
    while let Some((i, j)) = pending.pop_first() {
        if pending.first().is_some_and(|&(k, _)| k == i) {
            return Err("simultaneously demanded LLVM archive members");
        }
        seen.insert((i, j));
        result.push((i, files[i][j].0));
        for &(name, b) in &files[i][j].1.symbols {
            if b == Binding::Undefined
                && let Some(index) = needed(name)
                && !seen.contains(&index)
            {
                if index.0 < i {
                    return Err("backwards LLVM archive demand");
                }
                pending.insert(index);
            }
        }
    }
    Ok(result)
}
