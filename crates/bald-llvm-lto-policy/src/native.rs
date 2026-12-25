use anyhow::{Result, ensure};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

pub struct Group<'a> {
    pub name: Cow<'a, [u8]>,
    pub flags: u32,
}
pub struct Symbol<'a> {
    pub name: Cow<'a, [u8]>,
    pub common_size: u64,
    pub comdat: i64,
    pub flags: u32,
}
pub struct File<'a> {
    pub groups: Vec<Group<'a>>,
    pub symbols: Vec<Symbol<'a>>,
}
impl File<'_> {
    /// Whether `symbol` is the one its COMDAT group is named for.
    fn leads(&self, symbol: &Symbol<'_>) -> bool {
        usize::try_from(symbol.comdat).is_ok_and(|group| self.groups[group].name == symbol.name)
    }
}
impl Symbol<'_> {
    fn undefined(&self) -> bool {
        self.flags & 1 != 0
    }
    fn weak(&self) -> bool {
        self.flags & 2 != 0
    }
    fn common(&self) -> bool {
        self.flags & 4 != 0
    }
    /// Listed in `llvm.used`, or a name code generation may call.
    fn used(&self) -> bool {
        self.flags & 8 != 0
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Mode {
    SelectComdats,
    Coff,
    Probe,
    NativePrevailing,
}

/// The `llvm.used` names of the copies about to be `rejected`. LLVM keeps a
/// name that any module marks used, but discarding the copy also discards the
/// mark, while a probe's `/INCLUDE` for it may already be on its way.
pub fn used_in(files: &[File<'_>], rejected: &[(usize, Vec<u8>)]) -> Vec<Vec<u8>> {
    let used = files.iter().enumerate().flat_map(|(module, file)| {
        file.symbols.iter().filter(|symbol| symbol.used()).map(move |symbol| (module, file, symbol))
    });
    let mut used = used.peekable();
    if rejected.is_empty() || used.peek().is_none() {
        return Vec::new();
    }
    let rejected: BTreeSet<_> = rejected.iter().map(|(module, name)| (*module, name.as_slice())).collect();
    used.filter(|(module, file, symbol)| match usize::try_from(symbol.comdat) {
        Ok(group) => rejected.contains(&(*module, file.groups[group].name.as_ref())),
        Err(_) => rejected.contains(&(*module, [b"\0".as_slice(), symbol.name.as_ref()].concat().as_slice())),
    })
    .map(|(_, _, symbol)| symbol.name.to_vec())
    .collect()
}

pub fn plan(
    mode: Mode,
    files: &[File<'_>],
    policy: bald_lto_request::decode::SymbolPolicy<'_>,
    force_multiple: bool,
    mut emit: impl FnMut(u32, usize, &[u8]),
) -> Result<()> {
    let bald_lto_request::decode::SymbolPolicy { native, visible, interposable } = policy;
    let native: BTreeSet<_> = native.iter().copied().collect();
    if mode == Mode::SelectComdats {
        let mut groups = BTreeMap::new();
        for file in files {
            for group in &file.groups {
                let entry = groups.entry(group.name.as_ref()).or_insert((0, false));
                entry.0 += 1;
                entry.1 |= group.flags & 1 != 0;
            }
        }
        let selected: BTreeSet<_> = groups
            .into_iter()
            .filter_map(|(name, (count, dependent))| {
                ((count > 1 && dependent) || native.contains(name)).then_some(name)
            })
            .collect();
        for &name in &selected {
            emit(0, 0, name);
        }
        for file in files {
            for symbol in &file.symbols {
                if symbol.flags & 16 != 0
                    && symbol.weak()
                    && !symbol.undefined()
                    && symbol.comdat < 0
                    && native.contains(symbol.name.as_ref())
                {
                    emit(0, 0, &[b"\0".as_slice(), symbol.name.as_ref()].concat());
                }
            }
        }
        // Ordinary ANY groups have one whole-group winner. Remove losers before
        // LLVM can inline a non-ODR body from a discarded group.
        let mut chosen = BTreeSet::new();
        for (i, file) in files.iter().enumerate() {
            for group in &file.groups {
                if !selected.contains(group.name.as_ref()) && !chosen.insert(group.name.as_ref()) {
                    emit(1, i, group.name.as_ref());
                }
            }
        }
        return Ok(());
    }
    let probe = mode == Mode::Probe;
    let visible: BTreeSet<_> = visible.iter().copied().collect();
    let interposable: BTreeSet<_> = interposable.iter().copied().collect();
    let mut winners: BTreeMap<&[u8], (usize, usize)> = BTreeMap::new();
    let mut comdats = BTreeMap::new();
    for (i, file) in files.iter().enumerate() {
        for (j, symbol) in file.symbols.iter().enumerate() {
            if symbol.undefined() {
                continue;
            }
            if symbol.comdat >= 0 {
                let group = &file.groups[symbol.comdat as usize];
                if !probe && group.flags & 2 != 0 {
                    continue;
                }
                if *comdats.entry(group.name.as_ref()).or_insert(i) != i {
                    continue;
                }
            }
            let Some(&(old_file, old_symbol)) = winners.get(symbol.name.as_ref()) else {
                winners.insert(symbol.name.as_ref(), (i, j));
                continue;
            };
            let old = &files[old_file].symbols[old_symbol];
            let duplicate = || format!("duplicate LLVM symbol: {}", String::from_utf8_lossy(symbol.name.as_ref()));
            // A COFF COMDAT is no weak definition, whatever the IR calls it:
            // only another COMDAT may share its leader's name.
            let strong = |symbol: &Symbol<'_>| !symbol.weak() && !symbol.common();
            let clash = |file: &File<'_>, leader: &Symbol<'_>, other: &Symbol<'_>| {
                file.leads(leader) && other.comdat < 0 && strong(other)
            };
            ensure!(
                force_multiple
                    || mode != Mode::Coff
                    || !clash(&files[old_file], old, symbol) && !clash(file, symbol, old),
                duplicate()
            );
            if strong(old) && strong(symbol) {
                ensure!(force_multiple, duplicate());
                emit(3, i, symbol.name.as_ref());
            }
            if (old.weak() && symbol.weak() && symbol.flags & 16 != 0 && (old.comdat < 0 || symbol.comdat >= 0))
                || (old.weak() && !symbol.weak() && !symbol.common())
                || (old.common() && !symbol.common())
                || (old.common() && symbol.common() && symbol.common_size > old.common_size)
            {
                winners.insert(symbol.name.as_ref(), (i, j));
            }
        }
    }
    for (i, file) in files.iter().enumerate() {
        let bits: Vec<_> = file
            .symbols
            .iter()
            .enumerate()
            .map(|(j, symbol)| {
                let winner = winners.get(symbol.name.as_ref());
                let in_native = native.contains(symbol.name.as_ref());
                // Mach-O selects native weak winners before invoking LLVM. This
                // also covers weak IR aliases emitted as strong private externs.
                // A variable's IR copy still prevails: ThinLTO would otherwise
                // fold reads of a copy it treats as read-only, missing native
                // writes; the native body still wins the final link.
                let prevailing = !symbol.undefined()
                    && winner == Some(&(i, j))
                    && !(mode == Mode::NativePrevailing && symbol.weak() && in_native && symbol.flags & 32 == 0);
                let selected_group = symbol.comdat >= 0 && file.groups[symbol.comdat as usize].flags & 6 == 4;
                let visible =
                    probe || visible.contains(symbol.name.as_ref()) || symbol.used() || in_native || selected_group;
                // The COFF selector only compared native contributions for groups
                // whose leader collides. Unrelated associates remain interposable.
                let collision = in_native
                    && (probe
                        || symbol.comdat < 0
                        || !native.contains(file.groups[symbol.comdat as usize].name.as_ref()));
                let wrapped = symbol.flags & 16 != 0 && interposable.contains(symbol.name.as_ref());
                let redefined = probe || wrapped;
                let final_definition = !probe
                    && !collision
                    && (wrapped || !interposable.contains(symbol.name.as_ref()))
                    && winner.is_some()
                    // COFF's dllimport spelling resolves through an IAT slot.
                    // dso_local on the IR declaration drops that indirection.
                    && !(mode == Mode::Coff && symbol.undefined() && symbol.name.starts_with(b"__imp_"));
                u8::from(prevailing)
                    | (u8::from(visible) << 1)
                    | (u8::from(final_definition) << 2)
                    | (u8::from(redefined) << 3)
            })
            .collect();
        emit(2, i, &bits);
    }
    Ok(())
}
