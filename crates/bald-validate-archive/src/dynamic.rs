//! Restrict archive selection to cases where dynamic objects cannot change
//! the ordered static pulls. The client checker still owes all DSO binding,
//! as-needed, symbol-version and loader obligations.
use crate::{Error, Error::Unsupported, Input, Mode, Name, Object, Operand};
use object::elf;
use object::{LittleEndian as Le, SymbolIndex, read::elf::FileHeader};
use std::collections::{BTreeMap, BTreeSet};
type Requirement<'a> = (Name<'a>, Name<'a>);

#[derive(Clone, Copy)]
pub struct Member<'a> {
    pub index: usize,
    pub name: &'a [u8],
    pub thin: bool,
}

pub(super) type Owners<'a> = Vec<(usize, Option<Member<'a>>)>;

pub struct Selection<'a> {
    /// Selected regular inputs in object order, including PIE archive members.
    pub owners: Owners<'a>,
    pub objects: Vec<&'a [u8]>,
    /// Indices into the ordered argument list, retaining repeated libraries.
    pub shared: Vec<usize>,
}

#[derive(Default)]
pub(super) struct Scope<'a> {
    unconditional: bool,
    defined: BTreeSet<Name<'a>>,
    requirements: BTreeMap<Name<'a>, BTreeSet<Option<Requirement<'a>>>>,
    files: Vec<(usize, &'a [u8])>,
}

pub fn select<'a>(mode: Mode, inputs: &[Input<'a>], entry: Option<Name<'a>>) -> Result<Selection<'a>, Error> {
    selected(mode, inputs, Some(entry.unwrap_or(b"_start")), false)
}

/// The caller must check that no DSO is subject to --as-needed.
pub fn select_eager<'a>(mode: Mode, inputs: &[Input<'a>], entry: Option<Name<'a>>) -> Result<Selection<'a>, Error> {
    selected(mode, inputs, Some(entry.unwrap_or(b"_start")), true)
}

/// Shared links have no implicit entry demand, even if an archive can
/// supply _start. All ordinary strong references still participate.
pub fn select_shared<'a>(mode: Mode, inputs: &[Input<'a>]) -> Result<Selection<'a>, Error> {
    selected(mode, inputs, None, false)
}

fn selected<'a>(
    mode: Mode,
    inputs: &[Input<'a>],
    entry: Option<Name<'a>>,
    eager: bool,
) -> Result<Selection<'a>, Error> {
    let mut scope = Scope { unconditional: eager, ..Scope::default() };
    let mut owners = Vec::new();
    let objects = crate::ordered(mode, inputs, entry, Some(&mut scope), Some(&mut owners), None)?;
    Ok(Selection { objects, owners, shared: scope.files.into_iter().map(|(i, _)| i).collect() })
}

impl<'a> Scope<'a> {
    pub(super) fn record(&mut self, i: usize, input: &Input<'a>) -> Result<(), Error> {
        if input.whole_archive || !input.thin.is_empty() {
            return Err(Unsupported("unexpected archive state on shared library".into()));
        }
        let dso = bald_validate_elf::parse_pie(input.bytes).map_err(|e| Unsupported(e.to_string()))?;
        if input.native_only {
            crate::require_native(&dso)?;
        }
        let mut tables = dso.sections.iter().filter(|s| s.kind == elf::SHT_DYNSYM);
        let invalid = || Unsupported("expected one ordinary dynamic symbol table".into());
        let symbols = tables.next().ok_or_else(invalid)?;
        let strings = dso.sections.get(symbols.link).filter(|s| s.kind == elf::SHT_STRTAB).ok_or_else(invalid)?;
        if tables.next().is_some() || symbols.data.get(..24) != Some(&[0; 24]) || strings.data.first() != Some(&0) {
            return Err(invalid());
        }
        // Overapproximate both sets: even weak, hidden or versioned symbols
        // count as possible conflicts. ELF64 widths are checked by parse_pie.
        let entries = object::pod::slice_from_all_bytes::<elf::Sym64<Le>>(symbols.data).map_err(|_| invalid())?;
        let sections = elf::FileHeader64::<Le>::parse(input.bytes)
            .and_then(|h| h.sections(Le, input.bytes))
            .map_err(|_| invalid())?;
        let versions = sections.versions(Le, input.bytes).map_err(|_| invalid())?;
        for (row, symbol) in entries.iter().enumerate().skip(1) {
            let name =
                bald_validate_elf::dynamic::string(strings.data, symbol.st_name.get(Le)).map_err(|_| invalid())?;
            if name.contains(&b'@') {
                return Err(Unsupported("version suffix in raw DSO symbol name".into()));
            }
            if symbol.st_shndx.get(Le) == elf::SHN_UNDEF {
                let version = match &versions {
                    Some(v) => v.version(v.version_index(Le, SymbolIndex(row))).map_err(|_| invalid())?,
                    None => None,
                };
                let required = version.and_then(|v| {
                    let owner = v.file()?;
                    (bald_validate_elf::hash::sysv(v.name()) == v.hash()).then_some((owner, v.name()))
                });
                self.requirements.entry(name).or_default().insert(required);
            } else {
                self.defined.insert(name);
            }
        }
        self.files.push((i, input.bytes));
        Ok(())
    }

    // Only the default foo@@V can satisfy an unqualified demand for foo.
    pub(super) fn check_aliases(&self, objects: &[Object<'a>], selected: &[usize]) -> Result<(), Error> {
        if !objects.iter().flat_map(|o| &o.definitions).any(|(n, _)| n.contains(&b'@')) {
            return Ok(());
        }
        let chosen: BTreeSet<_> = selected.iter().copied().collect();
        let plain: BTreeSet<_> = objects.iter().flat_map(|o| o.tls.iter().map(|&(n, _)| n)).collect();
        // A direct foo@@V may serve a plain call if no archive member,
        // ordinary definition or DSO can supply or demand a competing row.
        let mut defaults = BTreeMap::new();
        let mut definitions = BTreeSet::new();
        for o in objects {
            for &(name, _) in &o.definitions {
                definitions.insert(name);
                if let Some(at) = name.windows(2).position(|s| s == b"@@") {
                    let direct = o.member.is_none();
                    defaults.entry(&name[..at]).and_modify(|v| *v = false).or_insert(direct);
                }
            }
        }
        for (i, o) in objects.iter().enumerate() {
            for &(name, _) in &o.definitions {
                let Some(at) = name.iter().position(|&b| b == b'@') else { continue };
                let base = &name[..at];
                let active = chosen.contains(&i) || name[at + 1..].contains(&b'@') || at + 1 == name.len();
                let ambiguous =
                    plain.contains(base) && (definitions.contains(base) || defaults.get(base) != Some(&true));
                if self.requirements.contains_key(base) || active && (self.defined.contains(base) || ambiguous) {
                    return Err(Unsupported("versioned export participates in symbol selection".into()));
                }
            }
        }
        Ok(())
    }

    // An unconditional DSO can satisfy plain function demands before
    // any lazy candidate. A second name may still extract that member,
    // in which case the client must check the regular winner's export.
    pub(super) fn discharge(&mut self, ops: &[Operand], objects: &mut [Object<'a>], entry: &[u8]) {
        let [(pos, data)] = self.files.as_slice() else { return };
        if !self.unconditional || !self.requirements.is_empty() || ops.iter().any(|op| op.group.is_some()) {
            return;
        }
        let Ok(provider) = bald_validate_provider::read(data) else { return };
        let earlier = &objects[..ops[*pos].objects.start];
        let mut excluded: BTreeSet<_> = objects.iter().flat_map(|o| o.non_plain.iter().copied()).collect();
        excluded.extend(earlier.iter().flat_map(|o| o.definitions.iter().map(|&(n, _)| n)));
        let mut supplied = BTreeSet::new();
        for e in provider.exports().iter().filter(|e| e.default && e.version.is_none()) {
            let s = e.symbol;
            let plain = (s.kind, s.bind, s.vis) == (elf::STT_FUNC, elf::STB_GLOBAL, elf::STV_DEFAULT);
            if plain && s.name != entry && !excluded.contains(s.name) {
                supplied.insert(s.name);
            }
        }
        for obj in objects {
            obj.demands.retain(|name| !supplied.contains(name));
        }
        self.defined.retain(|name| !supplied.contains(name));
    }

    pub(super) fn check(&self, operands: &[Operand], objects: &[Object<'a>], selected: &[usize]) -> Result<(), Error> {
        let &(first, _) = self.files.first().ok_or_else(|| Unsupported("no explicit shared library".into()))?;
        if self.unconditional && first == 0 {
            // Every possible provider of DSO imports is outside the
            // archives. The client still checks versions and DT_NEEDED.
            if self.requirements.keys().any(|n| !self.defined.contains(n)) {
                return Err(Unsupported("missing leading provider for DSO imports".into()));
            }
            if objects.iter().flat_map(|o| &o.definitions).any(|(name, _)| self.defined.contains(name)) {
                return Err(Unsupported("regular definition competes with leading provider".into()));
            }
            return Ok(());
        }
        let providers: Vec<_> = self
            .files
            .iter()
            .filter_map(|(i, data)| bald_validate_provider::read(data).ok().map(|p| (*i, p)))
            .collect();
        let chosen: BTreeSet<_> = selected.iter().copied().collect();
        let conflict = |(n, _): &(Name<'_>, bool)| self.defined.contains(n) || self.requirements.contains_key(n);
        for (pos, operand) in operands.iter().enumerate() {
            for i in operand.objects.clone() {
                let obj = &objects[i];
                let chosen = chosen.contains(&i);
                if chosen && pos > first && (!obj.demands.is_empty() || obj.tls.iter().any(conflict)) {
                    return Err(Unsupported("nonisolated input after shared library".into()));
                }
                if !operand.lazy {
                    continue;
                }
                for &(name, _) in &obj.definitions {
                    let label = || String::from_utf8_lossy(name);
                    if chosen && self.defined.contains(name) && !obj.regular_winners.contains(name) {
                        return Err(Unsupported(format!(
                            "archive pull competes with a shared definition at {pos}: {:?}",
                            label()
                        )));
                    }
                    // Only an exact, already available version provider excludes a DSO pull.
                    let Some(uses) = self.requirements.get(name) else { continue };
                    for need in uses {
                        let available = need.is_some_and(|(owner, version)| {
                            providers.iter().any(|(index, lib)| {
                                (pos < first || *index < pos)
                                    && lib.soname() == owner
                                    && lib.lookup(name, Some(version)).is_some()
                            })
                        });
                        if !available {
                            return Err(Unsupported(format!(
                                "DSO reference could cause an archive pull at {pos}: {:?}",
                                label()
                            )));
                        }
                    }
                }
            }
        }
        Ok(())
    }
}
