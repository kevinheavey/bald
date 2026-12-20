//! Keep debug references out of reachability. Check section offsets and
//! strings while expanded bytes are available, then check machine addresses
//! once symbol selection, garbage collection and placement are complete.
use bald_validate_bindings::{Bindings, Error, debug::is_debug, gc::Discarded};
use bald_validate_elf::{Elf, ReadError, ReadError::Unsupported, Rela, Section};
use bald_validate_placement::Locations;
use std::collections::{BTreeMap, BTreeSet};

type Id = (usize, usize);

#[derive(Default)]
pub struct Fields {
    rows: Vec<(usize, Rela, u64)>,
    // File and symbol indices stay stable when GC clears unused bindings.
    undefined: BTreeMap<Id, u8>,
    tls: BTreeSet<usize>,
    /// Rows aimed into mergeable sections, by file: the pool places them.
    pub merged: BTreeMap<usize, Vec<Rela>>,
}

#[derive(Default)]
pub(crate) struct Pending {
    pub offsets: BTreeMap<Id, u64>,
    pub rows: Vec<(usize, Rela, u64)>,
}

fn string(data: &[u8], offset: u64) -> Result<&[u8], ReadError> {
    usize::try_from(offset)
        .ok()
        .and_then(|n| data.get(n..))
        .and_then(|s| s.split_inclusive(|&b| b == 0).next())
        .filter(|s| s.ends_with(&[0]))
        .ok_or_else(|| "bad DWARF string offset".into())
}

impl Pending {
    pub fn resolve(self, objects: &[Elf<'_>], sections: &[Section<'_>]) -> Result<Fields, ReadError> {
        let mut runtime = Fields::default();
        let outputs: BTreeMap<_, _> = sections.iter().filter(|s| is_debug(s)).map(|s| (s.name, s.data)).collect();
        for (file, r, actual) in self.rows {
            let obj = &objects[file];
            let sym = obj.symbols.get(r.symbol).ok_or("invalid DWARF symbol")?;
            let Some(target) = obj.sections.get(sym.section).filter(|s| is_debug(s)) else {
                if sym.section == 0 {
                    runtime.undefined.insert((file, r.symbol), sym.bind);
                }
                if matches!(r.kind, 17 | 21) {
                    runtime.tls.insert(file);
                }
                if obj.sections.get(sym.section).is_some_and(|s| s.flags & 0x12 == 0x12) {
                    runtime.merged.entry(file).or_default().push(r);
                }
                runtime.rows.push((file, r, actual));
                continue;
            };
            let offset = sym
                .value
                .checked_add_signed(r.addend)
                .filter(|&v| v <= target.size)
                .ok_or_else(|| Unsupported("DWARF target outside contribution".into()))?;
            if target.flags & 0x10 != 0 {
                let strings = outputs.get(target.name).ok_or("missing DWARF strings")?;
                if string(target.data, offset)? != string(strings, actual)? {
                    return Err("DWARF relocation selects a different string".into());
                }
            } else if self.offsets.get(&(file, sym.section)).and_then(|base| base.checked_add(offset)) != Some(actual) {
                return Err("wrong DWARF contribution offset".into());
            }
        }
        Ok(runtime)
    }
}

/// A shared library: no PT_INTERP.
fn library(out: &Elf<'_>) -> bool {
    out.kind == 3 && !out.segments.iter().any(|p| p.kind == 3)
}

/// Whether the output's dynamic symbol table has an undefined `name`.
fn imported(out: &Elf<'_>, name: &[u8]) -> bool {
    let Some(table) = out.sections.iter().find(|s| s.kind == 11) else { return false };
    let Some(strings) = out.sections.get(table.link).map(|s| s.data) else { return false };
    table.data.as_chunks::<24>().0.iter().skip(1).any(|row| {
        let at = u32::from_le_bytes([row[0], row[1], row[2], row[3]]) as usize;
        row[6..8] == [0, 0]
            && strings.get(at..).and_then(|s| s.strip_prefix(name)).is_some_and(|s| s.first() == Some(&0))
    })
}

/// The kept twin of a discarded COMDAT member, which a debug reference into
/// the member follows instead of taking the tombstone. GNU ld
/// (`_bfd_elf_check_kept_section`, `PRETEND`) resolves such a reference
/// against the same-named member of the copy of the group it kept, when both
/// are the same size: so a discarded inline copy's line table covers the kept
/// code, and a `.debug_macro` import names the kept header. It does this for
/// code and data (except thread-local) when the two define the same
/// symbols; LLD only for non-allocated members.
struct Twins<'o, 'a> {
    objects: &'o [Elf<'a>],
    signatures: Vec<Option<Vec<Option<&'a [u8]>>>>,
}

impl<'o, 'a> Twins<'o, 'a> {
    fn new(objects: &'o [Elf<'a>]) -> Self {
        Self { objects, signatures: vec![None; objects.len()] }
    }

    fn signatures(&mut self, file: usize) -> &[Option<&'a [u8]>] {
        let objects = self.objects;
        self.signatures[file]
            .get_or_insert_with(|| bald_validate_groups::signatures(&objects[file]).unwrap_or_default())
    }

    fn signature(&mut self, file: usize, section: usize) -> Option<&'a [u8]> {
        self.signatures(file).get(section).copied().flatten()
    }

    /// Where `section` of `file`, discarded, has its kept twin.
    fn kept(&mut self, (file, section): Id, lld: bool, dead: &Discarded, locations: &Locations) -> Option<u64> {
        const PROGBITS: u32 = 1;
        const ALLOC: u64 = 0x2;
        const TLS: u64 = 0x400;
        let objects = self.objects;
        let s = objects[file].sections.get(section)?;
        if s.kind != PROGBITS || s.flags & ALLOC != 0 && (lld || s.flags & TLS != 0) {
            return None;
        }
        let key = self.signature(file, section)?;
        // COMDAT selection keeps the first copy in input order.
        let owner = (0..objects.len()).find(|&f| self.signatures(f).contains(&Some(key)))?;
        if owner == file {
            return None;
        }
        let kept = &objects[owner];
        let twin = (0..kept.sections.len()).find(|&k| {
            let t = &kept.sections[k];
            self.signatures[owner].as_ref().is_some_and(|sigs| sigs.get(k) == Some(&Some(key)))
                && t.name == s.name
                && t.size == s.size
                && !dead.contains(&(owner, k))
                && (lld || defined(&objects[file], section) == defined(kept, k))
        })?;
        locations.get(&(owner, twin)).map(|l| l.address)
    }
}

/// The non-section symbols `section` defines, as GNU compares kept twins.
fn defined<'a>(obj: &Elf<'a>, section: usize) -> Vec<(&'a [u8], u8, u8, u8)> {
    let mut names: Vec<_> = obj
        .symbols
        .iter()
        .filter(|s| s.kind != 3 && s.section == section)
        .map(|s| (s.name, s.bind, s.kind, s.vis))
        .collect();
    names.sort_unstable();
    names
}

impl Fields {
    /// GNU shared links with section GC keep strong undefined names from
    /// retained DWARF without making the references runtime GC edges.
    pub fn debug_imports<'a>(
        &self,
        objects: &[Elf<'a>],
        bindings: &Bindings<'_>,
    ) -> Result<BTreeSet<&'a [u8]>, ReadError> {
        let mut names = BTreeSet::new();
        for (&(file, row), &bind) in &self.undefined {
            let s = objects[file].symbols[row];
            if bind != 1 || bindings.defines(s.name) {
                continue;
            }
            if (s.kind, s.vis, s.value, s.size) != (0, 0, 0, 0) || s.name == b"_GLOBAL_OFFSET_TABLE_" {
                return Err(Unsupported("nonstandard undefined DWARF symbol".into()));
            }
            names.insert(s.name);
        }
        Ok(names)
    }

    pub fn tls(&self, file: usize) -> bool {
        self.tls.contains(&file)
    }

    pub fn check(
        self,
        objects: &[Elf<'_>],
        bindings: &Bindings<'_>,
        (locations, pooled): (&Locations, impl Fn(usize, &Rela) -> Option<u64>),
        (dead, folded): (&Discarded, &Discarded),
        out: &Elf<'_>,
        lld: bool,
    ) -> Result<(), Error> {
        let tls = out.segments.iter().find(|p| p.kind == 7);
        let mut twins = Twins::new(objects);
        for (file, r, actual) in self.rows {
            let obj = &objects[file];
            let mut sym = obj.symbols[r.symbol];
            if sym.section == 0
                && let Some(&bind) = self.undefined.get(&(file, r.symbol))
            {
                sym.bind = bind;
            }
            // No regular definition: outside allocated sections S is 0, as LLD and
            // GNU ld write it, unless an executable may give the import a canonical PLT.
            let unbound = || library(out) || !imported(out, sym.name);
            let target = match bindings.target(file, r.symbol, sym) {
                Err(Error::Contradiction(_)) if unbound() => None,
                Ok(Some((owner, row))) if objects[owner].symbols[row].section == 0 && unbound() => None,
                other => other?,
            };
            let target_section = target.map(|(owner, row)| (owner, objects[owner].symbols[row].section));
            let discarded = target_section.is_some_and(|id| {
                dead.contains(&id) || lld && obj.sections[r.section].name != b".debug_line" && folded.contains(&id)
            });
            let twin = target.zip(target_section).filter(|&(_, id)| discarded && dead.contains(&id)).and_then(
                |((owner, row), id)| {
                    let address = twins.kept(id, lld, dead, locations)?;
                    Some(address.wrapping_add(objects[owner].symbols[row].value))
                },
            );
            let expected = if let Some(address) = twin {
                address.wrapping_add_signed(r.addend)
            } else if discarded {
                // The tombstone replaces the entire expression, including the addend.
                match obj.sections[r.section].name {
                    b".debug_ranges" => 1,
                    b".debug_loc" if lld => 1,
                    b".debug_names" if lld && r.kind == 10 => u32::MAX.into(),
                    b".debug_names" if lld => u64::MAX,
                    _ => 0,
                }
            } else {
                let merged = target.is_some_and(|(owner, row)| {
                    let section = objects[owner].sections.get(objects[owner].symbols[row].section);
                    section.is_some_and(|s| s.flags & 0x12 == 0x12)
                });
                let mut value = if merged {
                    pooled(file, &r).ok_or_else(|| Error::Unsupported("unplaced pooled DWARF target".into()))?
                } else {
                    bindings.resolved_address(objects, locations, target)?
                };
                if matches!(r.kind, 17 | 21) {
                    let base = tls.ok_or_else(|| Error::Contradiction("missing DWARF TLS module".into()))?.vaddr;
                    value = value.checked_sub(base).ok_or_else(|| Error::Contradiction("invalid DTPOFF".into()))?;
                }
                value.wrapping_add_signed(r.addend)
            };
            if actual != expected {
                let name = String::from_utf8_lossy(obj.sections[r.section].name);
                return Err(Error::Contradiction(format!(
                    "input {file} {name}+{:#x}: wrong relocated debug bytes, expected {expected:#x}, got {actual:#x}",
                    r.offset
                )));
            }
        }
        Ok(())
    }
}
