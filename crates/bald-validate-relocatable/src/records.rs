//! Put both sides in the output section coordinate system. Named symbols
//! move by changing st_value. A section symbol still denotes offset zero,
//! so its contribution displacement moves into r_addend instead.
use crate::{Coverage, Error, Place};
use bald_validate_elf::{Elf, Symbol};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Named<'a> {
    name: &'a [u8],
    bind: u8,
    kind: u8,
    section: usize,
    value: u64,
    size: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Target<'a> {
    Global(&'a [u8]),
    Local(Named<'a>),
    Section(usize),
}

struct Field<'a> {
    target: Target<'a>,
    kind: u32,
    addend: i64,
}

pub(super) type Site = (usize, u64);

pub(super) enum Origin<'a> {
    Input,
    FinalInput(&'a BTreeMap<Site, Site>),
    Output,
}

#[derive(Default)]
pub(super) struct Records<'a> {
    globals: BTreeMap<&'a [u8], Named<'a>>,
    locals: BTreeMap<Named<'a>, usize>,
    fields: BTreeMap<Site, Field<'a>>,
}

fn named<'a>(elf: &Elf<'a>, s: Symbol<'a>, place: Option<Place>) -> Result<Named<'a>, String> {
    if s.name.is_empty() || s.kind > 2 || s.bind > 2 || s.vis != 0 {
        return Err("unsupported named symbol metadata".into());
    }
    let (section, value) = if s.section == 0 {
        if s.bind == 0 || s.value != 0 || s.size != 0 {
            return Err("invalid undefined symbol".into());
        }
        (0, 0)
    } else {
        let p = place.ok_or("symbol outside ordinary sections")?;
        let section = elf.sections.get(s.section).ok_or("invalid symbol section")?;
        let relative = s.value.checked_sub(section.addr).ok_or("symbol before contribution")?;
        if relative > section.size || s.size > section.size - relative {
            return Err("symbol exceeds contribution".into());
        }
        (p.section, p.offset + relative)
    };
    Ok(Named { name: s.name, bind: s.bind, kind: s.kind, section, value, size: s.size })
}

impl<'a> Records<'a> {
    fn global(&mut self, s: Named<'a>, output: bool) -> Result<(), String> {
        let Some(old) = self.globals.get_mut(s.name) else {
            self.globals.insert(s.name, s);
            return Ok(());
        };
        // One nonlocal row survives per name. Definitions beat references,
        // strong beats weak and the first weak definition survives ties.
        if output || s.bind == 1 && old.bind == 1 && old.section != 0 && s.section != 0 {
            return Err(format!("duplicate nonlocal definition {:?}", String::from_utf8_lossy(s.name)));
        }
        if old.section == 0 && s.section == 0 && old.kind != s.kind {
            return Err("incompatible undefined symbol declarations".into());
        }
        if (s.section != 0, s.bind == 1) > (old.section != 0, old.bind == 1) {
            *old = s;
        }
        Ok(())
    }

    pub(super) fn add(&mut self, elf: &Elf<'a>, places: &[Option<Place>], origin: Origin<'_>) -> Result<(), String> {
        // Keep wire row indices, including the null and unreferencable
        // metadata symbols. A relocation cannot name such a row.
        let mut targets = vec![None; elf.symbols.len()];
        let mut sections = BTreeSet::new();
        // Final images can add linker-defined symbols. Their full binding
        // check is separate; here check all rows named by a retained RELA.
        let referenced = (elf.kind == 2).then(|| elf.relas.iter().map(|r| r.symbol).collect::<BTreeSet<_>>());
        for (row, &s) in elf.symbols.iter().enumerate().skip(1) {
            if referenced.as_ref().is_some_and(|rows| !rows.contains(&row)) {
                continue;
            }
            let place = places.get(s.section).copied().flatten();
            if s.bind == 0 && s.vis == 0 && s.kind == 4 && s.section == 0xfff1 && s.value == 0 && s.size == 0 {
                continue; // STT_FILE, including linker-added rows.
            }
            if s.kind == 3 {
                let section = elf.sections.get(s.section).ok_or("invalid section symbol")?;
                let base = if elf.kind == 2 { section.addr } else { 0 };
                if s.bind != 0
                    || s.vis != 0
                    || s.value != base
                    || s.size != 0
                    || !s.name.is_empty()
                    || !sections.insert(s.section)
                {
                    return Err(format!("invalid or duplicate section symbol {row}"));
                }
                if let Some(p) = place {
                    targets[row] = Some((Target::Section(p.section), p.offset));
                } else if !(matches!(section.name, b".comment" | b".note.GNU-stack")
                    || matches!(origin, Origin::FinalInput(_)) && section.name == b".eh_frame")
                {
                    return Err(format!("unknown section symbol {row}"));
                }
                continue;
            }
            let n = named(elf, s, place)?;
            let target = if s.bind == 0 {
                *self.locals.entry(n).or_default() += 1;
                Target::Local(n)
            } else {
                self.global(n, matches!(origin, Origin::Output))?;
                Target::Global(s.name)
            };
            targets[row] = Some((target, 0));
        }

        let mut spans = Vec::new();
        for r in &elf.relas {
            let width = match r.kind {
                1 | 24 => 8,
                2 | 4 | 10 | 11 => 4,
                _ => return Err(format!("unsupported retained relocation type {}", r.kind)),
            };
            let section = elf.sections.get(r.section).ok_or("invalid relocation section")?;
            // r_offset is section-relative in ET_REL, a virtual address
            // in ET_EXEC. Both comparisons use section-relative sites.
            let offset = r.offset.checked_sub(section.addr).ok_or("relocation before output section")?;
            if offset > section.size || width > section.size - offset {
                return Err("relocation field exceeds contribution".into());
            }
            spans.push((r.section, offset, offset + width));
            let (target, adjustment) =
                targets.get(r.symbol).copied().flatten().ok_or("relocation to null or metadata symbol")?;
            let addend = i64::try_from(i128::from(r.addend) + i128::from(adjustment))
                .map_err(|_| "adjusted relocation addend overflow")?;
            let key = if let Origin::FinalInput(frames) = origin
                && section.name == b".eh_frame"
            {
                *frames.get(&(r.section, offset)).ok_or("unmapped frame PC")?
            } else {
                let p = places.get(r.section).copied().flatten().ok_or("relocation outside ordinary sections")?;
                (p.section, p.offset + offset)
            };
            if self.fields.insert(key, Field { target, kind: r.kind, addend }).is_some() {
                return Err("duplicate retained relocation site".into());
            }
        }
        spans.sort_unstable();
        if spans.windows(2).any(|p| p[0].0 == p[1].0 && p[0].2 > p[1].1) {
            return Err("overlapping retained relocation fields".into());
        }
        Ok(())
    }

    pub(super) fn compare(self, observed: Self, coverage: &mut Coverage) -> Result<(), Error> {
        if self.globals != observed.globals || self.locals != observed.locals {
            return Err(Error::Contradiction("wrong named symbol inventory or placement".into()));
        }
        coverage.symbols = self.globals.len() + self.locals.values().sum::<usize>();
        coverage.fields = self.compare_fields(observed)?;
        Ok(())
    }

    pub(super) fn compare_fields(self, mut observed: Self) -> Result<usize, Error> {
        for (name, symbol) in observed.globals {
            if self.globals.get(name) != Some(&symbol) {
                return Err(Error::Contradiction(format!(
                    "wrong retained definition {:?}",
                    String::from_utf8_lossy(name)
                )));
            }
        }
        let count = self.fields.len();
        for (site, expected) in self.fields {
            let Some(actual) = observed.fields.remove(&site) else {
                return Err(Error::Contradiction(format!("missing retained relocation at {site:?}")));
            };
            if (actual.kind, actual.target) != (expected.kind, expected.target) {
                return Err(Error::Contradiction(format!("wrong retained relocation type or symbol at {site:?}")));
            }
            if actual.addend != expected.addend {
                return Err(Error::Contradiction(format!(
                    "wrong retained relocation addend at {site:?}: expected {}, got {}",
                    expected.addend, actual.addend
                )));
            }
        }
        if let Some((site, _)) = observed.fields.first_key_value() {
            return Err(Error::Contradiction(format!("extra retained relocation at {site:?}")));
        }
        Ok(count)
    }
}
