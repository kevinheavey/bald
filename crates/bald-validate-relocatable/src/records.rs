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

#[derive(PartialEq, Eq)]
struct Field<'a> {
    target: Target<'a>,
    kind: u32,
    addend: i64,
}

pub(super) type Site = (usize, u64);

pub(super) enum Origin<'a> {
    Input(&'a BTreeSet<usize>, Option<crate::Driver>),
    FinalInput(&'a BTreeMap<Site, Site>, &'a dyn Fn(usize) -> bool),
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
        let referenced = (elf.kind != 1).then(|| elf.relas.iter().map(|r| r.symbol).collect::<BTreeSet<_>>());
        for (row, &s) in elf.symbols.iter().enumerate().skip(1) {
            if let Origin::Input(discarded, driver) = origin
                && discarded.contains(&s.section)
            {
                // Both Bald modes keep lost weak definitions as undefined.
                // The LLD personality also keeps strong ones. A direct
                // partial check follows GNU ld's omission of both.
                // Never give a relocation a target in a discarded copy.
                if s.bind != 0 {
                    let original = named(elf, s, Some(Place { section: s.section, offset: 0 }))?;
                    if driver == Some(crate::Driver::Lld) || driver.is_some() && s.bind == 2 {
                        self.global(Named { section: 0, value: 0, size: 0, ..original }, false)?;
                    }
                }
                continue;
            }
            if matches!(origin, Origin::FinalInput(_, dead) if dead(s.section)) {
                continue;
            }
            if referenced.as_ref().is_some_and(|rows| !rows.contains(&row)) {
                continue;
            }
            let place = places.get(s.section).copied().flatten();
            if s.bind == 0 && s.vis == 0 && s.kind == 4 && s.section == 0xfff1 && s.value == 0 && s.size == 0 {
                continue; // STT_FILE, including linker-added rows.
            }
            if s.kind == 3 {
                let section = elf.sections.get(s.section).ok_or("invalid section symbol")?;
                let base = if elf.kind == 1 { 0 } else { section.addr };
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
                } else if !(section.kind == 17
                    || matches!(section.name, b".comment" | b".note.GNU-stack")
                    || matches!(origin, Origin::FinalInput(..))
                        && (section.name == b".eh_frame" || section.flags & 2 != 0 && section.size == 0))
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
            if let Origin::FinalInput(frames, dead) = origin
                && if elf.sections[r.section].name == b".eh_frame" {
                    !frames.contains_key(&(r.section, r.offset))
                } else {
                    dead(r.section)
                }
            {
                continue;
            }
            if elf.sections[r.section].flags & 2 != 0
                && elf.sections.get(elf.symbols[r.symbol].section).is_some_and(crate::sections::debug)
            {
                return Err("allocated field refers to debug metadata".into());
            }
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
            let key = if let Origin::FinalInput(frames, _) = origin
                && section.name == b".eh_frame"
            {
                *frames.get(&(r.section, offset)).ok_or("unmapped frame PC")?
            } else {
                let p = places.get(r.section).copied().flatten().ok_or("relocation outside ordinary sections")?;
                (p.section, p.offset + offset)
            };
            let field = Field { target, kind: r.kind, addend };
            if let Some(previous) = self.fields.get(&key) {
                // Distinct contributions may have a common body after ICF.
                // Require the same symbolic record, not merely the same value.
                if !matches!(origin, Origin::FinalInput(..)) || previous != &field {
                    return Err("duplicate retained relocation site".into());
                }
            } else {
                self.fields.insert(key, field);
            }
        }
        spans.sort_unstable();
        if spans.windows(2).any(|p| p[0].0 == p[1].0 && p[0].2 > p[1].1) {
            return Err("overlapping retained relocation fields".into());
        }
        Ok(())
    }

    // These fields were excluded from runtime liveness. The expected row
    // names its independent target in final section coordinates.
    pub(super) fn debug_bytes(&self, image: &Elf<'_>, index: usize, mut bytes: Vec<u8>) -> Result<(), Error> {
        for (&(_, offset), field) in self.fields.range((index, 0)..=(index, u64::MAX)) {
            let (section, delta) = match field.target {
                Target::Section(section) => (section, 0),
                Target::Global(name) => {
                    let s = self.globals[name];
                    (s.section, s.value)
                }
                Target::Local(s) => (s.section, s.value),
            };
            if section == 0 {
                return Err(Error::Unsupported("undefined retained debug target".into()));
            }
            let value = i128::from(image.sections[section].addr) + i128::from(delta) + i128::from(field.addend);
            let width = match field.kind {
                1 if u64::try_from(value).is_ok() => 8,
                10 if u32::try_from(value).is_ok() => 4,
                _ => return Err(Error::Unsupported("retained debug relocation type or range".into())),
            };
            let start = offset as usize;
            bytes[start..start + width].copy_from_slice(&value.to_le_bytes()[..width]);
        }
        if bytes != image.sections[index].data {
            return Err(Error::Contradiction("wrong relocated debug bytes".into()));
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
