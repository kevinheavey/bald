//! GNU COMMON symbols. Derive which names need space before
//! inspecting their proposed order in the output symbol table.
use crate::{Bindings, Definition, Error, gc::Discarded, label};
use bald_validate_elf::{Elf, Symbol};
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct Common {
    def: Definition,
    size: u64,
    align: u64,
    pub(super) address: Option<u64>,
}

impl<'a> Bindings<'a> {
    pub(super) fn tentative(&mut self, s: Symbol<'a>, file: usize, row: usize) -> Result<(), Error> {
        if !matches!((s.bind, s.kind, s.vis), (1, 1, 0 | 2)) || !s.value.is_power_of_two() || s.size == 0 {
            return Err(Error::Unsupported(format!("COMMON symbol {row} metadata")));
        }
        let common = self.commons.entry(s.name).or_insert(Common {
            def: Definition { file, row, strong: true },
            size: 0,
            align: 1,
            address: None,
        });
        // The largest declaration need not be the most strictly aligned.
        common.size = common.size.max(s.size);
        common.align = common.align.max(s.value);
        Ok(())
    }

    pub(super) fn resolve_commons(&mut self) {
        // A regular strong definition wins. A tentative definition overrides
        // a weak regular definition regardless of their command-line order.
        self.commons.retain(|name, c| {
            if self.defs.get(name).is_some_and(|d| d.strong) {
                false
            } else {
                self.defs.insert(*name, c.def);
                true
            }
        });
    }

    /// With section GC, references alone establish liveness only for
    /// hidden COMMON slots that cannot be required as visible exports.
    pub fn hidden_common(&self) -> bool {
        self.commons.keys().all(|name| self.visibility.get(name) == Some(&2))
    }

    pub fn definition_size(&self, winner: Symbol<'_>) -> u64 {
        if winner.bind == 0 { winner.size } else { self.commons.get(winner.name).map_or(winner.size, |c| c.size) }
    }
    pub fn common_align(&self) -> u64 {
        self.commons.values().map(|c| c.align).max().unwrap_or(1)
    }
    pub fn common_end(
        &mut self,
        objects: &[Elf<'_>],
        dead: &Discarded,
        out: &Elf<'_>,
        gc: bool,
        lld: bool,
        mut end: u64,
    ) -> Result<u64, Error> {
        if self.commons.is_empty() {
            return Ok(end);
        }
        if out.symbols.is_empty() {
            return Err(Error::Unsupported("COMMON needs an unstripped executable".into()));
        }
        let mut live = BTreeSet::new();
        if gc {
            for (file, obj) in objects.iter().enumerate() {
                for r in &obj.relas {
                    let source = obj.sections[r.section];
                    if dead.contains(&(file, r.section)) || source.flags & 2 == 0 || source.name == b".eh_frame" {
                        continue;
                    }
                    // resolve_commons retained only winning COMMON names.
                    let symbol = obj.symbols[r.symbol];
                    if symbol.bind != 0 && self.commons.contains_key(symbol.name) {
                        live.insert(symbol.name);
                    }
                }
            }
        }
        let globals: BTreeMap<_, _> =
            out.symbols.iter().filter(|s| s.bind != 0 || lld && s.vis == 2).map(|s| (s.name, s)).collect();
        let mut slots = Vec::new();
        for (&name, c) in &mut self.commons {
            let Some(s) = globals.get(name) else {
                if gc && !live.contains(name) {
                    continue;
                }
                return Err(Error::Contradiction(format!("missing COMMON {:?}", label(name))));
            };
            let bss = out
                .sections
                .get(s.section)
                .filter(|s| s.name == b".bss" && s.kind == 8 && s.flags == 3)
                .ok_or_else(|| Error::Contradiction(format!("COMMON {:?} outside .bss", label(name))))?;
            let vis = self.visibility.get(name).copied().unwrap_or_default();
            let bind = if lld && vis == 2 { 0 } else { 1 };
            if gc && !live.contains(name)
                || (s.bind, s.kind, s.vis, s.size) != (bind, 1, vis, c.size)
                || bss.align < c.align
                || !s.value.is_multiple_of(c.align)
            {
                return Err(Error::Contradiction(format!("wrong COMMON definition {:?}", label(name))));
            }
            let relative = s
                .value
                .checked_sub(bss.addr)
                .ok_or_else(|| Error::Contradiction(format!("COMMON {:?} before .bss", label(name))))?;
            if relative > bss.size || c.size > bss.size - relative {
                return Err(Error::Contradiction(format!("COMMON {:?} beyond .bss", label(name))));
            }
            slots.push((relative, c.align, c.size));
            c.address = Some(s.value);
        }
        slots.sort_unstable();
        let mut packed = true;
        for (start, align, size) in slots {
            if start < end {
                return Err(Error::Contradiction("overlapping COMMON slots".into()));
            }
            packed &= end.checked_next_multiple_of(align) == Some(start);
            end = start + size; // bounded by .bss above
        }
        if !packed {
            return Err(Error::Unsupported("nonpacked COMMON placement".into()));
        }
        Ok(end)
    }
}
