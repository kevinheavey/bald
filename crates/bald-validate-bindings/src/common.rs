//! GNU static COMMON symbols. Derive which names need space before
//! inspecting their proposed order in the output symbol table.
use crate::{Bindings, Definition, Error, SHN_COMMON, gc::Discarded, label};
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
        if (s.bind, s.kind, s.vis) != (1, 1, 0) || !s.value.is_power_of_two() || s.size == 0 {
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

    /// Check an unstripped executable with COMMON slots packed at the start
    /// of .bss. Ordinary placement checks the remaining contributions and
    /// the exact section extent. No slot order is prescribed.
    pub fn common_prefix(
        &mut self,
        objects: &[Elf<'_>],
        dead: &Discarded,
        out: &Elf<'_>,
        gc: bool,
    ) -> Result<u64, Error> {
        if self.commons.is_empty() {
            return Ok(0);
        }
        if out.kind != 2 || out.symbols.is_empty() {
            return Err(Error::Unsupported("COMMON needs an unstripped static executable".into()));
        }
        let mut live = BTreeSet::new();
        if gc {
            for (file, obj) in objects.iter().enumerate() {
                for r in &obj.relas {
                    let source = obj.sections[r.section];
                    if dead.contains(&(file, r.section)) || source.flags & 2 == 0 || source.name == b".eh_frame" {
                        continue;
                    }
                    if let Some((owner, row)) = self.target(file, r.symbol, obj.symbols[r.symbol])? {
                        let winner = objects[owner].symbols[row];
                        if winner.section == SHN_COMMON {
                            live.insert(winner.name);
                        }
                    }
                }
            }
        }
        let globals: BTreeMap<_, _> = out.symbols.iter().filter(|s| s.bind != 0).map(|s| (s.name, s)).collect();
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
            if gc && !live.contains(name)
                || (s.bind, s.kind, s.vis, s.size)
                    != (1, 1, self.visibility.get(name).copied().unwrap_or_default(), c.size)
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
        let mut end = 0u64;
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
