pub mod commons;

use anyhow::{Context, Result};
use bald_name_table::KeyedMap;
use rustc_hash::{FxHashMap, FxHashSet};

use bald_macho_core::MachoPlacements;
use bald_macho_ids::{AtomId, GlobalId, InputSymbolId, OutputSymbolId};
use bald_macho_input::MachoObject;
use bald_macho_rel_strtab::Strtab;
use bald_macho_rel_support::{OutSect, indr_target};
use bald_macho_types::{
    N_ABS, N_ALT_ENTRY, N_EXT, N_INDR, N_NO_DEAD_STRIP, N_PEXT, N_SECT, N_UNDF, N_WEAK_DEF, N_WEAK_REF, Nlist64,
};
use bald_ragged_table::RaggedTable;

const INSTRUCTIONS: u32 = bald_macho_types::S_ATTR_PURE_INSTRUCTIONS | bald_macho_types::S_ATTR_SOME_INSTRUCTIONS;

struct Global {
    name: Vec<u8>,
    def: Option<InputSymbolId>,
    def_weak: bool,
    /// Whether every weak definition is private extern or automatically
    /// hidden. A public copy makes the merged weak definition visible.
    hidden_weak: bool,
    no_dead_strip: bool,
    /// Size, alignment, visibility of the largest/latest common, and whether any
    /// common is pinned against dead stripping in a later final link.
    common: Option<(u64, u32, bool, bool)>,
    weak_ref: bool,
}

pub struct MergedGlobals<'a> {
    globals: Vec<Global>,
    global_of: KeyedMap<&'a [u8], GlobalId>,
    demoted: Vec<InputSymbolId>,
}

/// A discarded weak atom whose section-relative debug addresses can follow
/// one surviving atom with a constant offset correction.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct DebugAlias {
    pub target: AtomId,
    pub adjustment: i64,
}

impl MergedGlobals<'_> {
    pub fn debug_aliases(&self, objects: &[MachoObject<'_>]) -> FxHashMap<AtomId, DebugAlias> {
        let mut aliases = FxHashMap::default();
        if !objects
            .iter()
            .any(|object| object.sections.iter().any(|section| section.in_segment(bald_macho_types::Segment::Dwarf)))
        {
            return aliases;
        }
        let mut conflicts = FxHashSet::default();
        for &loser in &self.demoted {
            let object = &objects[loser.object().index()];
            let symbol = &object.symbols[loser.symbol().index()];
            let Some(section) = object.sym_sect.get(loser.symbol().index()).copied() else {
                continue;
            };
            // Instruction ranges and line programs can contain advances from
            // a CU base. Keep their pinned bodies contiguous; plain data
            // addresses instead follow their canonical storage directly.
            if object.sections[section.index()].flags & INSTRUCTIONS != 0 {
                continue;
            }
            let atom = AtomId::new(loser.object(), section);
            if conflicts.contains(&atom) {
                continue;
            }
            let winner = self.global_of.get(object.sym_name(symbol)).and_then(|id| self.globals[id.index()].def);
            let alias = winner.and_then(|winner| {
                let target = &objects[winner.object().index()];
                let target_symbol = &target.symbols[winner.symbol().index()];
                let target_section = *target.sym_sect.get(winner.symbol().index())?;
                let target_header = target.sections.get(target_section.index())?;
                Some(DebugAlias {
                    target: AtomId::new(winner.object(), target_section),
                    adjustment: target_symbol
                        .n_value
                        .wrapping_sub(target_header.addr)
                        .wrapping_sub(symbol.n_value.wrapping_sub(object.sections[section.index()].addr))
                        as i64,
                })
            });
            if let Some(alias) = alias {
                if aliases.get(&atom).is_some_and(|old| *old != alias) {
                    aliases.remove(&atom);
                    conflicts.insert(atom);
                } else {
                    aliases.insert(atom, alias);
                }
            } else {
                aliases.remove(&atom);
                conflicts.insert(atom);
            }
        }
        aliases
    }
    pub fn demoted(&self) -> &[InputSymbolId] {
        &self.demoted
    }
}

/// The error for the names `objects` define more than once.
#[cold]
fn duplicates(objects: &[MachoObject<'_>], demangle: bool, error_limit: usize) -> anyhow::Error {
    let definitions: Vec<Vec<usize>> = (objects.iter())
        .map(|object| {
            (object.symbols.iter().enumerate())
                .filter(|&(index, symbol)| {
                    !object.is_lto_weak_loser(index)
                        && !symbol.is_stab()
                        && symbol.is_ext()
                        && !symbol.is_common()
                        && !symbol.is_undef()
                        && !object.sym_name(symbol).is_empty()
                })
                .map(|(index, _)| index)
                .collect()
        })
        .collect();
    let name = |object: usize, symbol: usize| objects[object].sym_name(&objects[object].symbols[symbol]);
    let report = bald_macho_symbol_errors::duplicates(objects, name, &definitions, demangle, error_limit);
    bald_macho_symbol_errors::error(report, error_limit).expect("a name is defined twice")
}

#[inline]
pub fn merge<'a>(
    objects: &[MachoObject<'a>],
    (demangle, error_limit): (bool, usize),
    max_default_align: u8,
) -> Result<MergedGlobals<'a>> {
    let mut globals: Vec<Global> = Vec::new();
    let mut global_of: KeyedMap<&[u8], GlobalId> = KeyedMap::default();
    // Weak definitions that LOST the merge — every reference now goes to the
    // winner, so nothing names their bodies. Which atoms those bodies are is
    // decided below; most are then left out of the output entirely.
    let mut demoted: Vec<InputSymbolId> = Vec::new();
    for (oi, obj) in objects.iter().enumerate() {
        for (si, sym) in obj.symbols.iter().enumerate() {
            if obj.is_lto_weak_loser(si) {
                demoted.push(InputSymbolId::from_indices_unchecked(oi, si));
                continue;
            }
            if sym.is_stab() || !sym.is_ext() {
                continue;
            }
            let name = obj.sym_name(sym);
            if name.is_empty() {
                continue;
            }
            let gi = match global_of.get(name) {
                Some(&g) => g,
                None => {
                    globals.push(Global {
                        name: name.to_vec(),
                        def: None,
                        def_weak: false,
                        hidden_weak: true,
                        no_dead_strip: false,
                        common: None,
                        weak_ref: true,
                    });
                    let global = GlobalId::from_usize_unchecked(globals.len() - 1);
                    global_of.insert(name, global);
                    global
                }
            };
            let g = &mut globals[gi.index()];
            if sym.is_common() {
                let align = match sym.comm_align() {
                    0 => sym
                        .n_value
                        .checked_next_power_of_two()
                        .map_or(64, |size| size.trailing_zeros())
                        .min(u32::from(max_default_align)),
                    align => align,
                };
                g.common = Some(match g.common {
                    Some((sz, al, private, pinned)) => (
                        sz.max(sym.n_value),
                        al.max(align),
                        if sym.n_value >= sz { sym.is_private_ext() } else { private },
                        pinned || sym.n_desc & N_NO_DEAD_STRIP != 0,
                    ),
                    None => (sym.n_value, align, sym.is_private_ext(), sym.n_desc & N_NO_DEAD_STRIP != 0),
                });
            } else if sym.is_undef() {
                if sym.n_desc & N_WEAK_REF == 0 {
                    g.weak_ref = false;
                }
            } else {
                // A definition: N_SECT, N_ABS or N_INDR.
                let weak = sym.is_weak_def();
                g.no_dead_strip |= sym.n_desc & N_NO_DEAD_STRIP != 0;
                g.hidden_weak &= weak && (sym.is_private_ext() || sym.n_desc & N_WEAK_REF != 0);
                let definition = InputSymbolId::from_indices_unchecked(oi, si);
                match g.def {
                    None => {
                        g.def = Some(definition);
                        g.def_weak = weak;
                    }
                    Some(previous) => match (g.def_weak, weak) {
                        // A strong definition replaces the weak one already
                        // held, which becomes the loser.
                        (true, false) => {
                            demoted.push(previous);
                            g.def = Some(definition);
                            g.def_weak = false;
                        }
                        // Any weak definition arriving second loses, whether
                        // what it met was weak or strong.
                        (_, true) => demoted.push(definition),
                        (false, false) => {
                            return Err(duplicates(objects, demangle, error_limit));
                        }
                    },
                }
            }
        }
    }

    Ok(MergedGlobals { globals, global_of, demoted })
}

pub struct SymbolInputs<'a, 'names> {
    pub objects: &'a [MachoObject<'a>],
    pub merged: &'a MergedGlobals<'names>,
    pub place: &'a MachoPlacements,
    pub out: &'a [OutSect],
    pub out_number: &'a [u32],
    pub carve: &'a FxHashMap<AtomId, Vec<bool>>,
    /// Bytes in one compact-unwind record (`carve`'s unit).
    pub carve_record: bald_macho_core::CompactUnwindRecord,
    /// `-x`: name local symbols with auto-stripped `l` labels, as ld64 -r
    /// does, so a final link drops them but still splits atoms at them.
    pub discard_locals: bool,
    /// `-keep_private_externs`: a private extern definition stays a global
    /// (N_EXT | N_PEXT). Without it ld64 -r makes the symbol static, so two
    /// partial objects may each hide a definition of the same name.
    pub keep_private_externs: bool,
    /// `-oso_prefix`: removed from the front of each debug-map object path.
    pub oso_prefix: Option<&'a str>,
}

pub struct SymbolPlan {
    pub strtab: Strtab,
    pub syms: Vec<Nlist64>,
    pub sym_map: RaggedTable<Option<OutputSymbolId>>,
    /// Each losing weak definition whose body survived, as its local symbol:
    /// unwind entries describe that body, not the winner every other
    /// reference names.
    pub kept_losers: FxHashMap<InputSymbolId, OutputSymbolId>,
}

pub fn build(inputs: SymbolInputs<'_, '_>) -> Result<SymbolPlan> {
    let SymbolInputs {
        objects,
        merged,
        place,
        out,
        out_number,
        carve,
        carve_record,
        discard_locals,
        keep_private_externs,
        oso_prefix,
    } = inputs;
    let globals = &merged.globals;
    let global_of = &merged.global_of;
    let demoted = &merged.demoted;
    let carved_off = |oi: usize, si: usize, off: u64| -> Option<u64> {
        let Some(rm) = carve.get(&AtomId::from_indices_unchecked(oi, si)) else {
            return Some(off);
        };
        let rec = carve_record.index(off);
        if rm.get(rec) == Some(&true) {
            return None;
        }
        let before = rm[..rec.min(rm.len())].iter().filter(|&&x| x).count();
        Some(off - carve_record.span(before))
    };
    // Locals first, then externals, the order every assembler emits.
    let mut strtab = Strtab::new();
    let mut syms: Vec<Nlist64> = Vec::new();
    // Each surviving input symbol maps to its output symbol identity.
    let mut sym_map = RaggedTable::filled(objects.iter().map(|object| object.symbols.len()), None);

    // Where a defined symbol lands: its output section number and value.
    let located = |oi: usize, si: usize, sym: &Nlist64| -> Option<(u8, u64)> {
        let isect = objects[oi].sym_sect.get(si)?.index();
        let sec = objects[oi].sections.get(isect)?;
        let placement = place.get(AtomId::from_indices_unchecked(oi, isect))?;
        // The symbol's offset inside its input section, which the assembler
        // recorded as an address in the object's own space.
        let within = carved_off(oi, isect, sym.n_value.wrapping_sub(sec.addr))?;
        Some((
            out_number[placement.out_sec.index()] as u8,
            out[placement.out_sec.index()].addr + placement.offset + within,
        ))
    };

    // Where an input address lands, for a debug map carried over as it is.
    let atoms: Vec<_> = objects.iter().map(bald_macho_atom_lookup::AtomLookup::new).collect();
    let translate = |oi: usize, value: u64| -> Option<(u8, u64)> {
        let isect = atoms[oi].section_containing(value)?.index();
        let placement = place.get(AtomId::from_indices_unchecked(oi, isect))?;
        let within = carved_off(oi, isect, value - atoms[oi].sections[isect].addr)?;
        Some((
            out_number[placement.out_sec.index()] as u8,
            out[placement.out_sec.index()].addr + placement.offset + within,
        ))
    };
    bald_macho_rel_support::append_debug_map(
        objects,
        &mut strtab,
        &mut syms,
        |oi, si, symbol| {
            if symbol.is_common() {
                return Some((0, 0));
            }
            if symbol.is_ext()
                && global_of
                    .get(objects[oi].sym_name(symbol))
                    .is_some_and(|id| globals[id.index()].def != Some(InputSymbolId::from_indices_unchecked(oi, si)))
            {
                return None;
            }
            located(oi, si, symbol)
        },
        translate,
        oso_prefix,
    )?;

    let mut labels = 0u32;
    let mut local_name = |name: &[u8], strtab: &mut Strtab| -> Result<u32> {
        if !discard_locals || name.starts_with(b"l") || name.starts_with(b"L") {
            return strtab.intern(name);
        }
        labels += 1;
        strtab.intern(format!("l{}", labels - 1).as_bytes())
    };

    for (oi, obj) in objects.iter().enumerate() {
        for (si, sym) in obj.symbols.iter().enumerate() {
            // Stabs were carried over, moved, by the debug map above.
            if sym.is_stab() || sym.is_ext() {
                continue;
            }
            let mut n = *sym;
            n.n_strx = local_name(obj.sym_name(sym), &mut strtab)?;
            n.n_desc &= !N_WEAK_REF;
            match sym.n_type_field() {
                N_SECT => {
                    // Pruning an input's `__eh_frame` shrinks it: a label
                    // past what is left (the start of one emptied) would
                    // sit at the next input's frames or the section's end.
                    let pruned = (obj.sym_sect.get(si).and_then(|isect| obj.sections.get(isect.index())))
                        .filter(|sec| sec.is_section(bald_macho_types::SectionKind::EhFrame))
                        .is_some_and(|sec| sym.n_value.wrapping_sub(sec.addr) >= sec.size);
                    let Some((sect, value)) = located(oi, si, sym).filter(|_| !pruned) else {
                        continue;
                    };
                    n.n_sect = sect;
                    n.n_value = value;
                }
                N_ABS => n.n_sect = 0,
                // A local undefined symbol is not a thing; anything else here
                // (N_INDR without N_EXT) has no meaning to a later link.
                _ => continue,
            }
            sym_map[oi][si] =
                Some(OutputSymbolId::try_from_index(syms.len()).context("Mach-O -r output symbol count exceeds u32")?);
            syms.push(n);
        }
    }
    // Losers whose atom SURVIVED — because something still pointed at it, or
    // because its section could not be cut (no MH_SUBSECTIONS_VIA_SYMBOLS, or
    // a relocation named it in a way that pinned it whole). Those bodies are
    // still here, so they get a LOCAL symbol: under MH_SUBSECTIONS_VIA_SYMBOLS
    // a subsection starts at a symbol, and without one the body fuses onto the
    // atom before it and no later -dead_strip can remove it.
    //
    // Deliberately NOT entered into `sym_map`: references keep going to the
    // winner, which is what makes these bodies dead in the first place.
    // `located` returns None for the ones that were left out, which is how
    // they are skipped here.
    let mut kept_losers = FxHashMap::default();
    for &symbol_id in demoted {
        let oi = symbol_id.object().index();
        let si = symbol_id.symbol().index();
        let sym = &objects[oi].symbols[si];
        let Some((sect, value)) = located(oi, si, sym) else {
            continue;
        };
        let section = objects[oi].sym_sect[si].index();
        let code = objects[oi].sections[section].flags & INSTRUCTIONS != 0;
        // A pinned losing body needs an atom boundary, not a second symbol
        // with the winner's name. It remains removable by final dead stripping.
        let generated = code.then(|| format!("l$discarded$weak${oi}${si}"));
        let name = generated.as_ref().map_or(objects[oi].sym_name(sym), |name| name.as_bytes());
        kept_losers.insert(
            symbol_id,
            OutputSymbolId::try_from_index(syms.len()).context("Mach-O -r output symbol count exceeds u32")?,
        );
        syms.push(Nlist64 {
            n_strx: local_name(name, &mut strtab)?,
            // Local, and never dead-strip-exempt: the whole point is that a
            // final link may drop it.
            n_type: N_SECT,
            n_sect: sect,
            // An alternate entry never began an atom of its own: code before
            // it may run into it.
            n_desc: sym.n_desc & N_ALT_ENTRY,
            n_value: value,
        });
    }

    let mut merged = Vec::with_capacity(globals.len());
    for g in globals.iter() {
        let strx = strtab.intern(&g.name)?;
        let n = match g.def {
            Some(symbol_id) => {
                let oi = symbol_id.object().index();
                let si = symbol_id.symbol().index();
                let sym = &objects[oi].symbols[si];
                let mut n = *sym;
                n.n_strx = strx;
                n.n_desc &= !N_WEAK_REF;
                if g.def_weak && g.no_dead_strip {
                    n.n_desc |= N_NO_DEAD_STRIP;
                }
                if n.n_desc & N_WEAK_DEF != 0 {
                    if g.hidden_weak {
                        // The winner already encodes hiding via N_PEXT or
                        // N_WEAK_REF; keep its form when every copy is hidden.
                        n.n_desc |= sym.n_desc & N_WEAK_REF;
                    } else {
                        n.n_type &= !N_PEXT;
                    }
                }
                match sym.n_type_field() {
                    N_SECT => match located(oi, si, sym) {
                        Some((sect, value)) => {
                            n.n_sect = sect;
                            n.n_value = value;
                        }
                        None => {
                            n.n_type = N_UNDF | N_EXT;
                            n.n_sect = 0;
                            n.n_value = 0;
                        }
                    },
                    N_ABS => n.n_sect = 0,
                    N_INDR => {
                        // n_value is a string offset, not an address: the
                        // target name has to be re-interned or it would point
                        // into the merged table at random.
                        let target = indr_target(&objects[oi], sym);
                        n.n_sect = 0;
                        n.n_value = u64::from(strtab.intern(target)?);
                    }
                    _ => {
                        n.n_sect = 0;
                        n.n_value = 0;
                    }
                }
                n
            }
            None => match g.common {
                // A common stays common: which section it is allocated in is
                // the final link's decision, not this one's.
                Some((size, align, private, pinned)) => Nlist64 {
                    n_strx: strx,
                    n_type: N_UNDF | N_EXT | if private { N_PEXT } else { 0 },
                    n_sect: 0,
                    n_desc: ((align as u16) << 8) | if pinned { N_NO_DEAD_STRIP } else { 0 },
                    n_value: size,
                },
                None => Nlist64 {
                    n_strx: strx,
                    n_type: N_UNDF | N_EXT,
                    n_sect: 0,
                    n_desc: if g.weak_ref { N_WEAK_REF } else { 0 },
                    n_value: 0,
                },
            },
        };
        merged.push(n);
    }
    // Each global's output symbol index. A private extern definition turns
    // static, a local "(was a private external)" that keeps N_PEXT, as ld64
    // writes it; references keep naming it.
    let mut index = vec![0usize; globals.len()];
    if !keep_private_externs {
        resolve_static_aliases(&mut merged, |alias| {
            let definition = globals[alias].def?;
            let object = &objects[definition.object().index()];
            let symbol = &object.symbols[definition.symbol().index()];
            global_of.get(indr_target(object, symbol)).map(|id| id.index())
        });
        for (g, n) in merged.iter_mut().enumerate() {
            if n.n_type & (N_EXT | N_PEXT) == N_EXT | N_PEXT
                && matches!(n.n_type_field(), N_SECT | N_ABS)
                && n.n_desc & N_WEAK_DEF == 0
            {
                n.n_type &= !N_EXT;
                if discard_locals {
                    n.n_strx = local_name(&globals[g].name, &mut strtab)?;
                }
                index[g] = syms.len();
                syms.push(*n);
            }
        }
    }
    let first_global = syms.len();
    // Defined externals, then undefined ones, each by name, as ld64 orders
    // them for LC_DYSYMTAB.
    let mut order: Vec<usize> = (0..globals.len()).filter(|&g| merged[g].is_ext()).collect();
    order.sort_unstable_by(|&a, &b| {
        let undefined = |g: usize| merged[g].n_type_field() == N_UNDF;
        (undefined(a), &globals[a].name).cmp(&(undefined(b), &globals[b].name))
    });
    for (position, &g) in order.iter().enumerate() {
        index[g] = first_global.checked_add(position).context("Mach-O -r output symbol index exceeds usize")?;
        syms.push(merged[g]);
    }
    // Point each object's external symbols at the merged global entry.
    for (oi, obj) in objects.iter().enumerate() {
        for (si, sym) in obj.symbols.iter().enumerate() {
            if sym.is_stab() || !sym.is_ext() {
                continue;
            }
            let name = obj.sym_name(sym);
            if name.is_empty() {
                continue;
            }
            if let Some(&gi) = global_of.get(name) {
                sym_map[oi][si] = Some(
                    OutputSymbolId::try_from_index(index[gi.index()])
                        .context("Mach-O -r output symbol count exceeds u32")?,
                );
            }
        }
    }

    Ok(SymbolPlan { strtab, syms, sym_map, kept_losers })
}

/// A later link finds an alias's target by its name, which a target turned
/// static no longer offers, and an alias that itself turns static needs an
/// address. Either becomes a second name for the target's definition. A weak
/// target stays external, as another copy may yet replace it. `named` is the
/// global that an alias names, if there is one.
fn resolve_static_aliases(merged: &mut [Nlist64], named: impl Fn(usize) -> Option<usize>) {
    let aliases: Vec<usize> = (0..merged.len()).filter(|&g| merged[g].n_type_field() == N_INDR).collect();
    // An alias may name another. For each one seen, the first global on its
    // way, from itself on, that has or gets a definition; a cycle has none.
    let mut ends: FxHashMap<usize, Option<usize>> = FxHashMap::default();
    // Whose definition each resolved alias took.
    let mut sources: FxHashMap<usize, usize> = FxHashMap::default();
    let mut path = Vec::new();
    for alias in aliases {
        let mut next = Some(alias);
        while let Some(g) = next
            && merged[g].n_type_field() == N_INDR
            && !ends.contains_key(&g)
        {
            ends.insert(g, None);
            path.push(g);
            next = named(g);
        }
        let mut end = next.and_then(|g| ends.get(&g).copied().unwrap_or(Some(g)));
        for g in path.drain(..).rev() {
            // Aliases resolve in order: one after this is still passed over.
            let mut source = end;
            while let Some(from) = source.filter(|&source| source > g).and_then(|source| sources.get(&source)) {
                source = Some(*from);
            }
            if let Some(source) = source
                && let target = merged[source]
                && matches!(target.n_type_field(), N_SECT | N_ABS)
                && target.n_desc & N_WEAK_DEF == 0
                && (target.n_type | merged[g].n_type) & N_PEXT != 0
            {
                let symbol = &mut merged[g];
                symbol.n_type = target.n_type & !N_PEXT | symbol.n_type & N_PEXT;
                symbol.n_sect = target.n_sect;
                symbol.n_value = target.n_value;
                symbol.n_desc = target.n_desc | symbol.n_desc & N_NO_DEAD_STRIP;
                sources.insert(g, source);
                end = Some(g);
            }
            ends.insert(g, end);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `resolve_static_aliases`, following every alias to its end.
    fn one_by_one(merged: &mut [Nlist64], next: &[Option<usize>]) {
        let aliases: Vec<usize> = (0..merged.len()).filter(|&g| merged[g].n_type_field() == N_INDR).collect();
        for &alias in &aliases {
            let mut target = next[alias];
            for _ in 1..aliases.len() {
                target = target.and_then(|g| if merged[g].n_type_field() == N_INDR { next[g] } else { Some(g) });
            }
            let Some(target) = target.map(|g| merged[g]) else { continue };
            if matches!(target.n_type_field(), N_SECT | N_ABS)
                && target.n_desc & N_WEAK_DEF == 0
                && (target.n_type | merged[alias].n_type) & N_PEXT != 0
            {
                let old = merged[alias];
                merged[alias] = Nlist64 {
                    n_type: target.n_type & !N_PEXT | old.n_type & N_PEXT,
                    n_desc: target.n_desc | old.n_desc & N_NO_DEAD_STRIP,
                    ..target
                };
                merged[alias].n_strx = old.n_strx;
            }
        }
    }

    #[test]
    fn static_aliases_are_those_of_a_plain_walk() {
        let mut state = 1u32;
        let mut random = |below: usize| {
            state = state.wrapping_mul(0x41c6_4e6d).wrapping_add(0x3039);
            (state >> 16) as usize % below
        };
        for round in 0..3_000usize {
            let count = 1 + random(30);
            // From links without private symbols to ones with many.
            let private = [1, 2, 5, 40][round % 4];
            let symbols: Vec<Nlist64> = (0..count)
                .map(|value| Nlist64 {
                    n_strx: value as u32,
                    n_type: [N_INDR, N_INDR, N_INDR, N_INDR, N_INDR, N_SECT, N_ABS, N_UNDF][random(8)]
                        | N_EXT
                        | if private > 1 && random(private) == 0 { N_PEXT } else { 0 },
                    n_sect: random(3) as u8,
                    n_desc: [0, 0, 0, N_WEAK_DEF, N_NO_DEAD_STRIP][random(5)],
                    n_value: value as u64,
                })
                .collect();
            // Chains up or down the list, and some that go anywhere or nowhere.
            let next: Vec<Option<usize>> = (0..count)
                .map(|at| match random(12) {
                    0 => None,
                    1 | 2 => Some(random(count)),
                    _ if round % 3 == 0 => at.checked_sub(1),
                    _ => Some(at + 1).filter(|&at| at < count),
                })
                .collect();
            let (mut plain, mut merged) = (symbols.clone(), symbols);
            one_by_one(&mut plain, &next);
            resolve_static_aliases(&mut merged, |alias| next[alias]);
            let fields = |symbols: &[Nlist64]| -> Vec<_> {
                symbols.iter().map(|s| (s.n_strx, s.n_type, s.n_sect, s.n_desc, s.n_value)).collect()
            };
            assert_eq!(fields(&plain), fields(&merged));
        }
    }

    #[test]
    fn a_long_chain_is_followed_once() {
        // Following it from every alias takes minutes.
        const COUNT: usize = 1_000_000;
        let alias = Nlist64 { n_strx: 0, n_type: N_INDR | N_EXT, n_sect: 0, n_desc: 0, n_value: 0 };
        for (private, resolved) in [(0, N_INDR), (N_PEXT, N_ABS)] {
            let mut merged = vec![alias; COUNT];
            merged.push(Nlist64 { n_type: N_ABS | N_EXT | private, ..alias });
            resolve_static_aliases(&mut merged, |alias| Some(alias + 1));
            assert!(merged[..COUNT].iter().all(|symbol| symbol.n_type == resolved | N_EXT));
        }
    }
}
