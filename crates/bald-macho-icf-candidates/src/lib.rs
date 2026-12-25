use bald_macho_atoms::{Folds, IcfMode, splittable};
use bald_macho_coalesce::winners::Winners;
use bald_macho_ids::{AtomId, InputSectionId, InputSymbolId, Naming, ObjectId, SymbolId};
use bald_macho_input::{MachoObject, MachoSection};
use bald_macho_name_map::NameSet;
use bald_macho_names::{NameId, ObjectNames};
use bald_macho_types::{
    ARM64_RELOC_ADDEND, ARM64_RELOC_POINTER_TO_GOT, CPU_TYPE_ARM64, CPU_TYPE_X86_64, MH_SUBSECTIONS_VIA_SYMBOLS,
    N_WEAK_REF, RelocationInfo, S_4BYTE_LITERALS, S_8BYTE_LITERALS, S_16BYTE_LITERALS, S_CSTRING_LITERALS,
    X86_64_RELOC_GOT,
};
use rayon::prelude::*;

use bald_macho_icf_taken::{Taken, auto_hidden};
use bald_macho_icf_types::metadata::ObjectUnwind;
use bald_macho_icf_types::{RefinementTarget, hash, hash_bytes};

mod addrsig;
mod unwind;

#[derive(Clone, Copy)]
pub(crate) struct Bindings<'a> {
    objects: &'a [MachoObject<'a>],
    names: &'a ObjectNames,
    flat_namespace: bool,
    /// Each candidate's number, by object and atom.
    ids: &'a [Vec<u32>],
    /// What names are bound to.
    winners: Option<&'a Winners>,
    /// What each literal atom folds onto.
    literals: &'a Folds,
}

impl Bindings<'_> {
    /// Every external name stays a name.
    fn by_name(self) -> Self {
        Self { winners: None, ..self }
    }

    fn atom(self, object: ObjectId, section: InputSectionId, offset: u64) -> RefinementTarget {
        if let Some(&id) = self.ids[object.index()].get(section.index()).filter(|&&id| id != u32::MAX) {
            return RefinementTarget::Candidate(id as usize, offset);
        }
        let atom = AtomId::new(object, section);
        let folds = (self.objects[object.index()].sections.get(section.index())).is_some_and(|target| {
            matches!(target.sect_type(), S_CSTRING_LITERALS | S_4BYTE_LITERALS | S_8BYTE_LITERALS | S_16BYTE_LITERALS)
                || target.sectname == "__cfstring"
        });
        RefinementTarget::Local(folds.then(|| self.literals.get(&atom).copied()).flatten().unwrap_or(atom), offset)
    }

    /// The definition the external `name` is bound to.
    fn bound(self, name: NameId) -> Option<RefinementTarget> {
        let symbol = self.winners?.get(name)?;
        let object = &self.objects[symbol.object().index()];
        let section = *object.sym_sect.get(symbol.symbol().index())?;
        let start = object.sections.get(section.index())?.addr;
        let value = object.symbols[symbol.symbol().index()].n_value;
        Some(self.atom(symbol.object(), section, value.saturating_sub(start)))
    }
}

/// What `r` points at. An external binds to the definition that wins in
/// this link, or by name where dyld may choose another. Absolute symbols
/// and ARM64 explicit addends are values. Other targets are an atom and an
/// offset in it, a candidate's if `ids` numbers it. Flat lookup also binds
/// public strong definitions by name, so dyld may interpose them.
fn target_of(
    obj: &MachoObject,
    oi: ObjectId,
    bindings: Bindings<'_>,
    r: &RelocationInfo,
    source: Option<&MachoSection>,
) -> Option<RefinementTarget> {
    if obj.cputype == CPU_TYPE_ARM64 && r.r_type() == ARM64_RELOC_ADDEND {
        return Some(RefinementTarget::Constant(r.arm64_addend() as u64));
    }
    if !r.is_extern() {
        // Fields compare byte-for-byte, but a local field holds an input
        // address (an absolute pointer's) or a displacement from its input
        // place (a PC-relative one's). Retain the rebasing correction too:
        // equal fields at different places or into sections at different
        // input addresses can name different data.
        let section_id = InputSectionId::from_macho_ordinal(r.symbolnum())?;
        let place = if r.pcrel() { source?.addr.wrapping_add(r.r_address as u32 as u64) } else { 0 };
        let correction = place.wrapping_sub(obj.sections.get(section_id.index())?.addr);
        return Some(bindings.atom(oi, section_id, correction));
    }
    let symbol_id = SymbolId::from_raw(r.symbolnum());
    let sym = obj.symbols.get(symbol_id.index())?;
    // These expressions expose the GOT slot itself. Its pointee's atom
    // identity cannot distinguish two slots holding aliases of one address.
    if (obj.cputype == CPU_TYPE_X86_64 && r.r_type() == X86_64_RELOC_GOT)
        || (obj.cputype == CPU_TYPE_ARM64 && r.r_type() == ARM64_RELOC_POINTER_TO_GOT)
    {
        let symbol = InputSymbolId::new(oi, symbol_id);
        return Some(if (sym.is_defined_sect() || sym.is_absolute()) && !sym.is_ext() {
            RefinementTarget::Slot(symbol)
        } else {
            RefinementTarget::Name(bindings.names.get(symbol))
        });
    }
    if sym.is_absolute() {
        return Some(RefinementTarget::Constant(sym.n_value));
    }
    if sym.is_ext() {
        let name = bindings.names.get(InputSymbolId::new(oi, symbol_id));
        if bindings.flat_namespace && !sym.is_private_ext() {
            return Some(RefinementTarget::Name(name));
        }
        if let Some(target) = bindings.bound(name) {
            return Some(target);
        }
        if sym.is_weak_def() {
            return Some(RefinementTarget::Name(name));
        }
    }
    if sym.is_defined_sect() {
        let section = *obj.sym_sect.get(symbol_id.index())?;
        let sec = obj.sections.get(section.index())?;
        Some(bindings.atom(oi, section, sym.n_value.saturating_sub(sec.addr)))
    } else {
        Some(RefinementTarget::Name(bindings.names.get(InputSymbolId::new(oi, symbol_id))))
    }
}

/// Per atom: named, by nothing another image can see, and by nothing whose
/// address this one may compare (`taken`). ld64 folds local and hidden
/// functions that are only called and auto-hidden weak definitions, and
/// keeps an exported function's address its own. A weak name is exported
/// when any of its copies is (`exported_weak`), whichever copy wins.
///
/// A weak copy that loses to another (`winners`) is no atom to fold: the
/// image leaves it out, and references by its name reach the winner.
fn unobservable_atoms(
    obj: &MachoObject,
    oi: ObjectId,
    object_names: &ObjectNames,
    exported_weak: &NameSet,
    taken: &Taken,
    winners: Option<&Winners>,
) -> Vec<bool> {
    // Atoms with a name every copy of which is auto-hidden.
    let mut exempt = vec![false; obj.sections.len()];
    // Atoms with a name that reaches them.
    let mut reached = vec![false; obj.sections.len()];
    // Marked: named only privately, and by no name whose address is taken.
    let mut state = vec![Naming::Unnamed; obj.sections.len()];
    for (index, symbol) in obj.symbols.iter().enumerate() {
        if symbol.is_stab() || !symbol.is_defined_sect() {
            continue;
        }
        let Some(atom) = obj.sym_sect.get(index).map(|atom| atom.index()) else {
            continue;
        };
        let Some(slot) = state.get_mut(atom) else {
            continue;
        };
        if !symbol.is_ext() {
            // Assembler-local labels (`ltmp0`, `l_...`) name nothing.
            if !obj.sym_name(symbol).starts_with(b"l") {
                slot.note(true);
                reached[atom] = true;
            }
            continue;
        }
        let id = InputSymbolId::new(oi, SymbolId::from_usize_unchecked(index));
        let name = object_names.get(id);
        let exported =
            !symbol.is_private_ext() && !auto_hidden(symbol) || symbol.is_weak_def() && exported_weak.contains(&name);
        slot.note(!exported && !taken.name(name));
        exempt[atom] |= taken.exempt(name);
        let winner = winners.and_then(|winners| winners.get(name));
        reached[atom] |= winner.is_none_or(|winner| winner == id);
    }
    (state.into_iter().zip(exempt).enumerate())
        .map(|(atom, (naming, exempt))| reached[atom] && naming.only_marked() && !taken.atom(oi, atom, exempt))
        .collect()
}

/// The weak names some object defines exported: the output exports them,
/// even where a hidden or auto-hidden copy wins.
fn exported_weak_names(par: &bald_par::Par, objects: &[MachoObject], object_names: &ObjectNames) -> NameSet {
    use rayon::prelude::*;
    (par.iter(objects).enumerate())
        .flat_map_iter(|(oi, obj)| {
            (obj.symbols.iter().enumerate())
                .filter(|(_, symbol)| {
                    !symbol.is_stab()
                        && symbol.is_defined_sect()
                        && symbol.is_ext()
                        && symbol.is_weak_def()
                        && !symbol.is_private_ext()
                        && symbol.n_desc & N_WEAK_REF == 0
                })
                .map(move |(si, _)| {
                    object_names
                        .get(InputSymbolId::new(ObjectId::from_usize_unchecked(oi), SymbolId::from_usize_unchecked(si)))
                })
        })
        .collect()
}

/// Everything about an atom that does not depend on what its relocations
/// resolve to: size, bytes, and the shape of the relocation list.
fn shape(obj: &MachoObject, sec: &MachoSection, targets: &[RefinementTarget]) -> u64 {
    let mut h = hash(0x517c_c1b7_2722_0a95, sec.size);
    h = hash_bytes(h, obj.section_bytes(sec));
    h = hash(h, sec.relocs.len() as u64);
    for (r, target) in sec.relocs.iter().zip(targets) {
        // The high byte carries every relocation-shape bit; the low
        // 24 bits name its target, which is compared separately.
        h = hash(h, u64::from(r.r_info & 0xff00_0000) | ((r.r_address as u32 as u64) << 32));
        if let RefinementTarget::Name(n) = target {
            h = hash(h, n.index() as u64);
        }
    }
    h
}

/// A hash of what is cheap to read of `sec` and that equal atoms share.
fn outline(obj: &MachoObject, sec: &MachoSection) -> u64 {
    let bytes = obj.section_bytes(sec);
    let mut h = hash(hash(0x9216_d5d9_8979_fb1b, sec.size), sec.relocs.len() as u64);
    h = hash_bytes(h, &bytes[..bytes.len().min(64)]);
    // A relocation's low 24 bits name its target.
    sec.relocs
        .iter()
        .take(8)
        .fold(h, |h, r| hash(h, u64::from(r.r_info & 0xff00_0000) | (u64::from(r.r_address as u32) << 32)))
}

/// Which of `count` hashes occur more than once, and whether any does: by
/// sorting them, on all threads, rather than through a set on one.
fn repeated(par: &bald_par::Par, count: usize, hash_at: impl Fn(usize) -> u64 + Sync) -> (Vec<bool>, bool) {
    let mut hashes: Vec<(u64, u32)> = par.into_iter(0..count).map(|index| (hash_at(index), index as u32)).collect();
    par.sort_unstable(&mut hashes);
    let mut shared = vec![false; count];
    let mut any = false;
    for run in hashes.chunk_by(|a, b| a.0 == b.0).filter(|run| run.len() > 1) {
        any = true;
        for &(_, index) in run {
            shared[index as usize] = true;
        }
    }
    (shared, any)
}

/// Frozen output of candidate discovery. The two candidate columns have
/// the same order, while unwind records are indexed by input object.
///
/// ```compile_fail
/// use bald_macho_icf_candidates::Candidates;
/// fn mix(a: Candidates, b: Candidates) -> Candidates {
///     Candidates { atoms: a.atoms, prepared: b.prepared, unwind: b.unwind }
/// }
/// ```
pub struct Candidates {
    atoms: Vec<AtomId>,
    prepared: Vec<(u64, Vec<RefinementTarget>)>,
    unwind: Vec<ObjectUnwind>,
}

impl Candidates {
    #[inline]
    pub fn atoms(&self) -> &[AtomId] {
        &self.atoms
    }
    #[inline]
    pub fn prepared(&self) -> &[(u64, Vec<RefinementTarget>)] {
        &self.prepared
    }
    #[inline]
    pub fn unwind_by_object(&self) -> &[ObjectUnwind] {
        &self.unwind
    }
}

/// Which code atoms `mode` may fold. `All` folds any. `Deduplicate` folds
/// what ld64's deduplication folds: atoms no exported symbol names and whose
/// addresses nothing takes, or does not matter. `Safe`
/// folds, in an object with a `-faddrsig` table, the atoms whose addresses
/// no table marks significant, as ld64.lld does; in one without, none.
///
/// `literals` are the folds of literal atoms. `aliased` says that the link
/// names symbols by `-alias`.
pub fn build(
    par: &bald_par::Par,
    objects: &[MachoObject],
    object_names: &ObjectNames,
    mode: IcfMode,
    flat_namespace: bool,
    literals: &Folds,
    aliased: bool,
) -> Option<Candidates> {
    let significant = (mode == IcfMode::Safe).then(|| addrsig::significant_names(objects, object_names));
    let exported_weak =
        if mode != IcfMode::Deduplicate { NameSet::default() } else { exported_weak_names(par, objects, object_names) };
    // An alias can bind a name to something other than its definition.
    let winners = (!aliased).then(|| Winners::new(par, objects, object_names, mode == IcfMode::Deduplicate));
    let taken = (mode == IcfMode::Deduplicate).then(|| bald_macho_icf_taken::find(par, objects, object_names));
    let per_object: Vec<Vec<usize>> = (par.iter(objects).enumerate())
        .map(|(oi, obj)| {
            if obj.flags & MH_SUBSECTIONS_VIA_SYMBOLS == 0 {
                return Vec::new();
            }
            // Unwind identity is compared through `__compact_unwind`. An
            // object with only `__eh_frame` keeps its CFI and LSDAs in FDEs,
            // which nothing compares, so its functions must not fold: two
            // with the same code may catch different exceptions.
            let section_of = |kind| obj.sections.iter().any(|section| section.is_section(kind));
            if section_of(bald_macho_types::SectionKind::EhFrame)
                && !section_of(bald_macho_types::SectionKind::CompactUnwind)
            {
                return Vec::new();
            }
            let foldable = match (mode, significant.as_ref()) {
                (IcfMode::All, _) => None,
                // Without a table, any address the object takes may be
                // compared: ld64.lld folds none of its atoms, and neither
                // does safe folding here. Deduplication's rule would fold
                // local and hidden functions whose pointers the program
                // compares.
                (IcfMode::Safe, Some(names)) => {
                    let oi = ObjectId::from_usize_unchecked(oi);
                    let Some(atoms) = addrsig::insignificant_atoms(obj, oi, object_names, names) else {
                        return Vec::new();
                    };
                    Some(atoms)
                }
                _ => (taken.as_ref()).map(|taken| {
                    let oi = ObjectId::from_usize_unchecked(oi);
                    unobservable_atoms(obj, oi, object_names, &exported_weak, taken, winners.as_ref())
                }),
            };
            (obj.sections.iter().enumerate())
                .filter(|&(si, sec)| splittable(sec) && foldable.as_ref().is_none_or(|atoms| atoms[si]))
                .map(|(si, _)| si)
                .collect()
        })
        .collect();
    if per_object.iter().map(Vec::len).sum::<usize>() < 2 {
        return None;
    }
    // Each candidate's dense id, by object and atom: a table per object
    // instead of a map probed for every relocation.
    let mut first_id = Vec::with_capacity(objects.len());
    let mut total = 0usize;
    for sections in &per_object {
        first_id.push(total);
        total += sections.len();
    }
    if total < 2 {
        return None;
    }
    let atoms: Vec<AtomId> = (per_object.iter().enumerate())
        .flat_map(|(oi, sections)| sections.iter().map(move |&si| AtomId::from_indices_unchecked(oi, si)))
        .collect();
    let ids: Vec<Vec<u32>> = (par.iter(&per_object).enumerate())
        .map(|(oi, sections)| {
            let mut ids = vec![u32::MAX; objects[oi].sections.len()];
            for (index, &si) in sections.iter().enumerate() {
                ids[si] = (first_id[oi] + index) as u32;
            }
            ids
        })
        .collect();

    let bindings =
        Bindings { objects, names: object_names, flat_namespace, ids: &ids, winners: winners.as_ref(), literals };
    let metadata: Vec<_> = par
        .iter(objects)
        .map(|object| {
            let mut present = false;
            let mut exceptions = false;
            for section in object
                .sections
                .iter()
                .filter(|section| section.is_section(bald_macho_types::SectionKind::CompactUnwind))
            {
                present = true;
                exceptions |= section.relocs.iter().any(|r| matches!(r.r_address % 32, 16 | 24));
            }
            (present, exceptions)
        })
        .collect();
    let has_metadata = metadata.iter().any(|&(present, _)| present);
    // An atom whose size, first bytes and first relocations no other shares
    // cannot fold: only the rest are hashed whole and have their relocations
    // resolved.
    let outlines: Vec<u64> = (par.iter(&atoms))
        .map(|atom| {
            let object = &objects[atom.object().index()];
            outline(object, &object.sections[atom.section().index()])
        })
        .collect();
    let (shared, _) = repeated(par, outlines.len(), |index| outlines[index]);
    // Resolve relocation identities once. Refinement then visits dense class
    // arrays, as on ELF, without rehashing names or probing an atom map.
    let mut prepared: Vec<_> = (par.iter(&atoms).zip(&shared).zip(&outlines))
        .map(|((&atom, &shared), &outline)| {
            if !shared {
                return (outline, Vec::new());
            }
            let object = &objects[atom.object().index()];
            let section = &object.sections[atom.section().index()];
            let mut targets = Vec::with_capacity(section.relocs.len() + usize::from(metadata[atom.object().index()].1));
            targets.extend(section.relocs.iter().map(|relocation| {
                let target = target_of(object, atom.object(), bindings, relocation, Some(section));
                target.unwrap_or(RefinementTarget::Missing)
            }));
            let shape = shape(object, section, &targets);
            let seed = targets.iter().fold(shape, |h, t| hash(h, target_hash(t, |_| unreachable!())));
            (seed, targets)
        })
        .collect();
    // A unique code hash cannot fold. Hash collisions only add work:
    // the final partition still compares code and metadata exactly.
    let unwind = if has_metadata {
        let uniform = prepared.windows(2).all(|pair| pair[0].0 == pair[1].0);
        let (shared, any) =
            if uniform { (Vec::new(), true) } else { repeated(par, prepared.len(), |index| prepared[index].0) };
        // Metadata can only split code classes. With no repeated code
        // hash, neither unwind scanning nor exact partitioning can fold.
        if !any {
            return None;
        }
        let scan = |oi: usize, object: &MachoObject| {
            if uniform || per_object[oi].iter().all(|&si| shared[ids[oi][si] as usize]) {
                return unwind::scan::<false>(
                    object,
                    &per_object[oi],
                    ObjectId::from_usize_unchecked(oi),
                    bindings,
                    &ids[oi],
                );
            }
            let code: Vec<_> = per_object[oi].iter().copied().filter(|&si| shared[ids[oi][si] as usize]).collect();
            unwind::scan::<true>(object, &code, ObjectId::from_usize_unchecked(oi), bindings, &ids[oi])
        };
        let (unwind, framed): (Vec<_>, Vec<_>) = par
            .iter(objects)
            .enumerate()
            .map(|(oi, object)| {
                let unwind = scan(oi, object);
                let framed = unwind::only_framed(object, &unwind, &ids[oi]);
                (unwind, framed)
            })
            .unzip();
        let has_plain = unwind.iter().any(|object| !object.plain.is_empty());
        par.iter_mut(&mut prepared).enumerate().for_each(|(index, (seed, targets))| {
            let atom = atoms[index];
            let object = &objects[atom.object().index()];
            let metadata = &unwind[atom.object().index()];
            if framed[atom.object().index()].binary_search(&atom.section().index()).is_ok() {
                let identity = index as u64;
                *seed = hash(hash(*seed, 0x0046_5241_4d45), identity);
                targets.push(RefinementTarget::Constant(identity));
                return;
            }
            if has_plain {
                for &[offset, encoding] in metadata.plain(atom.section()) {
                    *seed = hash(*seed, hash(hash(0x0050_4c41_494e, offset), encoding));
                }
            }
            let all = metadata.exceptions.as_slice();
            if all.is_empty() {
                return;
            }
            let local = index - first_id[atom.object().index()];
            let (from, count) = if all.get(local).is_some_and(|record| record.function == atom.section().index())
                && (local == 0 || all[local - 1].function != atom.section().index())
                && all.get(local + 1).is_none_or(|record| record.function != atom.section().index())
            {
                (local, 1)
            } else {
                let from = all.partition_point(|record| record.function < atom.section().index());
                let count = all[from..].partition_point(|record| record.function == atom.section().index());
                (from, count)
            };
            let records = &all[from..from + count];
            let extra: usize = records.iter().map(|record| unwind::target_count(object, record)).sum();
            targets.reserve(extra);
            let old_len = targets.len();
            for (i, record) in records.iter().enumerate() {
                unwind::append(object, atom.object(), bindings, record, (from + i) as u32, targets);
            }
            *seed = targets[old_len..]
                .iter()
                .fold(*seed, |h, t| hash(h, target_hash(t, |index| all[index as usize].shape(object))));
        });
        unwind
    } else {
        Vec::new()
    };
    Some(Candidates { atoms, prepared, unwind })
}

fn target_hash(target: &RefinementTarget, metadata: impl FnOnce(u32) -> u64) -> u64 {
    match *target {
        RefinementTarget::Candidate(_, offset) => hash(1, offset),
        RefinementTarget::Local(atom, offset) => {
            hash(hash(hash(2, atom.object().index() as u64), atom.section().index() as u64), offset)
        }
        RefinementTarget::Name(name) => hash(3, name.index() as u64),
        RefinementTarget::Slot(id) => hash(hash(6, id.object().index() as u64), id.symbol().index() as u64),
        RefinementTarget::Constant(value) => hash(5, value),
        RefinementTarget::Metadata(index) => metadata(index),
        RefinementTarget::Missing => 4,
    }
}
