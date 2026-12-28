//! Map final, live Mach-O atoms to the partitioner's section identifiers.
use super::{is_frames, should_skip};
use anyhow::Result;
use bald_balanced_order_types::BalancedOrder;
use bald_balanced_partition::sections::Sections;
use bald_macho_atoms::Folds;
use bald_macho_ids::AtomId;
use bald_macho_input::MachoObject;
use bald_macho_live_state::LiveSections;
use rustc_hash::{FxHashMap, FxHashSet};

pub(super) fn order(
    par: &bald_par::Par,
    options: &BalancedOrder,
    objects: &[MachoObject],
    folds: &Folds,
    live: Option<&LiveSections>,
    visit: &mut [AtomId],
) -> Result<usize> {
    let mut sections = Sections::default();
    let mut groups = FxHashMap::default();
    for &atom in visit.iter() {
        let section = &objects[atom.object().index()].sections[atom.section().index()];
        // Keep typed tables (including constructors), unwind records, and
        // compiler-rt's parallel profiling arrays in their original order.
        if section.size == 0
            || section.sect_type() != bald_macho_types::S_REGULAR
            || is_frames(section)
            || section.sectname.starts_with("__llvm_")
            || should_skip(section, folds, live, atom)
        {
            continue;
        }
        let group = if options.sections.is_empty() {
            None
        } else {
            *groups
                .entry((section.segname, section.sectname))
                .or_insert_with(|| options.group(format!("{}{}", section.segname, section.sectname).as_bytes()))
        };
        sections.add(atom, section.is_code(), section.size, group);
    }
    if options.startup {
        for (file, object) in objects.iter().enumerate() {
            for (index, symbol) in object.symbols.iter().enumerate() {
                if symbol.is_stab() || !symbol.is_defined_sect() {
                    continue;
                }
                let atom = AtomId::from_indices_unchecked(file, object.sym_sect[index].index());
                let name = object.sym_name(symbol);
                // LLVM records the IR name, before the Darwin ABI prefix.
                let atom = *folds.get(&atom).unwrap_or(&atom);
                sections.name(atom, name);
                if let Some(linkage) = name.strip_prefix(b"_").or_else(|| name.strip_prefix(b"l_")) {
                    sections.name(atom, linkage);
                }
            }
        }
    }
    let mut ranked = sections.order(
        par,
        options,
        |atom| {
            let object = &objects[atom.object().index()];
            Ok(object.section_bytes(&object.sections[atom.section().index()]))
        },
        || {},
    )?;
    let placed = ranked.len();
    if placed != 0 {
        let selected: FxHashSet<_> = ranked.iter().copied().collect();
        ranked.extend(visit.iter().copied().filter(|atom| !selected.contains(atom)));
        visit.copy_from_slice(&ranked);
    }
    Ok(placed)
}
