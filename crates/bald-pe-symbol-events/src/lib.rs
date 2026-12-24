use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_SYM_ABSOLUTE, IMAGE_SYM_CLASS_EXTERNAL};
use bald_pe_names::names::{IdItem, NONE};
use bald_pe_write_plan::{Def, NO_RVA};
use bald_pe_write_prepare::Prepared;
/// One object's definitions, in symbol order.
pub struct Events<'a> {
    /// Each symbol's address, or `NO_RVA`.
    pub local: Vec<u64>,
    /// Its symbols that define their names in the image.
    pub inputs: Vec<IdItem<'a, Def>>,
    /// Its other events, each with how many `inputs` precede it.
    pub others: Vec<(usize, Definition<'a>)>,
}
pub enum Definition<'a> {
    /// A definition in a COMDAT that /OPT:REF collected: never chosen,
    /// but still a duplicate of any other definition.
    Collected(&'a [u8]),
    Absolute(&'a [u8], u64, usize),
    Section(&'a [u8]),
    /// An actual undefined symbol whose alternate name may become a public.
    Alias(&'a [u8]),
    Error(anyhow::Error),
}

fn fresh<'a, const WIDE: bool, const ALIASES: bool>(
    object_index: usize,
    object: &'a CoffObject<'a>,
    prepared: &Prepared<'a>,
    absolute_values: &[u64],
) -> Events<'a> {
    let mut local = vec![NO_RVA; object.symbols.len()];
    let ids = prepared.names.and_then(|names| object.name_ids(names.table()));
    let mut inputs = Vec::with_capacity(object.defined_external_count());
    let mut others = Vec::new();
    for (symbol_index, symbol) in object.symbols.iter().enumerate() {
        if symbol.section_number <= 0 {
            if ALIASES
                && symbol.section_number == 0
                && symbol.value == 0
                && symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL
            {
                let name = object.symbol_name(symbol);
                if prepared.alternate_by_source.contains_key(name) {
                    others.push((inputs.len(), Definition::Alias(name)));
                }
            }
            if symbol.section_number == 0 && symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_SECTION {
                others.push((inputs.len(), Definition::Section(object.symbol_name(symbol))));
            }
            if symbol.section_number == IMAGE_SYM_ABSOLUTE && symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL {
                others.push((
                    inputs.len(),
                    Definition::Absolute(
                        object.symbol_name(symbol),
                        if WIDE { absolute_values[symbol_index] } else { u64::from(symbol.value) },
                        symbol_index,
                    ),
                ));
            }
            continue;
        }
        let section_index = symbol.section_number as usize - 1;
        let Some(placement) = prepared.placements[object_index].get(section_index) else {
            others.push((
                inputs.len(),
                Definition::Error(anyhow::anyhow!(
                    "{}: symbol {symbol_index} names section {} but the object has {}",
                    object.name,
                    symbol.section_number,
                    prepared.placements[object_index].len()
                )),
            ));
            break;
        };
        if placement.dropped() {
            if placement.collected()
                && !(placement.local_only
                    && prepared.comdats[object_index][section_index]
                        .is_some_and(|role| role.replaces_name(object.symbol_name(symbol))))
                && symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL
            {
                others.push((inputs.len(), Definition::Collected(object.symbol_name(symbol))));
            }
            continue;
        }
        if placement.local_only
            && symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL
            && prepared.comdats[object_index][section_index]
                .is_some_and(|role| role.replaces_name(object.symbol_name(symbol)))
        {
            continue;
        }
        // An output section with no storage is omitted from the image, but
        // its symbols keep the address layout gave it (the first section's): a
        // reference to a zero-sized object there must link (LLD #65855
        // rejects it as into a discarded section).
        let value =
            if symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_SECTION { 0 } else { symbol.value as u64 };
        let rva = prepared.outsecs[placement.out.index()].rva + placement.off + value;
        local[symbol_index] = rva;
        if symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL {
            inputs.push(IdItem {
                name: object.symbol_name(symbol),
                id: ids.and_then(|ids| ids.get(symbol_index)).copied().unwrap_or(NONE),
                value: Def::from_input(rva, placement.out, object_index, symbol_index),
            });
        }
    }
    Events { local, inputs, others }
}
/// Computing an object's symbol addresses is one pass over its symbol
/// table: caching them was far slower than recomputing.
pub fn events<'a>(
    index: usize,
    o: &'a CoffObject<'a>,
    p: &Prepared<'a>,
    absolute_values: &[u64],
    collect_aliases: bool,
) -> Events<'a> {
    let wide = !absolute_values.is_empty() && index == 0 && bald_coff_types::SyntheticObject::Defsym.is(&o.name);
    match (wide, collect_aliases && !p.directive_aliases.is_empty()) {
        (true, false) => fresh::<true, false>(index, o, p, absolute_values),
        (false, false) => fresh::<false, false>(index, o, p, &[]),
        (true, true) => fresh::<true, true>(index, o, p, absolute_values),
        (false, true) => fresh::<false, true>(index, o, p, &[]),
    }
}
