//! Which native function symbols the archive replay follows as wasm-ld's
//! signature variants, and what the replay decided for names IR defines.
#![forbid(unsafe_code)]
pub mod groups;
pub mod imports;
pub mod references;
use anyhow::Result;
use bald_wasm_object::object::Object;
use bald_wasm_resolution::link::same_function_type;
use hashbrown::{HashMap, HashSet};

/// Function symbols of names that objects define with more than one
/// signature, for the replay to follow wasm-ld's variants of them. None when
/// bitcode takes part, since the replay does not know its signatures.
pub fn signature_variants(
    objects: &[Object<'_>],
    symbols: &bald_wasm_load_symbols::Symbols,
    bitcode: bool,
) -> Result<Vec<bald_wasm_signature_variants::Variant>> {
    if bitcode {
        return Ok(Vec::new());
    }
    let function = |file: usize, symbol: &bald_wasm_load_symbols::Symbol| {
        let object = &objects[file];
        let s = &object.symbols[symbol.index as usize];
        (s.kind == 0 && !object.discarded(s)).then_some((file, symbol.index as usize))
    };
    // The first definition of each name.
    let mut first: Vec<Option<(usize, usize)>> = Vec::new();
    let mut candidates = HashSet::new();
    for file in 0..objects.len() {
        for symbol in symbols.get(file).iter().filter(|symbol| symbol.definition) {
            if let Some(r) = function(file, symbol) {
                let id = symbol.id as usize;
                if id >= first.len() {
                    first.resize((id + 1).next_power_of_two(), None);
                }
                let first = *first[id].get_or_insert(r);
                if first != r && !candidates.contains(&symbol.id) && !same_function_type(objects, first, r)? {
                    candidates.insert(symbol.id);
                }
            }
        }
    }
    let mut variants = Vec::new();
    if candidates.is_empty() {
        return Ok(variants);
    }
    let mut classes: HashMap<u32, Vec<(usize, usize)>> = HashMap::new();
    for file in 0..objects.len() {
        for (position, symbol) in symbols.get(file).iter().enumerate() {
            let Some(r) = function(file, symbol).filter(|_| candidates.contains(&symbol.id)) else { continue };
            let classes = classes.entry(symbol.id).or_default();
            let mut class = None;
            for (index, &other) in classes.iter().enumerate() {
                if same_function_type(objects, other, r)? {
                    class = Some(index);
                    break;
                }
            }
            let class = class.unwrap_or_else(|| {
                classes.push(r);
                classes.len() - 1
            });
            variants.push(bald_wasm_signature_variants::Variant {
                file: file as u32,
                position: position as u32,
                class: class as u32,
                called: !symbol.definition && objects[file].is_called_directly(r.1),
            });
        }
    }
    Ok(variants)
}
/// For LTO: the native function symbols of names that a bitcode file
/// defines and native function symbols (definitions or references) give
/// more than one signature, and those names. Only there can wasm-ld's
/// signature variants change which definition a bitcode one meets.
pub fn met_variants(
    objects: &[Object<'_>],
    symbols: &bald_wasm_load_symbols::Symbols,
    lto: &bald_wasm_lto::lto::Lto<'_>,
    names: &bald_wasm_names::names::Names<'_>,
) -> Result<(Vec<bald_wasm_signature_variants::Variant>, std::collections::HashSet<usize>)> {
    let ir_defined: HashSet<usize> =
        lto.function_definitions().filter_map(|name| names.find(std::str::from_utf8(name).ok()?)).collect();
    let mut met: Vec<(u32, bald_wasm_signature_variants::Variant)> = Vec::new();
    let mut met_names = std::collections::HashSet::new();
    if ir_defined.is_empty() {
        return Ok((Vec::new(), met_names));
    }
    let function = |file: usize, symbol: &bald_wasm_load_symbols::Symbol| {
        let object = &objects[file];
        let s = &object.symbols[symbol.index as usize];
        (s.kind == 0 && !object.discarded(s)).then_some((file, symbol.index as usize))
    };
    let mut classes: HashMap<u32, Vec<(usize, usize)>> = HashMap::new();
    for file in 0..objects.len() {
        for (position, symbol) in symbols.get(file).iter().enumerate() {
            if !ir_defined.contains(&(symbol.id as usize)) {
                continue;
            }
            let Some(r) = function(file, symbol) else { continue };
            let classes = classes.entry(symbol.id).or_default();
            let mut class = None;
            for (index, &other) in classes.iter().enumerate() {
                if same_function_type(objects, other, r)? {
                    class = Some(index);
                    break;
                }
            }
            let class = class.unwrap_or_else(|| {
                classes.push(r);
                classes.len() - 1
            });
            met.push((
                symbol.id,
                bald_wasm_signature_variants::Variant {
                    file: file as u32,
                    position: position as u32,
                    class: class as u32,
                    called: !symbol.definition && objects[file].is_called_directly(r.1),
                },
            ));
        }
    }
    met.retain(|(id, _)| classes[id].len() > 1);
    met_names.extend(met.iter().map(|&(id, _)| id as usize));
    Ok((met.into_iter().map(|(_, variant)| variant).collect(), met_names))
}
/// Per name in Order::met_holders, the LTO input that prevails (the last
/// bitcode file, in wasm-ld's parse order, whose definition a variant holds:
/// regular and Thin LTO both keep the last prevailing copy), and the first
/// duplicate wasm-ld reports for it.
pub fn met_verdicts(
    order: &bald_wasm_load_order_types::Order,
    objects: &[Object<'_>],
    lto: &bald_wasm_lto::lto::Lto<'_>,
    names: &bald_wasm_names::names::Names<'_>,
) -> HashMap<String, bald_wasm_lto::lto::MetVerdict> {
    let inputs = lto.named_inputs();
    let file_name = |file: usize| match file.checked_sub(objects.len()) {
        None => objects[file].name.clone(),
        Some(input) => inputs[input].0.to_owned(),
    };
    let mut verdicts: HashMap<_, _> = (order.met_holders.iter())
        .map(|(id, holders)| {
            let prevailing =
                (order.bitcode_parse.iter().rev()).find(|&&input| holders.contains(&(objects.len() + input))).copied();
            (names.get(*id).to_owned(), bald_wasm_lto::lto::MetVerdict { prevailing, duplicate: None })
        })
        .collect();
    for &(id, existing, new) in &order.met_duplicates {
        if let Some(verdict) = verdicts.get_mut(names.get(id))
            && verdict.duplicate.is_none()
        {
            verdict.duplicate = Some((file_name(existing), file_name(new)));
        }
    }
    verdicts
}
