use anyhow::{Context, Result};
use bald_coff::CoffObject;
use bald_coff_index::SectionFamilies;
use bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL;
use bald_pe_icf_types::folds::Folds;
use bald_pe_placements::Placements;
use bald_pe_section_plan::{CallGraphOptions, Contribution};

use bald_pe_write_types::{InputSectionRef, OutputSectionId};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
mod call_graph;
pub mod import_key;
pub mod order_file;

/// An object's import group, and its place there (header, member or tail).
type ImportRole = (Vec<u8>, u8);

/// Sections whose contributions follow GNU import groups (header, members,
/// tail): the import tables, and binutils 2.46 `dlltool -y`'s delay-import
/// tables in `.didat$N`, whose descriptor points at the header's markers.
fn grouped_import_key(key: u64) -> bool {
    const IMPORTS: u64 = u64::from_be_bytes(*b"\0.idata$");
    const DELAYED: u64 = u64::from_be_bytes(*b"\0.didat$");
    match key >> 8 {
        IMPORTS => matches!(key as u8, b'2' | b'4'..=b'7'),
        DELAYED => matches!(key as u8, b'2'..=b'7'),
        _ => false,
    }
}
/// A section name's sort key: its first eight bytes, big-endian.
pub fn name_key(name: &[u8]) -> u64 {
    let mut bytes = [0u8; 8];
    let n = name.len().min(8);
    bytes[..n].copy_from_slice(&name[..n]);
    u64::from_be_bytes(bytes)
}

/// What sorts contributions of one key: the names longer than keys, whose keys are their first eight bytes. A name in a
/// place of its own, as many of GNU's are, keeps its input order.
fn beyond(key: u64, name: &[u8]) -> &[u8] {
    // `.CRT$` keys have a group in place of the dot.
    let named = name_key(name) ^ key;
    if name.len() > 8 && (named == 0 || name.starts_with(b".CRT$") && named << 8 == 0) { name } else { &[] }
}

/// The section and key that contributions sort by first.
fn place(&(_, out, key): &Contribution) -> (OutputSectionId, u64) {
    (out, key)
}

/// `contributions` by output section and key, and those of one section and key by `sort_groups`. Equal ones keep their
/// order.
fn sort_names<'a>(
    par: &bald_par::Par,
    contributions: Vec<Contribution>,
    long_names: &[u64],
    ranks: &[usize],
    name: impl Fn(InputSectionRef) -> &'a [u8] + Sync,
) -> Vec<Contribution> {
    let mut sorted = bald_bucket_sort::few::sort_by_few(par, &contributions, place).unwrap_or_else(|| {
        let mut sorted = contributions;
        par.sort_by_key(&mut sorted, place);
        sorted
    });
    sort_groups(par, &mut sorted, long_names, ranks, name);
    sorted
}

/// Contributions of one section and key, which are together: those with one of `long_names`' keys by whole names, so
/// that `.CRT$XCA` sorts before `.CRT$XCAA` whatever the input order, and those of import groups by `ranks`, which has
/// one for each object if there are any.
fn sort_groups<'a>(
    par: &bald_par::Par,
    contributions: &mut [Contribution],
    long_names: &[u64],
    ranks: &[usize],
    name: impl Fn(InputSectionRef) -> &'a [u8] + Sync,
) {
    let mut start = 0;
    while start < contributions.len() {
        let first = place(&contributions[start]);
        let end = start + contributions[start..].partition_point(|other| place(other) == first);
        let long = long_names.binary_search(&first.1).is_ok();
        let grouped = !ranks.is_empty() && grouped_import_key(first.1);
        if long || grouped {
            sort_group(par, &mut contributions[start..end], |input| {
                let name = long.then(|| beyond(first.1, name(input)));
                (name, if grouped { ranks[input.object().index()] } else { 0 })
            });
        }
        start = end;
    }
}

/// Contributions of one output section and key by whole names and ranks. MinGW's names share their first eight bytes
/// (`.text$_Z`), so most comparisons read both: each name is found once.
fn sort_group<'a>(
    par: &bald_par::Par,
    contributions: &mut [Contribution],
    key: impl Fn(InputSectionRef) -> (Option<&'a [u8]>, usize) + Sync,
) {
    let mut sorted: Vec<_> = par.iter(&*contributions).map(|&(input, ..)| (key(input), input)).collect();
    par.sort_by_key(&mut sorted, |&(key, _)| key);
    par.iter_mut(contributions).zip(&sorted).for_each(|(to, &(_, input))| to.0 = input);
}

pub fn order(
    par: &bald_par::Par,
    objects: &[CoffObject<'_>],
    placements: &[Placements],
    folds: &Folds,
    (mut contributions, long_names): (Vec<Contribution>, &[u64]),
    call_graph: CallGraphOptions<'_>,
    phase: &mut dyn FnMut(&str),
) -> Result<Vec<Contribution>> {
    // Traditional GNU import libraries use zero-length `.idata$4`/`$5`
    // sections in a DLL's header object as position markers, import entries in
    // the symbol members, and zero terminators in a tail object. Lazy archive
    // extraction necessarily discovers those as member, header, tail, but the
    // required layout is header, members, tail for each DLL. Recover the group
    // through the `.idata$7` member-to-header relocation and the descriptor's
    // header-to-tail relocation before sorting equal-name contributions.
    let mut import_group: Vec<Option<Vec<u8>>> = vec![None; objects.len()];
    let mut import_role = vec![1u8; objects.len()]; // 0 header, 1 member, 2 tail
    let mut import_heads: FxHashSet<Vec<u8>> = FxHashSet::default();
    let mut tail_group: FxHashMap<Vec<u8>, Vec<u8>> = FxHashMap::default();
    // dlltool -y's delay-import header keeps its descriptor in `.text$2`
    // (its `.idata$2` is empty); members name the header's `__tailMerge_`
    // thunk instead of relocating `.idata$7`, and the descriptor's DLL name
    // field (offset 4) is the tail's symbol. GNU ld groups them by member
    // name, which keeps the same header, members, tail order.
    let mut delay_heads: FxHashMap<Vec<u8>, Vec<u8>> = FxHashMap::default();
    // Few objects are import headers: find them in parallel.
    let delay_descriptors: Vec<(usize, bald_coff_types::Symbol)> = par
        .iter(objects)
        .enumerate()
        .filter(|(_, object)| object.has_sections(SectionFamilies::IDATA))
        .filter_map(|(oi, object)| {
            (object.symbols.iter())
                .find(|symbol| {
                    symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL
                        && symbol.section_number > 0
                        && object.symbol_name(symbol).starts_with(b"__DELAY_IMPORT_DESCRIPTOR_")
                })
                .map(|descriptor| (oi, descriptor))
        })
        .collect();
    for (oi, descriptor) in delay_descriptors {
        let object = &objects[oi];
        let group = object.symbol_name(&descriptor).to_vec();
        for symbol in object.symbols.iter() {
            if symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL && symbol.section_number > 0 {
                delay_heads.insert(object.symbol_name(&symbol).to_vec(), group.clone());
            }
        }
        let si = descriptor.section_number as usize - 1;
        for relocation in object.relocs(si) {
            if relocation.virtual_address != descriptor.value + 4 {
                continue;
            }
            let symbol = object
                .symbols
                .get(relocation.symbol.index())
                .with_context(|| format!("{}: relocation symbol is outside the symbol table", object.name))?;
            tail_group.insert(object.symbol_name(&symbol).to_vec(), group.clone());
        }
        import_heads.insert(group.clone());
        import_group[oi] = Some(group);
        import_role[oi] = 0;
    }
    let headers: Vec<usize> = par
        .iter(objects)
        .enumerate()
        .filter(|(_, object)| object.has_sections(SectionFamilies::IDATA))
        .filter(|(_, object)| {
            (object.sections.iter().enumerate())
                .any(|(si, section)| section.size_of_raw_data != 0 && object.section_name_at(si) == b".idata$2")
        })
        .map(|(oi, _)| oi)
        .collect();
    for oi in headers {
        let object = &objects[oi];
        for (si, section) in object.sections.iter().enumerate() {
            if object.section_name_at(si) != b".idata$2" || section.size_of_raw_data == 0 {
                continue;
            }
            let Some(group) = object
                .symbols
                .iter()
                .find(|symbol| {
                    symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL && symbol.section_number as usize == si + 1
                })
                .map(|symbol| object.symbol_name(&symbol).to_vec())
            else {
                continue;
            };
            import_heads.insert(group.clone());
            import_group[oi] = Some(group.clone());
            import_role[oi] = 0;
            for relocation in object.relocs(si) {
                if relocation.virtual_address != 12 {
                    continue;
                }
                let symbol = object
                    .symbols
                    .get(relocation.symbol.index())
                    .with_context(|| format!("{}: relocation symbol is outside the symbol table", object.name))?;
                tail_group.insert(object.symbol_name(&symbol).to_vec(), group.clone());
            }
        }
    }
    // Few names are heads or tails: rule out most others by length first.
    let lengths = bald_name_table::Lengths::of(
        (import_heads.iter().chain(tail_group.keys()).chain(delay_heads.keys())).map(Vec::as_slice),
    );
    // A member's group or a tail's, with its role.
    let find = |object: &CoffObject<'_>| -> Result<Option<ImportRole>> {
        let mut group = None;
        for section_index in 0..object.sections.len() {
            if object.section_name_at(section_index) != b".idata$7" {
                continue;
            }
            for relocation in object.relocs(section_index) {
                let symbol = object
                    .symbols
                    .get(relocation.symbol.index())
                    .with_context(|| format!("{}: relocation symbol is outside the symbol table", object.name))?;
                let name = object.symbol_name(&symbol);
                if import_heads.contains(name) {
                    group = Some((name.to_vec(), 1));
                    break;
                }
            }
        }
        if group.is_some() {
            return Ok(group);
        }
        // The names of external symbols that are defined here or are not.
        let names = |defined: bool| {
            (object.symbols.iter())
                .filter(move |symbol| {
                    symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL
                        && if defined { symbol.section_number > 0 } else { symbol.section_number == 0 }
                })
                .map(|symbol| object.symbol_name(&symbol))
                .filter(|name| lengths.admits(name))
        };
        let member = names(false)
            .find_map(|name| import_heads.get(name))
            .or_else(|| names(false).find_map(|name| delay_heads.get(name)));
        if let Some(group) = member {
            return Ok(Some((group.clone(), 1)));
        }
        Ok(names(true).find_map(|name| tail_group.get(name)).map(|group| (group.clone(), 2)))
    };
    if !import_heads.is_empty() {
        let found: Vec<Result<Option<ImportRole>>> = (par.iter(objects).zip(&import_group))
            .map(|(object, group)| if group.is_some() { Ok(None) } else { find(object) })
            .collect();
        for (oi, found) in found.into_iter().enumerate() {
            if let Some((group, role)) = found? {
                import_group[oi] = Some(group);
                import_role[oi] = role;
            }
        }
    }

    // GNU SORT(*) and LLD MinGW order archive-qualified imports by archive
    // first. Cache the complete key once so comparison and radix paths agree.
    for (index, group) in import_group.iter_mut().enumerate() {
        let Some(group) = group else {
            continue;
        };
        let object = &objects[index];
        object.origin.source(&object.name).with_native_parts(|archive, member| {
            let Some(member) = member else {
                return;
            };
            *group = import_key::import_key(archive, group, import_role[index], member);
        });
    }

    phase("pe-section-import-groups");
    // Names compare once, not in each comparison of their objects' sections.
    let mut names: Vec<_> = import_group.iter().filter_map(Option::as_deref).collect();
    names.sort_unstable();
    names.dedup();
    let ranks: Vec<usize> = if names.is_empty() {
        Vec::new()
    } else {
        (par.iter(&import_group).zip(&import_role))
            .map(|(group, &role)| {
                let group = group.as_deref().map_or(0, |name| 1 + names.partition_point(|&other| other < name));
                group * 3 + usize::from(role)
            })
            .collect()
    };
    // A `$` suffix controls contribution order whatever the command-line order.
    // The stable sort keeps input order within each block of identical names,
    // except for the GNU import groups above.
    let name = |input: InputSectionRef| objects[input.object().index()].section_name_at(input.section().index());
    contributions = sort_names(par, contributions, long_names, &ranks, name);
    if !call_graph.order.is_empty() {
        order_file::apply(objects, &mut contributions, call_graph.order);
    } else if call_graph.enabled {
        call_graph::order(
            par,
            objects,
            placements,
            folds,
            &mut contributions,
            (call_graph.named, call_graph.named_file, call_graph.print_symbol_order),
        )?;
    }
    phase("pe-section-sort");
    Ok(contributions)
}
/// Sorts the sections of each run with one output section and one name by
/// their ranks. No other section moves, and those of one rank keep their order.
fn rank_within_names<'a>(
    contributions: &mut [Contribution],
    name: impl Fn(InputSectionRef) -> &'a [u8],
    rank: impl Fn(InputSectionRef) -> usize,
) {
    let mut start = 0;
    while start < contributions.len() {
        let (first, out, _) = contributions[start];
        let shared = name(first);
        let mut end = start + 1;
        while end < contributions.len() && contributions[end].1 == out && name(contributions[end].0) == shared {
            end += 1;
        }
        contributions[start..end].sort_by_key(|&(input, _, _)| rank(input));
        start = end;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What the sort has to give: the order of whole names, for those that sort by name.
    fn expected(a: (u64, &[u8]), b: (u64, &[u8])) -> std::cmp::Ordering {
        let named = |(key, name): (u64, &[u8])| {
            name_key(name) == key || name.starts_with(b".CRT$") && name_key(name) << 8 == key << 8
        };
        a.0.cmp(&b.0).then_with(|| if named(a) && named(b) { a.1.cmp(b.1) } else { std::cmp::Ordering::Equal })
    }

    #[test]
    fn names_sort_whole_and_imports_by_rank_with_ties_in_input_order() {
        // `.CRT$` has a group in its key, and `.eh_frame` a key that is no name's.
        let crt = |name| name_key(name) & 0x00ff_ffff_ffff_ffff | 1 << 56;
        let names: [(u64, &[u8]); 14] = [
            (crt(b".CRT$XCZ"), b".CRT$XCZ"),
            (crt(b".CRT$XCA"), b".CRT$XCAA"),
            (crt(b".CRT$XCA"), b".CRT$XCA"),
            (crt(b".CRT$XCA"), b".CRT$XCAB"),
            (crt(b".CRT$XCU"), b".CRT$XCU"),
            (name_key(b".text"), b".text.b"),
            (name_key(b".text"), b".text"),
            (name_key(b".text"), b".text.long_name"),
            (name_key(b".text$_Z1b"), b".text$_Z1b"),
            (name_key(b".text$_Z1a"), b".text$_Z1a"),
            (1, b".eh_frame$b"),
            (1, b".eh_frame$a"),
            (name_key(b".idata$4"), b".idata$4"),
            (name_key(b".idata$5"), b".idata$5"),
        ];
        let mut long_names: Vec<u64> = names.iter().filter(|(_, name)| name.len() > 8).map(|&(key, _)| key).collect();
        long_names.sort_unstable();
        long_names.dedup();
        bald_test_support_par::par(|par| {
            for (count, outs) in [(0, 1), (1, 1), (2, 1), (500, 4), (40_000, 4), (40_000, 50)] {
                for modulus in [0, 1, 5, 1000] {
                    let ranks: Vec<usize> =
                        (0..if modulus == 0 { 0 } else { count }).map(|at| at * 7919 % modulus).collect();
                    let name = |input: InputSectionRef| names[input.section().index()].1;
                    let rank = |&(input, _, key): &Contribution| {
                        if modulus != 0 && grouped_import_key(key) { ranks[input.object().index()] } else { 0 }
                    };
                    let given: Vec<Contribution> = (0..count)
                        .map(|at| {
                            let section = at * 31 % names.len();
                            let input = InputSectionRef::from_indices_unchecked(at, section);
                            (input, OutputSectionId::from_usize_unchecked(at / 3 % outs), names[section].0)
                        })
                        .collect();
                    let mut wanted = given.clone();
                    wanted.sort_by(|a, b| {
                        a.1.cmp(&b.1)
                            .then_with(|| expected((a.2, name(a.0)), (b.2, name(b.0))))
                            .then_with(|| rank(a).cmp(&rank(b)))
                    });
                    assert_eq!(sort_names(par, given, &long_names, &ranks, name), wanted, "{count} of {modulus}");
                }
            }
        });
    }
}
