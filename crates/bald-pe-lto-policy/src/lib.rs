use anyhow::Result;
use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_SCN_LNK_COMDAT, IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_WEAK_EXTERNAL};
use bald_pe_names::{Spelling, undefined_symbol};
use rustc_hash::{FxHashMap, FxHashSet};

#[derive(Default)]
pub struct Selection {
    losers: FxHashMap<usize, Vec<usize>>,
    pub rejected: Vec<(usize, Vec<u8>)>,
    pub ir_winners: FxHashSet<Vec<u8>>,
    pub warnings: Vec<bald_pe_warning::Warning>,
}
impl Selection {
    /// Whether [`Self::apply`] changes no object.
    pub fn is_empty(&self) -> bool {
        self.losers.is_empty()
    }
    pub fn apply(&self, object: &mut CoffObject<'_>) -> Result<()> {
        if let Some(losers) = self.losers.get(&(object.data.as_ptr() as usize)) {
            let mut discarded = vec![false; object.sections.len()];
            for &index in losers {
                let symbol = &mut object.symbols.change()[index];
                let section = symbol.section_number.wrapping_sub(1) as usize;
                if object.sections.get(section).is_some_and(|s| s.characteristics & IMAGE_SCN_LNK_COMDAT != 0) {
                    // Keep the valid leader and its key. Discard its entire
                    // contribution instead of making the COMDAT malformed.
                    discarded[section] = true;
                } else {
                    symbol.section_number = 0;
                    symbol.value = 0;
                }
            }
            if discarded.iter().any(|&discard| discard) {
                let original = CoffObject::parse(object.name.clone(), object.data)?;
                let roles = bald_pe_comdat::comdat_info(&original)?;
                let mut children = vec![Vec::new(); object.sections.len()];
                for (section, role) in roles.iter().enumerate() {
                    if let Some(bald_pe_comdat::Comdat::Associative { parent }) = role {
                        children[parent.index()].push(section);
                    }
                }
                let mut queue: Vec<_> = discarded.iter().enumerate().filter_map(|(i, &d)| d.then_some(i)).collect();
                while let Some(parent) = queue.pop() {
                    for &child in &children[parent] {
                        if !discarded[child] {
                            discarded[child] = true;
                            queue.push(child);
                        }
                    }
                }
                object.selected_comdats.resize(object.sections.len(), None);
                for (selected, discard) in object.selected_comdats.iter_mut().zip(discarded) {
                    if discard {
                        *selected = Some(false);
                    }
                }
            }
        }
        Ok(())
    }
}
/// If libLTO's `symbols` have a definition of `name`: whether it is weak, and
/// whether it is in a COMDAT.
pub fn definition(symbols: &[(Vec<u8>, u32)], name: &[u8]) -> Option<(bool, bool)> {
    let (_, attributes) = symbols.iter().find(|(symbol, _)| symbol == name)?;
    // LTO_SYMBOL_DEFINITION_REGULAR, _TENTATIVE and _WEAK, and LTO_SYMBOL_COMDAT.
    let kind = attributes & 0x700;
    matches!(kind, 0x100 | 0x200 | 0x300).then_some((kind == 0x300, attributes & 0x4000 != 0))
}

/// `modules` maps each summary's address to its module and strong IR names.
pub fn select(objects: &[&CoffObject<'_>], modules: &FxHashMap<usize, (usize, FxHashSet<Vec<u8>>)>) -> Selection {
    let mut selection = Selection::default();
    let mut winners = FxHashMap::<Vec<u8>, (Option<usize>, String)>::default();
    for object in objects {
        let address = object.data.as_ptr() as usize;
        let ir = modules.get(&address);
        for (index, symbol) in object.symbols.iter().enumerate() {
            if symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL || symbol.section_number <= 0 {
                continue;
            }
            let name = object.symbol_name(&symbol);
            if ir.is_some_and(|(_, strong)| !strong.contains(name)) {
                continue;
            }
            let module = ir.map(|(module, _)| *module);
            if let Some((first, first_name)) = winners.get(name) {
                if module.is_none() && first.is_none() {
                    continue;
                }
                selection.warnings.push(
                    format!(
                        "duplicate symbol: {} in {} and {}",
                        String::from_utf8_lossy(name),
                        first_name,
                        object.name
                    )
                    .into(),
                );
                if let Some(module) = module {
                    selection.rejected.push((module, [b"\0".as_slice(), name].concat()));
                } else {
                    selection.losers.entry(address).or_default().push(index);
                }
            } else {
                if module.is_some() {
                    selection.ir_winners.insert(name.to_vec());
                }
                winners.insert(name.to_vec(), (module, object.name.clone()));
            }
        }
    }
    selection
}

/// Add each alias that leads to a name in `defined`.
fn define_aliases(defined: &mut FxHashSet<Vec<u8>>, aliases: &[(&[u8], &[u8])]) {
    let mut waiting = FxHashMap::<&[u8], Vec<&[u8]>>::default();
    let mut reached = Vec::new();
    for &(from, to) in aliases {
        if defined.contains(to) {
            reached.push(from);
        } else {
            waiting.entry(to).or_default().push(from);
        }
    }
    while let Some(name) = reached.pop() {
        if defined.insert(name.to_vec()) {
            reached.extend(waiting.remove(name).into_iter().flatten());
        }
    }
}

/// IR references nothing defines before code generation, with their objects.
/// Weak IR declarations remain optional even when another IR module has a
/// plain undefined declaration, as in lld-link's merged symbol table.
pub fn undefined_with_weak(
    objects: &[&CoffObject<'_>],
    summaries: &FxHashSet<usize>,
    imports: &[bald_coff_archive::ShortImport],
    weak_undefined: &FxHashSet<&[u8]>,
) -> Result<Vec<(Vec<u8>, String)>> {
    let mut defined: FxHashSet<Vec<u8>> = objects
        .iter()
        .flat_map(|object| {
            object
                .symbols
                .iter()
                .filter(|s| {
                    (s.storage_class == IMAGE_SYM_CLASS_EXTERNAL && (s.section_number != 0 || s.value != 0))
                        || s.storage_class == IMAGE_SYM_CLASS_WEAK_EXTERNAL
                })
                .map(|s| object.symbol_name(&s).to_vec())
        })
        .collect();
    for import in imports {
        defined.insert(import.name.to_vec());
        defined.insert([b"__imp_".as_slice(), &import.name].concat());
    }
    let aliases = bald_coff::alternate_names(objects.iter().copied())?;
    define_aliases(&mut defined, &aliases);
    let mut seen = FxHashSet::default();
    let mut undefined = Vec::new();
    for object in objects {
        if !summaries.contains(&(object.data.as_ptr() as usize)) {
            continue;
        }
        for symbol in object.symbols.iter() {
            if symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL || symbol.section_number != 0 || symbol.value != 0 {
                continue;
            }
            let name = object.symbol_name(&symbol);
            if defined.contains(name)
                || weak_undefined.contains(name)
                || name.strip_prefix(b"__imp_").is_some_and(|local| defined.contains(local))
                || synthetic(name)
                || !seen.insert(name)
            {
                continue;
            }
            undefined.push((name.to_vec(), object.name.clone()));
        }
    }
    Ok(undefined)
}

/// What to do about names nothing defines.
pub struct Unresolved<'a> {
    /// What the import libraries offer.
    pub imports: &'a [bald_coff_archive::ShortImport],
    /// The link goes on without them.
    pub allowed: bool,
    pub demangle: bool,
    /// How many to report, and whether the option is spelled as in MinGW.
    pub error_limit: (usize, bool),
}

/// Report an IR reference that code generation did not define either:
/// inline assembly in a function can define a label, possibly a local one,
/// that the bitcode symbol table does not list (LLD #76046 rejects it before
/// code generation).
pub fn undefined_after_codegen(
    undefined: &[(Vec<u8>, String)],
    generated: &[Vec<u8>],
    (unresolved, machine): (&Unresolved<'_>, u16),
) -> Result<()> {
    if undefined.is_empty() {
        return Ok(());
    }
    let mut defined = FxHashSet::default();
    for data in generated {
        let object = CoffObject::parse("lto", data)?;
        defined.extend(
            object
                .symbols
                .iter()
                .filter(|s| s.section_number != 0 || (s.storage_class == IMAGE_SYM_CLASS_EXTERNAL && s.value != 0))
                .map(|s| object.symbol_name(&s).to_vec()),
        );
    }
    let mut missing = undefined.iter().filter(|(name, _)| !defined.contains(name)).peekable();
    if missing.peek().is_none() {
        return Ok(());
    }
    let i386 = machine == bald_coff_types::IMAGE_FILE_MACHINE_I386;
    let spelling = Spelling { i386, gnu: false, demangle: unresolved.demangle };
    let messages = missing
        .map(|(name, object)| undefined_symbol(name, &format!("\n>>> referenced by {object}"), spelling))
        .collect();
    Err(bald_pe_locations::failure(messages, unresolved.error_limit))
}
fn synthetic(name: &[u8]) -> bool {
    let name = name.strip_prefix(b"__imp_").unwrap_or(name);
    // i386 spells the load configuration's symbols with one more underscore.
    if let Some(plain) = name.strip_prefix(b"_")
        && (plain.starts_with(b"__guard_") || plain == b"__enclave_config")
        && synthetic(plain)
    {
        return true;
    }
    matches!(
        name,
        b"__ImageBase"
            | b"___ImageBase"
            | b"__image_base__"
            | b"__guard_fids_count"
            | b"__guard_fids_table"
            | b"__guard_flags"
            | b"__guard_iat_count"
            | b"__guard_iat_table"
            | b"__guard_longjmp_count"
            | b"__guard_longjmp_table"
            | b"__guard_eh_cont_table"
            | b"__guard_eh_cont_count"
            | b"__enclave_config"
            | b"___safe_se_handler_table"
            | b"___safe_se_handler_count"
            | b"__CTOR_LIST__"
            | b"___CTOR_LIST__"
            | b"__DTOR_LIST__"
            | b"___DTOR_LIST__"
            | b"__RUNTIME_PSEUDO_RELOC_LIST__"
            | b"___RUNTIME_PSEUDO_RELOC_LIST__"
            | b"__RUNTIME_PSEUDO_RELOC_LIST_END__"
            | b"___RUNTIME_PSEUDO_RELOC_LIST_END__"
    )
}

#[cfg(test)]
mod tests {
    use super::define_aliases;

    #[test]
    fn aliases_are_defined_in_any_order() {
        let names: Vec<_> = (0..100_000).map(|at| at.to_string().into_bytes()).collect();
        let mut aliases: Vec<_> = names.windows(2).rev().map(|pair| (pair[1].as_slice(), pair[0].as_slice())).collect();
        aliases.extend([(b"x".as_slice(), b"y".as_slice()), (b"y", b"x"), (&names[0], &names[9])]);
        let mut defined = rustc_hash::FxHashSet::from_iter([names[3].clone()]);
        define_aliases(&mut defined, &aliases);
        assert_eq!(defined.len(), names.len());
        assert!(names.iter().all(|name| defined.contains(name)));
    }
}
