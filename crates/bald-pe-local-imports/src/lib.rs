//! lld-link's local imports (link.exe's LNK4217): a reference to `__imp_X`
//! that nothing else resolves, where the link itself defines X, resolves to
//! a pointer in `.rdata` holding X's address, with a base relocation, and
//! each object (or `/INCLUDE`) naming it is warned of.

use anyhow::{Result, ensure};
use bald_coff::CoffObject;
use bald_coff_archive::ShortImport;
use bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL;
use bald_error::implementation::integer_context as int_context;
use bald_name_table::{KeyedMap, KeyedSet};
use bald_pe_image_layout::symbols::{ImportAddresses, Symbols, import_addresses};
use bald_pe_names::chains;
use bald_pe_resolve_target::{RelocTargetContext, resolve_name};
use bald_pe_write_plan::{Def, IMAGE_REL_BASED_DIR64, IMAGE_REL_BASED_HIGHLOW};
use bald_pe_write_prepare::Prepared;
use bald_pe_write_prepare::reserve_rdata;
use bald_pe_write_types::OutputSectionId;
use rayon::iter::ParallelIterator as _;
use rustc_hash::FxHashMap;

/// The pointers reserved: each `__imp_X` with its offset in `out`.
pub struct LocalImports<'a>(Option<Reservation<'a>>);

struct Reservation<'a> {
    out: OutputSectionId,
    slots: Vec<(&'a [u8], u64)>,
}

/// The names `__imp_` name `name` may point at, the first the link defines:
/// X, and in an ARM64EC image X's ARM64EC name, then the same without an
/// `aux_` (lld-link's `SymbolTable::resolveRemainingUndefines`).
fn targets(name: &[u8], arm64ec: bool) -> Vec<std::borrow::Cow<'_, [u8]>> {
    let target = &name[b"__imp_".len()..];
    let mut targets = vec![target.into()];
    if arm64ec {
        targets.extend(bald_pe_arm64ec_names::mangled(target).map(Into::into));
        if let Some(plain) = target.strip_prefix(b"aux_") {
            targets.push(plain.into());
            targets.extend(bald_pe_arm64ec_names::mangled(plain).map(Into::into));
        }
    }
    targets
}

/// Names the linker defines.
fn is_synthetic(name: &[u8]) -> bool {
    matches!(
        name,
        b"__ImageBase"
            | b"___ImageBase"
            | b"__image_base__"
            | b"__CTOR_LIST__"
            | b"___CTOR_LIST__"
            | b"__DTOR_LIST__"
            | b"___DTOR_LIST__"
            | b"__RUNTIME_PSEUDO_RELOC_LIST__"
            | b"___RUNTIME_PSEUDO_RELOC_LIST__"
            | b"__RUNTIME_PSEUDO_RELOC_LIST_END__"
            | b"___RUNTIME_PSEUDO_RELOC_LIST_END__"
            | b"__guard_flags"
            | b"__guard_fids_table"
            | b"__guard_fids_count"
            | b"__guard_iat_table"
            | b"__guard_iat_count"
            | b"__guard_longjmp_table"
            | b"__guard_longjmp_count"
            | b"__guard_eh_cont_table"
            | b"__guard_eh_cont_count"
            | b"__enclave_config"
    )
}

/// Each undefined `__imp_X` an `/INCLUDE` or an input's symbol table names,
/// that no import, alias or definition supplies while the link defines X
/// (or X is an alias). lld-link makes such a pointer for every one, before
/// it collects unreferenced sections. An `/ALTERNATENAME` of `__imp_X` to a
/// name nothing defines supplies nothing.
fn local_imports<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    prepared: &Prepared<'a>,
    imports: &[ShortImport],
) -> Vec<&'a [u8]> {
    let slots = import_addresses(prepared).slots;
    let imported: KeyedSet<&[u8]> =
        (imports.iter().map(|import| import.name.as_slice())).chain(slots.keys().map(|s| s.as_slice())).collect();
    let (weak, alternate) = (&prepared.coff_weak_by_source, &prepared.alternate_by_source);
    // An alias to another import, a weak external or the linker's own name.
    let supplied = |name: &[u8]| {
        weak.contains_key(name) || imported.contains(name) || name.starts_with(b"__imp_") || is_synthetic(name)
    };
    let step = |name| if supplied(name) { Err(true) } else { alternate.get(name).copied().ok_or(false) };
    let ends = chains::Ends::default();
    let aliased = |name: &[u8]| {
        let fallback = alternate.get(name);
        weak.contains_key(name)
            || fallback.is_some_and(|&name| ends.follow(name, false, step, || alternate.keys().copied()))
    };
    let kinds = || imports.iter().map(|import| (import.name.as_slice(), import.import_type));
    let kinds: KeyedMap<&[u8], u16> = if prepared.arm64ec { kinds().collect() } else { Default::default() };
    // An ARM64EC image's import defines `__imp_aux_X` too.
    let ec_import =
        |name: &[u8]| prepared.arm64ec && bald_pe_arm64ec_imports::classify(name, |n| kinds.get(n).copied()).is_some();
    let local = |name: &[u8]| {
        name.strip_prefix(b"__imp_").is_some_and(|target| !aliased(name) && !imported.contains(target))
            && !ec_import(name)
    };
    // Every undefined reference, in input order.
    let externals = &prepared.externals;
    let undefined = externals.undefined(par);
    let name = |&(_, object, symbol): &(u32, usize, usize)| {
        Some(objects[object].symbol_name(&objects[object].symbols.at(symbol))).filter(|&name| local(name))
    };
    let undefined: Vec<&[u8]> = par.iter(&undefined).filter_map(name).collect();
    let mut seen = KeyedSet::default();
    let mut candidates: Vec<&[u8]> = (prepared.forced_symbols.iter().copied().filter(|&name| local(name)))
        .chain(undefined)
        .filter(|&name| seen.insert(name))
        .collect();
    if candidates.is_empty() {
        return candidates;
    }
    // Which of the candidates and their targets the inputs define.
    let targets: Vec<_> = candidates.iter().map(|&name| targets(name, prepared.arm64ec)).collect();
    // The names that the `/ALTERNATENAME`s of the candidates lead to.
    let mut fallback: KeyedSet<&[u8]> = KeyedSet::default();
    for name in &candidates {
        let mut next = alternate.get(name);
        while let Some(&name) = next.filter(|&&name| fallback.insert(name)) {
            next = alternate.get(name);
        }
    }
    let wanted: FxHashMap<u32, &[u8]> = (candidates.iter().copied())
        .chain(targets.iter().flatten().map(|target| target.as_ref()))
        .chain(fallback.iter().copied())
        .filter_map(|name| Some((externals.id(name)?, name)))
        .collect();
    // An absolute or COMMON symbol is a definition. So is `__imp_X` that GC
    // later collects, as lld-link resolves it before /OPT:REF (rustc defines
    // its own `__imp_` pointers in NODUPLICATES COMDATs). X itself must
    // survive: the pointer needs it.
    let pointer = |name: &&[u8]| name.starts_with(b"__imp_") || fallback.contains(name);
    let elsewhere = externals.objects.iter().flat_map(|object| {
        let pointers = object.collected.iter().filter(|(_, id)| wanted.get(id).is_some_and(&pointer));
        object.others.iter().chain(pointers)
    });
    let defined: KeyedSet<&[u8]> = (elsewhere.filter_map(|(_, id)| wanted.get(id)))
        .chain(wanted.iter().filter(|&(&id, _)| externals.first(id).is_some()).map(|(_, name)| name))
        .copied()
        .collect();
    // The names lld-link's symbol table holds as undefined references; only
    // such a name can take its `/ALTERNATENAME`.
    let referenced: KeyedSet<&[u8]> = (prepared.forced_symbols.iter().copied())
        .chain(
            (prepared.export_requests.iter())
                .filter(|request| !request.is_forwarder())
                .map(|request| request.target_name().as_slice()),
        )
        .chain(wanted.iter().filter(|&(&id, _)| externals.referenced(id).is_some()).map(|(_, &name)| name))
        .collect();
    let mut targets = targets.iter();
    let mut ends = FxHashMap::default();
    let step = |name| if defined.contains(name) { Err(true) } else { alternate.get(name).copied().ok_or(false) };
    candidates.retain(|&name| {
        let all = targets.next().map_or(&[][..], Vec::as_slice);
        let target = &name[b"__imp_".len()..];
        let alias = (prepared.coff_weak_by_source.contains_key(target)
            || (prepared.alternate_by_source.contains_key(target) && referenced.contains(target)))
            && !leads_to(prepared, target, name);
        !defined.contains(name)
            && (all.iter().any(|target| defined.contains(target.as_ref())) || alias || is_synthetic(target))
            && !alternate.get(name).is_some_and(|&name| chains::end(&mut ends, name, false, step))
    });
    candidates
}

/// Whether the aliases of `source` lead to `end`. An X that is an alias of
/// `__imp_X` defines nothing: MSVCRT.lib has such a `_tzname`, for which the
/// Universal CRT has no import.
fn leads_to(prepared: &Prepared<'_>, source: &[u8], end: &[u8]) -> bool {
    let (weak, alternate) = (&prepared.coff_weak_by_source, &prepared.alternate_by_source);
    let next = |name: &&[u8]| weak.get(*name).or_else(|| alternate.get(*name)).copied();
    std::iter::successors(Some(source), next).take(weak.len() + alternate.len() + 1).any(|name| name == end)
}

/// Reserve the pointers of an lld-link-style link (`lld_link`); a
/// GNU-style one leaves `__imp_X` undefined, as GNU ld does.
pub fn reserve<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    prepared: &mut Prepared<'a>,
    imports: &[ShortImport],
    lld_link: bool,
) -> Result<LocalImports<'a>> {
    let names = if lld_link { local_imports(par, objects, prepared, imports) } else { Vec::new() };
    if names.is_empty() {
        return Ok(LocalImports(None));
    }
    // An `/INCLUDE` of one is satisfied, as one of an import is.
    for &name in &names {
        if prepared.forced_symbols.contains(&name) {
            prepared.forced_imports.insert(name);
        }
    }
    let width: u64 = if prepared.i386 { 4 } else { 8 };
    // `.rdata` offsets are 4-aligned; room to align the pointers to 8.
    let (out, offset) = reserve_rdata(prepared, width * names.len() as u64 + width - 4)?;
    let first = offset.next_multiple_of(width);
    let slots = (names.into_iter().enumerate()).map(|(index, name)| (name, first + index as u64 * width)).collect();
    Ok(LocalImports(Some(Reservation { out, slots })))
}

impl<'a> LocalImports<'a> {
    /// Define each `__imp_X` as its pointer, and warn of each as lld-link
    /// does: for each `/INCLUDE` of it, then for each input naming it.
    pub fn resolve(
        &self,
        objects: &[CoffObject<'_>],
        prepared: &Prepared<'_>,
        symbols: &mut Symbols<'a>,
        warnings: &mut Vec<bald_pe_warning::Warning>,
    ) {
        let Some(Reservation { out, slots }) = &self.0 else {
            return;
        };
        let rva = prepared.outsecs[out.index()].rva;
        let names: KeyedSet<&[u8]> = slots.iter().map(|&(name, _)| name).collect();
        let commons = std::cell::OnceCell::new();
        let warn = |warnings: &mut Vec<bald_pe_warning::Warning>, file: &str, name: &[u8]| {
            let all = targets(name, prepared.arm64ec);
            let target = (all.iter().find(|target| symbols.definitions.get(target).is_some()))
                .map_or(&name[b"__imp_".len()..], |target| target.as_ref());
            // lld-link names an alias's target, and a common's object.
            let source = (symbols.definitions.get(target)).and_then(|definition| definition.source());
            let (target, definer) = match source {
                Some((object, symbol)) => {
                    let object = &objects[object];
                    let symbol = &object.symbols.at(symbol);
                    (object.symbol_name(symbol), object.name.as_str())
                }
                None => (
                    target,
                    (commons.get_or_init(|| common_definers(objects)).get(target))
                        .map_or("<internal>", |&(_, object)| objects[object].name.as_str()),
                ),
            };
            warnings.push(bald_pe_warning::Warning::LocalImport {
                file: file.to_owned(),
                symbol: String::from_utf8_lossy(target).into_owned(),
                definer: definer.to_owned(),
                shown: prepared.spelling.name(target).into_owned(),
            });
        };
        for &name in prepared.forced_symbols.iter().filter(|name| names.contains(*name)) {
            warn(warnings, "<root>", name);
        }
        for object in objects {
            let mut warned = KeyedSet::default();
            for symbol in object.symbols.iter() {
                let name = object.symbol_name(&symbol);
                if symbol.section_number == 0
                    && symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL
                    && names.contains(name)
                    && warned.insert(name)
                {
                    warn(warnings, &object.name, name);
                }
            }
        }
        if prepared.debug_plan.as_ref().is_some_and(|debug| debug.has_pdb()) {
            symbols.local_import_publics.extend(slots.iter().map(|&(name, _)| name));
        }
        for &(name, offset) in slots {
            symbols.replace_definition(name, Def::synthetic(rva + offset, *out));
        }
    }

    /// Write each pointer, X's address, and return its base relocation.
    pub fn write(
        &self,
        file: &mut [u8],
        prepared: &Prepared<'_>,
        symbols: &Symbols<'_>,
        imports: &ImportAddresses,
        image_base: u64,
    ) -> Result<Vec<(u64, u16)>> {
        let Some(Reservation { out, slots }) = &self.0 else {
            return Ok(Vec::new());
        };
        let context = RelocTargetContext {
            objects: &[],
            absolutes: &symbols.absolutes,
            unresolved: &symbols.unresolved,
            definitions: &symbols.definitions,
            alternate_names: &prepared.alternate_by_source,
            coff_weak: &prepared.coff_weak_by_source,
            local_rvas: bald_pe_local_rvas::Locals::NONE,
            placements: bald_pe_placements::Placements::NONE,
            comdats: &[],
            import_slot_rvas: &imports.slots,
            thunk_rvas: &imports.thunks,
            x64_import_slots: imports.x64_slots(),
            null_weak: &symbols.null_weak,
        };
        let section = &prepared.outsecs[out.index()];
        let mut base_relocations = Vec::with_capacity(slots.len());
        for &(name, offset) in slots {
            let target = targets(name, prepared.arm64ec)
                .iter()
                .find_map(|target| resolve_name(target, &context, || None).ok())
                .ok_or(());
            let Ok(target) = target else {
                return Err(bald_error::resolution(format!("undefined symbol `{}`", prepared.spelling.name(name))));
            };
            let address = if target.absolute() { target.rva } else { image_base + target.rva };
            let at = usize::try_from(section.file_off + offset)?;
            if prepared.i386 {
                u32::try_from(address).map_err(|e| int_context(e, "i386 address exceeds 32 bits"))?;
            }
            ensure!(
                bald_pe_fast_reloc::write_address(file, at, address, prepared.i386),
                "local import pointer lies outside the image"
            );
            let kind = if prepared.i386 { IMAGE_REL_BASED_HIGHLOW } else { IMAGE_REL_BASED_DIR64 };
            // lld-link relocates every pointer, an absolute value's too.
            base_relocations.push((section.rva + offset, kind));
        }
        Ok(base_relocations)
    }
}

/// Each common symbol's size and the object whose symbol the link keeps, as
/// lld-link does: the first of the largest.
fn common_definers<'a>(objects: &'a [CoffObject<'_>]) -> KeyedMap<&'a [u8], (u32, usize)> {
    let mut best = KeyedMap::default();
    for (oi, object) in objects.iter().enumerate() {
        for symbol in object.symbols.iter() {
            if symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL && symbol.section_number == 0 && symbol.value != 0 {
                let (size, definer) = best.entry(object.symbol_name(&symbol)).or_insert((symbol.value, oi));
                if symbol.value > *size {
                    (*size, *definer) = (symbol.value, oi);
                }
            }
        }
    }
    best
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_common_symbols_definer_is_the_first_of_the_largest() {
        let object = |symbols: &[(&[u8; 8], u32)]| {
            let mut bytes = vec![0; 20];
            bytes[..2].copy_from_slice(&0x8664u16.to_le_bytes());
            bytes[8] = 20;
            bytes[12] = symbols.len() as u8;
            for &(name, size) in symbols {
                bytes.extend_from_slice(name);
                bytes.extend_from_slice(&size.to_le_bytes());
                bytes.extend_from_slice(&[0, 0, 0, 0, IMAGE_SYM_CLASS_EXTERNAL, 0]);
            }
            bytes.extend_from_slice(&4u32.to_le_bytes());
            bytes
        };
        let (a, b, c) = (b"aaaaaaaa", b"bbbbbbbb", b"cccccccc");
        let bytes = [object(&[(a, 4), (b, 8), (c, 0)]), object(&[(b, 8), (a, 16)]), object(&[(a, 16), (b, 4)])];
        let objects = bytes.each_ref().map(|bytes| CoffObject::parse("common.obj", bytes).unwrap());
        let definers = common_definers(&objects);
        assert_eq!(definers.get(a.as_slice()), Some(&(16, 1)));
        assert_eq!(definers.get(b.as_slice()), Some(&(8, 0)));
        assert_eq!(definers.get(c.as_slice()), None);
    }
}
