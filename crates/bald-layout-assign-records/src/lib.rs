//! The `.symtab` records of an image's globals, adjusted after they are
//! built: kept by `--retain-symbols-file`, typed and placed as script
//! assignments, defined at the copies a large COPY table placed, sized 0
//! for `--defsym` aliases and localized by a version script.

pub mod order;

use bald_elf_abi::Sym;
use bald_elf_types::{SHN_ABS, SHN_UNDEF, STB_GLOBAL, STB_LOCAL, STB_WEAK, STT_FUNC, STT_GNU_IFUNC, STT_TLS};
use bald_got_key::GotTarget;
use bald_input_storage::LinkStorage;
use bald_input_types::GlobalId;
use bald_layout_assign_values::{GlobalRecords, GlobalResolveContext};
use bald_layout_placement::symbol_section;
use bald_layout_types::{CopyRelocation, SymChunk};
use bald_resolve_types::{Definition, Resolution, ScriptSection};
use rustc_hash::FxHashSet;

fn record_mut<'r>(records: &'r mut GlobalRecords<'_>, global: GlobalId) -> Option<&'r mut Sym> {
    match records {
        GlobalRecords::General(records) => {
            records.get_mut(global.index()).and_then(Option::as_mut).map(|record| &mut record.symbol)
        }
        GlobalRecords::Fast(records) => {
            records.get_mut(global.index()).and_then(Option::as_mut).map(|record| &mut record.symbol)
        }
    }
}

#[inline]
fn filter_slice<T>(records: &mut [Option<T>], keep: impl Fn(usize, &T) -> bool) {
    for (index, record) in records.iter_mut().enumerate() {
        if record.as_ref().is_some_and(|record| !keep(index, record)) {
            *record = None;
        }
    }
}

pub fn filter_global_records(records: &mut GlobalRecords<'_>, retain: &FxHashSet<&[u8]>, needed: &[bool]) {
    // Undefined ones too: the file lists the imports .symtab keeps, as in
    // lld and Mold.
    match records {
        GlobalRecords::General(records) => filter_slice(records, |index, record| {
            retain.contains(record.name) || needed.get(index).copied().unwrap_or(false)
        }),
        GlobalRecords::Fast(records) => filter_slice(records, |index, record| {
            retain.contains(record.name) || needed.get(index).copied().unwrap_or(false)
        }),
    }
}

/// Give the `.symtab` records of script assignments outside SECTIONS the
/// type and section the reference linker gives them (see
/// `Resolution::script_symbols`); .dynsym reads the same table.
fn script_symbol_records(
    records: &mut GlobalRecords<'_>,
    resolution: &Resolution<'_>,
    context: &GlobalResolveContext<'_, '_>,
) {
    for symbol in &resolution.script_symbols {
        // A zero-sized target can share its address with another section's
        // end. Borrow its actual record's owner before numeric fallback.
        let relative_section = match symbol.section {
            ScriptSection::RelativeTo(global) => record_mut(records, global)
                .filter(|record| record.st_shndx != SHN_UNDEF)
                .map(|record| (record.st_shndx, record.st_name)),
            ScriptSection::Evaluated | ScriptSection::Absolute => None,
        };
        let record = record_mut(records, symbol.global);
        let Some(record) = record.filter(|record| record.st_shndx != SHN_UNDEF) else {
            continue;
        };
        let resolver = (symbol.sym_type == STT_GNU_IFUNC)
            .then(|| context.script_ifunc_resolver(resolution.globals[symbol.global.index()].name()))
            .flatten();
        if let Some(value) = resolver {
            record.st_value = value;
            if let Some(section) = context.section_of_value(value) {
                (record.st_shndx, record.st_name) = symbol_section(section);
            }
        }
        let sym_type = if symbol.sym_type == STT_GNU_IFUNC
            && resolver.is_none()
            && context.layout().synthetic.iplt.slots.contains_key(&GotTarget::global(symbol.global))
        {
            STT_FUNC
        } else {
            symbol.sym_type
        };
        record.st_info = (record.st_info & 0xf0) | sym_type;
        if symbol.sym_type == STT_GNU_IFUNC && sym_type == STT_FUNC {
            if let Some(shndx) = context.section_of_value(record.st_value) {
                (record.st_shndx, record.st_name) = symbol_section(shndx);
            }
            continue;
        }
        // A thread-local's value is its offset in the TLS segment, as for
        // the thread-local it names.
        if symbol.sym_type == STT_TLS {
            record.st_value = record.st_value.wrapping_sub(context.tls_vaddr());
        }
        match symbol.section {
            ScriptSection::Evaluated => {}
            // `st_name` carries the extended section index until the
            // records are written (see `symbol_section`).
            ScriptSection::Absolute => (record.st_shndx, record.st_name) = (SHN_ABS, 0),
            ScriptSection::RelativeTo(global) => {
                // The evaluated record already names the TLS output. Its base's
                // numeric value is a TLS offset, outside the VMA interval index.
                if resolution.globals[global.index()].tls != 0 {
                    continue;
                }
                if let Some(section) = relative_section {
                    (record.st_shndx, record.st_name) = section;
                } else {
                    let value = resolution.values.get(global).resolved_value();
                    if let Some(shndx) = context.section_of_value(value) {
                        (record.st_shndx, record.st_name) = symbol_section(shndx);
                    }
                }
            }
        }
    }
}

/// Define in `.symtab` the imports a large COPY table placed, which the
/// resolver left undefined (see `assign_bulk_copies`), as their copies are
/// in `.dynsym`.
pub fn bulk_copy_records(
    records: &mut GlobalRecords<'_>,
    resolution: &Resolution<'_>,
    context: &GlobalResolveContext<'_, '_>,
    copies: &[CopyRelocation],
) {
    let Some(dynamic) = &context.layout().dyn_info else {
        return;
    };
    let outsecs = &context.layout().sections.outsecs;
    for copy in copies.iter().rev() {
        let Definition::Dynamic { size, .. } = resolution.globals[copy.global.index()].def else {
            continue;
        };
        if dynamic.plt_addr(outsecs, copy.global).is_some() {
            continue;
        }
        let record = record_mut(records, copy.global);
        if let Some(record) = record
            && let Some(shndx) = context.section_of_value(copy.address)
        {
            (record.st_shndx, record.st_name) = symbol_section(shndx);
            record.st_value = copy.address;
            if !dynamic.metadata.lld {
                record.st_info = (record.st_info & 15) | (if copy.weak { STB_WEAK } else { STB_GLOBAL } << 4);
            }
            record.st_size = dynamic.metadata.dynsym_undef_overrides.get(&copy.global).map_or(size, |&(_, size)| size);
        }
    }
}

/// A `--defsym` alias is a GLOBAL symbol of size 0 in `.symtab`, as in
/// ld.bfd and lld, even when its target is weak or GNU-unique. Version-script
/// localization is applied afterward. GNU preserves displaced DSO metadata.
pub fn alias_records(records: &mut GlobalRecords<'_>, resolution: &Resolution<'_>, lld: bool) {
    for alias in &resolution.defsym_aliases {
        let symbol = record_mut(records, *alias);
        if let Some(symbol) = symbol {
            symbol.st_size = 0;
            symbol.st_info = (STB_GLOBAL << 4) | (symbol.st_info & 0xf);
        }
        // The alias borrows its target's definition, but its size is fixed.
        // Recording that origin would redirect the target's size repairs here.
        if let GlobalRecords::General(records) = records
            && let Some(Some(record)) = records.get_mut(alias.index())
        {
            record.origin = None;
        }
    }
    if !lld {
        for (&id, definition) in &resolution.original_script_defs {
            if let bald_resolve_types::Definition::Dynamic { sym_type, size, .. } = *definition
                && let Some(symbol) = record_mut(records, id)
            {
                symbol.st_size = size;
                // `foo = 1` keeps the library's type, `foo = f` takes `f`'s.
                if symbol.st_info & 0xf == bald_elf_types::STT_NOTYPE {
                    symbol.st_info |= sym_type;
                }
            }
        }
    }
}

/// Mark the definitions the version script localizes `STB_LOCAL`.
fn localize_script_records(
    par: &bald_par::Par,
    records: &mut GlobalRecords<'_>,
    files: &[bald_input_types::FileRef<'_>],
    resolution: &bald_resolve_types::Resolution<'_>,
    script: &bald_version_script::VersionScript,
    (cached_classes_current, hidden_local): (bool, bool),
) {
    use rayon::prelude::*;
    {
        let globals = &resolution.globals;
        // Only the original spelling can supply a key to the global memo.
        enum Spelling<'a> {
            Indexed(usize),
            Rewritten(&'a [u8]),
        }
        impl<'a> Spelling<'a> {
            #[inline]
            fn for_record(globals: &[bald_resolve_types::Global<'_>], index: usize, name: &'a [u8]) -> Self {
                if std::ptr::eq(name, globals[index].name()) { Self::Indexed(index) } else { Self::Rewritten(name) }
            }
        }
        // Parse classified each defined global by its name; a definition in an
        // object without versioned names is spelled exactly as its global.
        let classify = |index: usize, name: &[u8]| match bald_version_codes::class(
            cached_classes_current,
            files,
            resolution,
            index,
            name,
        ) {
            Some(class) => {
                debug_assert_eq!(class, script.classify_global::<false>(globals, index));
                class
            }
            // LLD can strip @@VERSION from a .symtab record. That spelling
            // has its own classification, independent of the global's memo.
            None => match Spelling::for_record(globals, index, name) {
                Spelling::Indexed(index) => script.classify_global::<false>(globals, index),
                Spelling::Rewritten(name) => script.classify(name),
            },
        };
        let localize = |index: usize, symbol: &mut Sym, name: &[u8]| {
            // Compaction already makes every hidden or internal record local
            // when `hidden_local` holds, so classifying its name is wasted.
            if hidden_local && matches!(symbol.st_other & 3, 1 | 2) {
                return;
            }
            if !symbol.is_undef()
                && !resolution
                    .inherited_version_nodes
                    .as_ref()
                    .is_some_and(|nodes| nodes.nodes.binary_search(&GlobalId::from_usize_unchecked(index)).is_ok())
                && !matches!(globals[index].def, Definition::Absolute { version_name: true, .. })
                && classify(index, name).is_none()
            {
                symbol.st_info = (STB_LOCAL << 4) | (symbol.st_info & 0xf);
            }
        };
        match records {
            GlobalRecords::General(records) => (par.iter_mut(records).enumerate()).for_each(|(index, record)| {
                if let Some(record) = record {
                    localize(index, &mut record.symbol, record.name);
                }
            }),
            GlobalRecords::Fast(records) => (par.iter_mut(records).enumerate()).for_each(|(index, record)| {
                if let Some(record) = record {
                    localize(index, &mut record.symbol, record.name);
                }
            }),
        }
    };
}

/// LLD's canonical IFUNC is a function symbol naming its IPLT stub.
fn canonical_ifunc_records(
    records: &mut GlobalRecords<'_>,
    resolution: &Resolution<'_>,
    context: &GlobalResolveContext<'_, '_>,
) {
    let dynamic = context.layout().dyn_info.as_ref().filter(|info| {
        !info.metadata.lld && !info.metadata.shared && info.layout.dt_flags_1 & bald_elf_types::DF_1_PIE == 0
    });
    let canonical = dynamic.into_iter().flat_map(|info| info.metadata.dynsyms.iter().copied().map(GotTarget::global));
    for target in context.layout().synthetic.iplt.canonical.iter().copied().filter(|_| context.lld()).chain(canonical) {
        if let GotTarget::Global(global) = target
            && let Some(record) = record_mut(records, global)
            && (record.sym_type() == STT_GNU_IFUNC || (context.lld() && record.sym_type() == STT_FUNC))
        {
            let value = resolution.values.get(global).resolved_value();
            if !context.layout().synthetic.iplt.canonical.contains(&target) && value == record.st_value {
                continue;
            }
            record.st_info = (record.st_info & 0xf0) | STT_FUNC;
            record.st_size = 0;
            record.st_value = value;
            if let Some(section) = context.section_of_value(record.st_value) {
                (record.st_shndx, record.st_name) = symbol_section(section);
            }
        }
    }
}

/// GNU keeps hidden definitions global unless dynamic exports localize them.
#[inline]
pub fn symtab_local(symbol: &Sym, name: &[u8], lld: bool, localize_hidden: bool) -> bool {
    if !lld && !localize_hidden && symbol.binding() != STB_LOCAL && name != b"_GLOBAL_OFFSET_TABLE_" {
        false
    } else {
        bald_layout_symbol_range::is_local_record(symbol, name)
    }
}

/// BFD clears ELF visibility when a definition is made local.
#[inline]
pub fn symtab_visibility<const LLD: bool>(mut symbol: Sym, local: bool) -> Sym {
    if !LLD && local {
        symbol.st_other &= !3;
    }
    symbol
}

/// Preserve a synthetic literal name; ask its identity only after finding `@`.
#[inline]
pub fn symtab_record_unless(
    mut symbol: Sym,
    name: &[u8],
    local: bool,
    lld: bool,
    keep_name: impl FnOnce() -> bool,
) -> (Sym, &[u8]) {
    if local {
        symbol.st_info = (STB_LOCAL << 4) | (symbol.st_info & 0xf);
    }
    // LLD truncates every versioned name, an import's included. A definition
    // of a non-default version keeps its `@VERSION`: truncated, it would be
    // a second global of the default version's name (LLD #120192), and GNU
    // ld spells it so too.
    let name = if lld
        && let Some(at) = bald_byte_search::find(b'@', name)
        && (symbol.st_shndx == SHN_UNDEF || name.get(at + 1) == Some(&b'@'))
        && !keep_name()
    {
        &name[..at]
    } else {
        name
    };
    (symbol, name)
}

/// GNU static symbol tables spell imported definitions with their bound version.
pub fn imported_version_names<'link>(
    records: &mut GlobalRecords<'link>,
    dynamic: &bald_layout_types::DynInfo,
    storage: &'link bald_input_storage::LinkStorage,
) {
    let metadata = &dynamic.metadata;
    if metadata.lld || metadata.verneeds.is_empty() {
        return;
    }
    match records {
        GlobalRecords::General(records) => version_names_for(records, metadata, storage, |record| &mut record.name),
        GlobalRecords::Fast(records) => version_names_for(records, metadata, storage, |record| &mut record.name),
    }
}

fn version_names_for<'link, T>(
    records: &mut [Option<T>],
    metadata: &bald_layout_types::DynamicMetadata,
    storage: &'link bald_input_storage::LinkStorage,
    mut record_name: impl for<'r> FnMut(&'r mut T) -> &'r mut &'link [u8],
) {
    if records.is_empty() {
        return;
    }
    // Version builders assign dense indices; resizing also covers sparse
    // indices without a separate maximum-index walk on the common path.
    let count = metadata.verdefs.len() + metadata.verneeds.iter().map(|need| need.auxes.len()).sum::<usize>() + 2;
    let mut versions = vec![None; count];
    for auxiliary in metadata.verneeds.iter().flat_map(|need| &need.auxes) {
        let tail = &metadata.dynstr[auxiliary.name.index()..];
        let size = spelling_delimiter::<0>(tail).unwrap_or(tail.len());
        let index = usize::from(auxiliary.index);
        if index >= versions.len() {
            versions.resize(index + 1, None);
        }
        versions[index] = Some(&tail[..size]);
    }
    storage.with_arena(|arena| {
        // Fill bounded chunks without a preliminary symbol/version walk.
        // Skewed version lengths cannot inflate an upper-bound reservation.
        let mut remaining = arena.alloc(4096);
        // The other names of copied data are among the symbols, not in `dynsyms`.
        let mut aliases = metadata.copy_aliases.iter().map(|alias| alias.index.index()).peekable();
        let versym = metadata.versym.iter().enumerate().skip(1);
        let versym = versym.filter(|&(index, _)| aliases.next_if_eq(&index).is_none());
        for (global, (_, &version)) in metadata.dynsyms.iter().zip(versym) {
            let version = version & 0x7fff;
            let Some(Some(version)) = versions.get(usize::from(version)) else {
                continue;
            };
            let name = records.get_mut(global.index()).and_then(Option::as_mut).map(&mut record_name);
            let Some(name) = name.filter(|name| spelling_delimiter::<b'@'>(name).is_none()) else {
                continue;
            };
            let length = name
                .len()
                .checked_add(1)
                .and_then(|length| length.checked_add(version.len()))
                .expect("symbol spelling exceeds address space");
            if remaining.len() < length {
                remaining = arena.alloc(length.max(4096));
            }
            let (bytes, rest) = remaining.split_at_mut(length);
            remaining = rest;
            *name = {
                let mut tail = &mut bytes[..];
                copy_spelling(&mut tail, name);
                *tail.split_off_first_mut().expect("symbol version has a separator") = b'@';
                // This last write must consume the entire reservation.
                let suffix = *version;
                let suffix_len = suffix.len();
                assert_eq!(tail.len(), suffix_len);
                copy_spelling(&mut tail, suffix);
                &*bytes
            };
        }
    });
}

// Identifiers usually end within eight bytes; avoid dispatching a tiny search.
#[inline]
fn spelling_delimiter<const NEEDLE: u8>(bytes: &[u8]) -> Option<usize> {
    let prefix = bytes.len().min(8);
    bytes[..prefix]
        .iter()
        .position(|&byte| byte == NEEDLE)
        .or_else(|| bald_byte_search::find(NEEDLE, &bytes[prefix..]).map(|at| prefix + at))
}

// Tiny symbol/version identifiers need no out-of-line dynamic-length memcpy.
// Consume only the prefix of the reservation occupied by this identifier.
#[inline]
fn copy_spelling(tail: &mut &mut [u8], source: &[u8]) {
    let length = source.len();
    let destination = tail.split_off_mut(..length).expect("symbol spelling exceeds its reservation");
    match length {
        0 => {}
        1 => destination[0] = source[0],
        2 => destination.copy_from_slice(source),
        3 => {
            destination[..2].copy_from_slice(&source[..2]);
            destination[2] = source[2];
        }
        4 => destination.copy_from_slice(source),
        5..=8 => {
            destination[..4].copy_from_slice(&source[..4]);
            destination[length - 4..].copy_from_slice(&source[length - 4..]);
        }
        _ => destination.copy_from_slice(source),
    }
}

/// Finalize the symbol records while assignment still owns the prepared layout.
pub fn finish_records<'link>(
    records: &mut GlobalRecords<'link>,
    resolution: &Resolution<'link>,
    context: &GlobalResolveContext<'_, 'link>,
) {
    if !resolution.script_symbols.is_empty() {
        script_symbol_records(records, resolution, context);
    }
    if !context.lld()
        && let Some(dynamic) = &context.layout().dyn_info
    {
        for (&id, &(kind, size)) in &dynamic.metadata.dynsym_undef_overrides {
            if matches!(resolution.globals[id.index()].def, Definition::Section(_))
                && let Some(record) = record_mut(records, id)
            {
                record.st_info = (record.st_info & 0xf0) | kind as u8;
                if record.st_size == 0 {
                    record.st_size = size;
                }
            }
        }
    }
    if !context.layout().synthetic.iplt.keys.is_empty() {
        canonical_ifunc_records(records, resolution, context);
    }
}

/// Metadata anchors exist even without a reference in an input object.
pub fn metadata_locals(
    context: &GlobalResolveContext<'_, '_>,
    resolution: &Resolution<'_>,
    indices: &[u32],
    want_got: bool,
) -> Vec<(Sym, &'static [u8])> {
    let layout = context.layout();
    let dynamic = layout.dyn_info.as_ref().map(|d| d.layout.dynamic_sec);
    let got = want_got
        .then(|| {
            layout.synthetic.got_sec.or_else(|| {
                layout.dyn_info.as_ref().and_then(|d| d.layout.plt.entries().map(|p| p.got).or(d.layout.plt.reserved()))
            })
        })
        .flatten();
    let mut records = Vec::new();
    for (name, section, value) in [
        (b"_DYNAMIC".as_slice(), dynamic, dynamic.map(|s| layout.sections.outsecs[s].addr).unwrap_or(0)),
        (b"_GLOBAL_OFFSET_TABLE_".as_slice(), got, layout.synthetic.got_base),
        (
            b"__GNU_EH_FRAME_HDR".as_slice(),
            (!context.lld()).then_some(layout.synthetic.eh_hdr_sec).flatten(),
            layout.synthetic.eh_hdr_sec.map_or(0, |section| layout.sections.outsecs[section].addr),
        ),
        (
            b"_PROCEDURE_LINKAGE_TABLE_".as_slice(),
            (!context.lld() && layout.dyn_info.as_ref().is_some_and(|info| info.metadata.arch.gnu_plt_symbol()))
                .then(|| layout.dyn_info.as_ref().and_then(|info| info.layout.plt.entries().map(|p| p.code)))
                .flatten(),
            layout
                .dyn_info
                .as_ref()
                .and_then(|info| info.layout.plt.entries())
                .map_or(0, |p| layout.sections.outsecs[p.code].addr),
        ),
    ] {
        let Some(section) = section else { continue };
        if resolution.lookup(name).is_some() {
            continue;
        }
        let (shndx, extra) = symbol_section(indices[section.index()]);
        records.push((
            Sym {
                st_name: extra,
                st_info: if context.lld() || name == b"__GNU_EH_FRAME_HDR" { 0 } else { bald_elf_types::STT_OBJECT },
                st_other: if context.lld() { 2 } else { 0 },
                st_shndx: shndx,
                st_value: value,
                st_size: 0,
            },
            name,
        ));
    }
    records
}

/// Archive exclusion changes binding, while the symbol retains merged visibility.
pub fn localize_excluded_records(records: &mut GlobalRecords<'_>, resolution: &Resolution<'_>) {
    let Some(visibility) = &resolution.excluded_visibility else { return };
    let restore = |symbol: &mut Sym, visibility| {
        symbol.st_info = (STB_LOCAL << 4) | (symbol.st_info & 15);
        symbol.st_other = (symbol.st_other & !3) | visibility;
    };
    match records {
        GlobalRecords::General(records) => {
            for &(id, visibility) in visibility.iter() {
                if let Some(Some(record)) = records.get_mut(id.index()) {
                    restore(&mut record.symbol, visibility);
                }
            }
        }
        GlobalRecords::Fast(records) => {
            for &(id, visibility) in visibility.iter() {
                if let Some(Some(record)) = records.get_mut(id.index()) {
                    restore(&mut record.symbol, visibility);
                }
            }
        }
    }
}

/// GNU localizes hidden definitions requested for dynamic export individually.
pub fn localize_export_records(
    par: &bald_par::Par,
    records: &mut GlobalRecords<'_>,
    files: &[bald_input_types::FileRef<'_>],
    resolution: &Resolution<'_>,
    (script, list): (Option<&bald_version_script::VersionScript>, Option<&bald_version_script::DynamicList>),
    (lld, dynamic, hidden_calls): (bool, bool, bool),
    cached_classes_current: bool,
) {
    if (lld || dynamic)
        && let Some(script) = script
    {
        // LLD symbol tables make hidden/internal records local by visibility
        // alone; only GNU hidden-call nomination reads their binding first.
        let hidden_local = lld && !hidden_calls;
        localize_script_records(par, records, files, resolution, script, (cached_classes_current, hidden_local))
    }
    if !lld
        && dynamic
        && let Some(list) = list
    {
        let localize = |symbol: &mut Sym, name: &[u8]| {
            if !symbol.is_undef()
                && matches!(symbol.st_other & 3, 1 | 2)
                && list.matches(name, matches!(symbol.sym_type(), bald_elf_types::STT_OBJECT | STT_TLS))
            {
                symbol.st_info = (STB_LOCAL << 4) | (symbol.st_info & 15);
            }
        };
        match records {
            GlobalRecords::General(records) => {
                for record in records.iter_mut().flatten() {
                    localize(&mut record.symbol, record.name);
                }
            }
            GlobalRecords::Fast(records) => {
                for record in records.iter_mut().flatten() {
                    localize(&mut record.symbol, record.name);
                }
            }
        }
    }
}

pub fn claim_veneers<'link>(
    storage: &'link LinkStorage,
    globals: &mut [(Sym, &'link [u8])],
    locals: &mut SymChunk<'link>,
    indices: &mut &'link [u32],
    emit_relocs: bool,
) {
    let veneers: rustc_hash::FxHashMap<&[u8], Sym> = locals
        .iter()
        .filter(|(sym, name)| sym.st_info & 0xf == 2 && !name.starts_with(b"$"))
        .map(|&(sym, name)| (name, sym))
        .collect();
    let mut claimed = FxHashSet::default();
    for (sym, name) in globals.iter_mut() {
        if let Some(veneer) = veneers.get(name) {
            sym.st_value = veneer.st_value;
            sym.st_shndx = veneer.st_shndx;
            sym.st_name = veneer.st_name;
            sym.st_size = veneer.st_size;
            claimed.insert(*name);
        }
    }
    if emit_relocs || claimed.is_empty() {
        return;
    }
    let keep: Vec<bool> = locals.iter().map(|(_, name)| !claimed.contains(name)).collect();
    let kept: Vec<(Sym, &'link [u8])> =
        locals.iter().zip(&keep).filter_map(|(local, &keep)| keep.then_some(*local)).collect();
    *locals = storage.retain_copy_slice(kept);
    if !indices.is_empty() {
        let kept: Vec<u32> = indices.iter().zip(&keep).filter_map(|(&index, &keep)| keep.then_some(index)).collect();
        *indices = storage.retain(kept).as_slice();
    }
}

/// Preserve the precomputed first-mention ranks when available.
#[inline]
fn ranked_mentions(par: &bald_par::Par, resolution: &Resolution<'_>) -> Vec<usize> {
    let ranks = &resolution.lld_symbol_ranks;
    if ranks.len() >= 1 << 16 {
        use rayon::prelude::*;
        use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
        // Millions of globals: invert in parallel. Each rank's last index
        // wins, as in the serial loop below: one more than it, or 0.
        let len = resolution.globals.len();
        let slots: Vec<AtomicUsize> = par.into_iter(0..len).map(|_| AtomicUsize::new(0)).collect();
        par.iter(ranks).enumerate().filter(|&(_, &rank)| rank < len).for_each(|(index, &rank)| {
            slots[rank].fetch_max(index + 1, Relaxed);
        });
        let mut ordered: Vec<usize> =
            par.into_iter(slots).map(AtomicUsize::into_inner).filter(|&at| at != 0).map(|at| at - 1).collect();
        par.extend(&mut ordered, par.iter(ranks).enumerate().filter(|&(_, &rank)| rank >= len).map(|(index, _)| index));
        return ordered;
    }
    let mut ordered = vec![usize::MAX; resolution.globals.len()];
    let mut tail = Vec::new();
    for (index, &rank) in resolution.lld_symbol_ranks.iter().enumerate() {
        if rank < ordered.len() {
            ordered[rank] = index;
        } else {
            tail.push(index);
        }
    }
    ordered.retain(|&index| index != usize::MAX);
    ordered.extend(tail);
    ordered
}

/// Make the hidden definitions a GNU PIE calls local, while records still use
/// global identities. Returns those that were local before (`fixed`: that all
/// of them would be), which a relink must know as the calls come and go.
pub fn localize_call_records(
    par: &bald_par::Par,
    records: &mut GlobalRecords<'_>,
    calls: Option<&bald_layout_types::HiddenCalls>,
    fixed: bool,
) -> Vec<GlobalId> {
    use rayon::prelude::*;
    use std::sync::atomic::{AtomicBool, Ordering};
    let Some(calls) = calls else { return Vec::new() };
    let count = match records {
        GlobalRecords::General(records) => records.len(),
        GlobalRecords::Fast(records) => records.len(),
    };
    // Many files call the same definitions, so mark them and then visit each
    // record once.
    let mut called: Vec<AtomicBool> = Vec::new();
    called.resize_with(count, AtomicBool::default);
    let mark = |&(id, _): &(GlobalId, _)| {
        if let Some(mark) = called.get(id.index())
            && !mark.load(Ordering::Relaxed)
        {
            mark.store(true, Ordering::Relaxed);
        }
    };
    par.iter(calls).for_each(|calls| calls.iter().for_each(mark));
    // Whether the record was local.
    let localize = |symbol: &mut Sym| {
        let local = symbol.binding() == STB_LOCAL;
        if !symbol.is_undef() && matches!(symbol.st_other & 3, 1 | 2) {
            symbol.st_info = (STB_LOCAL << 4) | (symbol.st_info & 15);
        }
        local
    };
    fn visit<T: Send>(
        par: &bald_par::Par,
        records: &mut [Option<T>],
        called: &[AtomicBool],
        fixed: bool,
        visit: impl Fn(&mut T) -> bool + Sync,
    ) -> Vec<GlobalId> {
        (par.iter_mut(records).zip(called).enumerate())
            .with_min_len(1 << 14)
            .filter(|(_, (_, called))| called.load(Ordering::Relaxed))
            .filter_map(|(index, (record, _))| {
                let local = record.as_mut().is_some_and(&visit);
                (fixed || local).then(|| GlobalId::from_usize_unchecked(index))
            })
            .collect()
    }
    match records {
        GlobalRecords::General(records) => visit(par, records, &called, fixed, |record| localize(&mut record.symbol)),
        GlobalRecords::Fast(records) => visit(par, records, &called, fixed, |record| localize(&mut record.symbol)),
    }
}

#[test]
fn spelling_consumes_the_identifier_and_preserves_the_tail() {
    let source: Vec<u8> = (0..=255).collect();
    for len in 0..=source.len() {
        let mut buffer = [0xcc; 257];
        let mut remaining = &mut buffer[..];
        copy_spelling(&mut remaining, &source[..len]);
        assert_eq!(remaining.len(), 257 - len);
        assert!(remaining.iter().all(|&b| b == 0xcc));
        assert_eq!(&buffer[..len], &source[..len]);
    }
}
