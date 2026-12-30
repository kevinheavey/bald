use anyhow::{Result, bail};
use bstr::{BString, ByteSlice};
use rayon::prelude::*;
use rustc_hash::FxHashMap;

use bald_coff::CoffObject;
use bald_coff_archive::ShortImport;
use bald_coff_types::{IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_WEAK_EXTERNAL};
use bald_pe_export as export;
use bald_pe_export_merge::automatic::{add_automatic, only_objects};
use bald_pe_export_merge::kill_at::{cut, cut_merged, cut_requests};
use bald_pe_export_merge::{assign_ordinals, merge_gnu_requests, merge_requests, table_entries};
use bald_pe_export_request::{AssignedExport, ExportNumbering, ExportRequest, collect_exports};
use bald_pe_names::prefixes::Prefixes;
use bald_pe_placements::Placements;
use bald_pe_write_plan::Placement;

use bald_pe_write_types::{
    StdcallExports, find_mangle_by, find_mangle_bytes, kill_at_bytes as kill_at, lld_decorated, msvc_decorated,
    undecorate_export_bytes as undecorate_export,
};

#[derive(Clone, Copy)]
pub struct ExportOptions<'a> {
    pub requests: &'a [bald_pe_export_request::ExportRequest],
    pub all_symbols: bool,
    pub filter: bald_pe_auto_export::filter::AutoExportFilter<'a>,
    pub dll_name: &'a [u8],
    pub image_base: u64,
    pub stdcall: bald_pe_write_types::StdcallExports,
}

pub struct ExportPlan {
    pub requests: Vec<AssignedExport>,
    pub edata: Option<export::Edata>,
    /// Conflicting duplicate export specifications that were ignored.
    pub warnings: Vec<bald_pe_warning::Warning>,
    /// lld-link: each (name, target) of a request for another target that
    /// merging ignored. lld-link takes every export's target as a reference
    /// before it merges them, so this target must resolve too.
    pub dropped: Vec<(BString, BString)>,
}

/// The export requests in order, directives first, each target decorated
/// as it names a symbol of `objects` or of `imports` (an import's thunk or
/// `__imp_` slot).
pub fn collect(
    objects: &[CoffObject<'_>],
    imports: &[ShortImport],
    opts: ExportOptions<'_>,
    i386: bool,
) -> Result<Vec<ExportRequest>> {
    let mut requests = if opts.filter.lld {
        collect_exports(objects, opts.requests)?
    } else {
        let mut requests = Vec::new();
        for object in objects {
            requests.extend(bald_pe_gnu_directives::exports(object)?);
        }
        requests.extend_from_slice(opts.requests);
        requests
    };
    if !opts.stdcall.msvc {
        gnu_forwarders(&mut requests, objects, i386);
    }
    // GNU ld numbers a NONAME export without an ordinal; lld-link refuses it.
    if opts.stdcall.msvc
        && let Some(request) = requests.iter().find(|r| r.numbering == ExportNumbering::GnuAutoNoname)
    {
        bail!("export `{}`: a NONAME export requires an explicit ordinal", request.name);
    }
    if i386 {
        // Directives come first. lld-link takes MSVC's as symbols and
        // exports their undecorated names; the rest, and MinGW's, name C
        // symbols.
        let directives = requests.len() - opts.requests.len();
        let msvc = if opts.stdcall.msvc && !opts.stdcall.mingw { directives } else { 0 };
        for request in &mut requests[..msvc] {
            // Its import library names the member for the name as written.
            if !request.name.starts_with(b"_") && !msvc_decorated(request.name.as_bytes()) {
                request.renames.get_or_insert_default().unprefixed = true;
            }
            request.name = undecorate_export(&request.name).into();
        }
        decorate_targets::<true>(&mut requests[msvc..], objects, imports, opts.stdcall)?;
    } else if opts.stdcall.msvc {
        let directives = requests.len() - opts.requests.len();
        decorate_targets::<false>(&mut requests[directives..], objects, imports, opts.stdcall)?;
    }
    if !i386 && !opts.stdcall.msvc {
        // Extraction already chose the fixup target; retain it for the import library.
        for object in objects.iter().filter(|object| bald_coff_types::SyntheticObject::StdcallFixup.is(&object.name)) {
            for (from, target) in bald_coff::alternate_names(std::slice::from_ref(object))? {
                if kill_at(target) == Some(from) {
                    for request in &mut requests {
                        if !request.is_forwarder() && *request.target_name() == from {
                            request.set_local_target(target.into());
                        }
                    }
                }
            }
        }
    }
    Ok(requests)
}

/// GNU ld (pe-dll.c `process_def_file_and_drectve`) exports a defined
/// symbol locally whatever its spelling, and forwards an undefined dotted
/// name (`DLL.symbol`). The parsers decide by spelling alone, as lld-link
/// does: re-decide only the dotted targets, which few links have.
fn gnu_forwarders(requests: &mut [ExportRequest], objects: &[CoffObject<'_>], i386: bool) {
    if !requests.iter().any(|request| request.target_name().contains(&b'.')) {
        return;
    }
    let defined: rustc_hash::FxHashSet<&[u8]> = objects
        .iter()
        .flat_map(|object| {
            object
                .symbols
                .iter()
                .filter(|s| {
                    s.storage_class == IMAGE_SYM_CLASS_EXTERNAL
                        && (s.section_number > 0
                            || s.section_number == bald_coff_types::IMAGE_SYM_ABSOLUTE
                            || s.common_size().is_some())
                })
                .map(|s| object.symbol_name(&s))
        })
        .collect();
    for request in requests {
        let target = request.target_name();
        if !target.contains(&b'.') {
            continue;
        }
        // GNU ld looks the C name up: i386 adds `_` unless `@` starts it.
        let is_defined = if i386 && !target.starts_with(b"@") {
            defined.contains([b"_".as_slice(), target.as_slice()].concat().as_slice())
        } else {
            defined.contains(target.as_slice())
        };
        if request.is_forwarder() {
            if is_defined {
                let target = target.clone();
                request.set_local_target(target);
            }
        } else if !is_defined && !target.starts_with(b".") && !target.ends_with(b".") {
            request.set_forwarder();
        }
    }
}

pub fn plan(
    par: &bald_par::Par,
    (objects, placements): (&[CoffObject<'_>], &[Placements]),
    commons: &FxHashMap<&[u8], u64>,
    opts: ExportOptions<'_>,
    i386: bool,
    requests: Vec<ExportRequest>,
    input_edata: bool,
) -> Result<ExportPlan> {
    let mut warnings = Vec::new();
    // An input `.edata` is the export table, as lld-link and GNU ld take it;
    // lld-link warns when it overrides explicit exports.
    if input_edata && opts.stdcall.msvc && !requests.is_empty() {
        warnings.push("literal .edata sections override exports".to_owned().into());
    }
    let directives = requests.len().saturating_sub(opts.requests.len());
    let lld_kills = opts.stdcall.kill_at && opts.stdcall.msvc && i386;
    let requests = if lld_kills { cut_requests(requests) } else { requests };
    let mut replace_directives = rustc_hash::FxHashSet::default();
    // With an input `.edata` the auto-exports still name the import
    // library's and `--output-def`'s symbols; only the table is the input's.
    if opts.all_symbols && opts.filter.lld {
        replace_directives = only_objects(&requests, directives);
    }
    // lld-link warns of exporting a deleting destructor (`??_G`, `??_E`).
    let mut destructors = rustc_hash::FxHashSet::default();
    for name in requests.iter().map(ExportRequest::target_name).filter(|_| opts.stdcall.msvc) {
        if (name.starts_with(b"??_G") || name.starts_with(b"??_E")) && destructors.insert(name) {
            let shown = bald_msvc_demangle::demangle(name).unwrap_or_else(|| name.to_string());
            warnings.push(format!("exporting the deleting destructor {shown} ({name})").into());
        }
    }
    let mut dropped = Vec::new();
    let mut requests = if opts.stdcall.msvc {
        merge_requests(requests, directives, &mut warnings, &mut dropped)?
    } else {
        let warn = opts.stdcall.warn_duplicates.then_some(&mut warnings);
        merge_gnu_requests(requests, directives, warn)?
    };
    if opts.all_symbols {
        if !opts.filter.lld && !opts.filter.libraries.is_empty() {
            add_all_symbols::<true>(
                par,
                &mut requests,
                (objects, placements),
                commons,
                (opts.filter, opts.image_base),
                (i386, lld_kills),
                (&mut replace_directives, &mut warnings),
            );
        } else {
            add_all_symbols::<false>(
                par,
                &mut requests,
                (objects, placements),
                commons,
                (opts.filter, opts.image_base),
                (i386, lld_kills),
                (&mut replace_directives, &mut warnings),
            );
        }
    }
    if !opts.stdcall.msvc && opts.stdcall.add_alias {
        add_stdcall_aliases(&mut requests, opts.stdcall.kill_at);
    }
    if !opts.stdcall.msvc && opts.stdcall.kill_at {
        requests = cut_merged(requests, true);
    }
    let mut requests = assign_ordinals(requests, !opts.stdcall.msvc)?;
    // An input .edata supplies the table, so no temporary entries are needed.
    let entries = if input_edata { Vec::new() } else { table_entries(&requests) };
    // GNU ld lists a `.def` file's `name == other` beside an export of
    // `other`; lld-link merges exports by the name the table lists.
    let edata = (!entries.is_empty() && !input_edata)
        .then(|| {
            if opts.stdcall.msvc {
                export::plan_lld(&entries, opts.dll_name)
            } else {
                export::plan_with::<true>(&entries, opts.dll_name)
            }
        })
        .transpose()?;
    if opts.stdcall.kill_at && (i386 || !opts.stdcall.msvc) {
        mark_killed(&mut requests, opts.stdcall);
    }
    Ok(ExportPlan { requests, edata, warnings, dropped })
}

fn add_all_symbols<'a, const ELIGIBLE_COMDATS: bool>(
    par: &bald_par::Par,
    requests: &mut FxHashMap<BString, ExportRequest>,
    (objects, placements): (&'a [CoffObject<'_>], &[Placements]),
    commons: &FxHashMap<&[u8], u64>,
    (filter, image_base): (bald_pe_auto_export::filter::AutoExportFilter<'_>, u64),
    (i386, lld_kills): (bool, bool),
    (replace_directives, warnings): (&mut rustc_hash::FxHashSet<BString>, &mut Vec<bald_pe_warning::Warning>),
) {
    // A symbol an import library defines comes with its `__imp_` pointer: it
    // is the DLL's import, not its export. GNU --exclude-libs also needs the
    // eligible discarded COMDAT names, collected in the same traversal.
    let (imported, eligible_comdats) = if ELIGIBLE_COMDATS {
        let mut imported = rustc_hash::FxHashSet::default();
        let mut eligible = rustc_hash::FxHashSet::default();
        for (oi, object) in objects.iter().enumerate() {
            let plain = !object.name.ends_with(')');
            for symbol in object.symbols.iter() {
                if symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL || symbol.section_number <= 0 {
                    continue;
                }
                let name = object.symbol_name(&symbol);
                if let Some(name) = name.strip_prefix(b"__imp_") {
                    imported.insert(name.to_vec());
                }
                let si = symbol.section_number as usize - 1;
                if plain
                    && placements[oi].get(si).is_some_and(Placement::discarded)
                    && object.sections[si].characteristics & bald_coff_types::IMAGE_SCN_LNK_COMDAT != 0
                    && filter.allows(&object.name, name)
                {
                    // Eligibility belongs to the public name. The surviving
                    // copy below still supplies its final type and address.
                    eligible.insert(name);
                }
            }
        }
        (imported, eligible)
    } else {
        let imported = |object: &CoffObject<'_>| -> Vec<Vec<u8>> {
            (object.symbols.iter())
                .filter(|s| s.storage_class == IMAGE_SYM_CLASS_EXTERNAL && s.section_number > 0)
                .filter_map(|s| object.symbol_name(&s).strip_prefix(b"__imp_").map(<[u8]>::to_vec))
                .collect()
        };
        let imported: Vec<Vec<Vec<u8>>> = par.iter(objects).map(imported).collect();
        let imported: rustc_hash::FxHashSet<Vec<u8>> = imported.into_iter().flatten().collect();
        (imported, rustc_hash::FxHashSet::default())
    };
    // Each object's names to export, whether they are data, and the value of an absolute symbol that is no address of
    // the image.
    let exported = |(object_index, object): (usize, &'a CoffObject<'_>)| {
        let mut exported: Vec<(&'a [u8], bool, Option<u32>)> = Vec::new();
        // GNU auto-export visits input definitions, not linker assignments.
        if object_index == 0 && !filter.lld && bald_coff_types::SyntheticObject::Defsym.is(&object.name) {
            return exported;
        }
        for (index, symbol) in object.symbols.iter().enumerate() {
            let definition = if symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL {
                symbol
            } else if filter.lld
                && let Some(target) = object.lto_weak_definition(index)
            {
                target
            } else {
                continue;
            };
            let symbol_name = object.symbol_name(&symbol);
            let symbol = &definition;
            // GNU uses the symbol type; LLD uses the section permissions.
            let data = if symbol.section_number > 0 {
                let input = symbol.section_number as usize - 1;
                if placements[object_index].get(input).is_none_or(|placement| placement.dropped()) {
                    continue;
                }
                if !filter.lld {
                    !bald_coff_types::is_function_type(symbol.sym_type)
                } else {
                    object.sections.get(input).is_some_and(|section| {
                        section.characteristics
                            & (bald_coff_types::IMAGE_SCN_CNT_CODE | bald_coff_types::IMAGE_SCN_MEM_EXECUTE)
                            == 0
                    })
                }
            } else if symbol.section_number == bald_coff_types::IMAGE_SYM_ABSOLUTE && !filter.lld {
                true
            } else if symbol.common_size().is_some() && commons.contains_key(symbol_name) {
                // Only allocated commons survive overrides by strong definitions.
                true
            } else {
                continue;
            };
            if !(filter.allows(&object.name, symbol_name)
                || (ELIGIBLE_COMDATS && eligible_comdats.contains(symbol_name)))
                || imported.contains(symbol_name)
            {
                continue;
            }
            // An i386 address wraps around.
            let reachable = i386
                || symbol.section_number != bald_coff_types::IMAGE_SYM_ABSOLUTE
                || u64::from(symbol.value).checked_sub(image_base).is_some();
            exported.push((symbol_name, data, (!reachable).then_some(symbol.value)));
        }
        exported
    };
    let exported: Vec<_> = par.iter(objects).enumerate().map(exported).collect();
    // Definitions whose names `--kill-at` cuts.
    let mut whole = FxHashMap::default();
    for (object, exported) in objects.iter().zip(exported) {
        for (symbol_name, data, unreachable) in exported {
            let c_name = c_name(symbol_name, i386);
            let target = BString::from(symbol_name);
            // An ARM64EC function exports by its plain name (`#f` as `f`).
            let plain = (!data && bald_coff_types::is_arm64ec(object.header.machine))
                .then(|| bald_pe_arm64ec_names::demangled(c_name))
                .flatten();
            let name = plain.map_or_else(|| BString::from(c_name), BString::from);
            if let Some(value) = unreachable {
                // GNU ld exports a useless address. An export by name of such a symbol is an error.
                if !requests.contains_key(&name) {
                    warnings.push(
                        format!("not exporting absolute symbol `{name}`: {value:#x} is no address of the DLL").into(),
                    );
                }
                continue;
            }
            if lld_kills {
                add_automatic(&mut whole, &mut Default::default(), name, target, data);
            } else {
                add_automatic(requests, replace_directives, name, target, data);
            }
        }
    }
    for (name, request) in cut_merged(whole, false) {
        add_automatic(requests, replace_directives, name, request.target_name().clone(), request.data);
    }
}

/// An i386 symbol's C name: the symbol less the leading underscore that
/// cdecl and stdcall add (C++ and fastcall names keep theirs).
fn c_name(symbol: &[u8], i386: bool) -> &[u8] {
    match symbol.strip_prefix(b"_") {
        Some(name) if i386 && !symbol.starts_with(b"__imp_") => name,
        _ => symbol,
    }
}

/// Export requests name C functions and data (`add`, `mul@8`, as GCC's
/// `-export:` directives, `.def` files and `/EXPORT:` spell them): each
/// local target that is not defined is, on i386, its `_name` C symbol, else
/// lld-link's findMangle() of it (GNU ld's stdcall fixup in GNU mode).
fn decorate_targets<const I386: bool>(
    requests: &mut [ExportRequest],
    objects: &[CoffObject<'_>],
    imports: &[ShortImport],
    stdcall: StdcallExports,
) -> Result<()> {
    let i386 = I386;
    if requests.is_empty() {
        return Ok(());
    }
    let aliases = bald_coff::alternate_names(objects)?;
    let slots: Vec<Vec<u8>> =
        (imports.iter()).map(|import| [b"__imp_".as_slice(), import.name.as_slice()].concat()).collect();
    let defined: Vec<&[u8]> = objects
        .iter()
        .flat_map(|object| {
            object
                .symbols
                .iter()
                .filter(|s| {
                    (s.storage_class == IMAGE_SYM_CLASS_EXTERNAL
                        && (s.section_number > 0
                            || s.section_number == bald_coff_types::IMAGE_SYM_ABSOLUTE
                            || s.common_size().is_some()))
                        || s.storage_class == IMAGE_SYM_CLASS_WEAK_EXTERNAL
                })
                .map(|s| object.symbol_name(&s))
        })
        .chain(aliases.iter().map(|&(from, _)| from))
        .chain(imports.iter().map(|import| import.name.as_bytes()))
        .chain(slots.iter().map(|s| s.as_slice()))
        .collect();
    let exact: rustc_hash::FxHashSet<&[u8]> = defined.iter().copied().collect();
    // GNU ld exports a defined alias as its target.
    let targets: FxHashMap<&[u8], &[u8]> =
        if stdcall.msvc { FxHashMap::default() } else { aliases.iter().copied().collect() };
    let mut decorated = None;
    for request in requests {
        // On i386 only a decorated name names its symbol as written:
        // lld-link's (an `@` or a leading `?`), or GNU ld's fastcall
        // `@name@N`. Any other gets the C `_`, even where a symbol of its
        // own spelling is defined (`_foo` is `__foo`).
        let as_written = !i386
            || if stdcall.msvc {
                lld_decorated(request.target_name().as_bytes(), stdcall.mingw)
            } else {
                request.target_name().starts_with(b"@")
            };
        if request.is_forwarder() || (as_written && exact.contains(request.target_name().as_bytes())) {
            continue;
        }
        // lld-link looks a decorated name up as it is, and finds no other.
        if i386 && stdcall.msvc && as_written {
            continue;
        }
        let symbol = if i386 && !as_written {
            BString::from(bstr::concat([b"_".as_slice(), request.target_name().as_slice()]))
        } else {
            request.target_name().clone()
        };
        if exact.contains(symbol.as_bytes()) {
            if let Some(target) = targets.get(symbol.as_bytes())
                && find_mangle_bytes(&symbol, i386, true, std::iter::once(*target)).is_some()
            {
                request.renames.get_or_insert_default().mangled_from = Some(symbol);
                request.set_local_target(BString::from(*target));
                continue;
            }
            request.set_local_target(symbol);
            continue;
        }
        let mangled = (stdcall.msvc || stdcall.fixup)
            .then(|| {
                let decorated = decorated
                    .get_or_insert_with(|| Prefixes::new((0..defined.len()).filter(|&at| defined[at].contains(&b'@'))));
                find_mangle_by(&symbol, i386, !stdcall.msvc, |prefix| decorated.first(prefix, |at| defined[at]))
                    .or_else(|| stdcall.msvc.then(|| decorated.undecorated(&symbol, i386, |at| defined[at]))?)
            })
            .flatten();
        if let Some(mangled) = mangled {
            request.set_local_target(BString::from(defined[mangled]));
            request.renames.get_or_insert_default().mangled_from = Some(symbol);
        } else if i386 {
            // Undefined, or a symbol only the image defines (`___ImageBase`).
            request.set_local_target(symbol);
        }
    }
    Ok(())
}

/// Export each `name@N` (or fastcall `@name@N`) as `name` too, as GNU ld's `--add-stdcall-alias` does: an export
/// without the flags and the number of the decorated one. With `kill_at`, a name that is left of the decorated one
/// needs no alias. Like GNU ld's `process_def_file_and_drectve`, C++ (`?`-mangled) names keep their `@`s.
fn add_stdcall_aliases(requests: &mut FxHashMap<BString, ExportRequest>, kill_at: bool) {
    let mut aliases: Vec<_> = requests
        .values()
        .filter_map(|request| {
            let name = cut(&request.name, false);
            if *name == *request.name || (kill_at && name == cut(&request.name, true)) {
                return None;
            }
            let mut alias = request.clone();
            alias.name = BString::from(name);
            alias.numbering = ExportNumbering::Auto;
            alias.renames = None;
            alias.private = false;
            alias.data = false;
            alias.constant = false;
            Some(alias)
        })
        .collect();
    // Two functions can share an alias.
    aliases.sort_unstable_by(|left, right| left.target_name().cmp(right.target_name()));
    for alias in aliases {
        requests.entry(alias.name.clone()).or_insert(alias);
    }
}

/// Note for the import library which exports have a target whose name `--kill-at` cuts.
fn mark_killed(requests: &mut [AssignedExport], stdcall: StdcallExports) {
    for request in requests {
        let target = request.target_name();
        if !request.is_forwarder()
            && *cut(target, !stdcall.msvc) != **target
            && (stdcall.msvc || request.renames.as_ref().is_none_or(|r| r.mangled_from.is_none()))
        {
            request.renames.get_or_insert_default().killed = true;
        }
    }
}

#[cfg(test)]
mod tests;
