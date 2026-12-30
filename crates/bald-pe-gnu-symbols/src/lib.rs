//! The symbols GNU ld's PE linker script and emulation define in every
//! image: section bounds (`__data_start__`, `__bss_end__`, `__IAT_start__`,
//! the `.CRT` and `.tls` markers, ...) and header settings as absolute
//! values (`__major_os_version__`, `__dll__`, ...). `__end__` stays
//! undefined: GNU ld discards the empty section that would hold it. As in GNU
//! ld, they count instead of what a file defines. Only `--defsym` can set a
//! header value, and a script of the user's leaves the section bounds to files.
//! So does an image without the section, which GNU ld refuses to link then.

use bald_coff::CoffObject;
use bald_pe_image_layout::symbols::{ImportAddresses, Symbols};
use bald_pe_write_plan::{Def, OutSec, PeOptions};
use bald_pe_write_prepare::Prepared;
use bald_pe_write_types::OutputSectionId;
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};

/// GNU's empty IAT still has a script location when a program names it.
/// Ordinary import-free images that never name it need no extra table.
pub fn reserve(prepared: &mut Prepared<'_>, objects: &[CoffObject<'_>], opts: &PeOptions) {
    if !opts.gnu_symbols
        || prepared.idata_section.is_some()
        || !objects.iter().any(|object| {
            let mut symbols = object.without_section();
            symbols.any(|symbol| matches!(object.symbol_name(&symbol), b"__IAT_start__" | b"__IAT_end__"))
        })
    {
        return;
    }
    if prepared.out_index.contains_key(b".idata".as_slice()) {
        return;
    }
    let id = OutputSectionId::from_usize_unchecked(prepared.outsecs.len());
    prepared.outsecs.push(OutSec::unplaced(b".idata", 0xc0000040, 4, if prepared.i386 { 20 } else { 24 }, true));
    prepared.out_index.insert(b".idata", id);
    prepared.order.push(id);
}

/// Install linker-provided symbols before COFF weak aliases choose fallbacks.
pub fn define_all<'a>(
    par: &bald_par::Par,
    symbols: &mut Symbols<'a>,
    objects: &'a [CoffObject<'a>],
    prepared: &Prepared<'a>,
    addresses: &ImportAddresses,
    opts: &PeOptions,
) {
    if opts.gnu_ld {
        start_stop(symbols, objects, prepared);
    }
    if opts.gnu_symbols {
        define(symbols, objects, prepared, addresses, opts);
    } else if opts.mingw_section_names && !prepared.i386 {
        mingw_bounds(par, symbols, objects, prepared);
    }
}

/// Let `definition` count instead of any other of `name`.
fn replace<'a>(symbols: &mut Symbols<'a>, name: &'a [u8], definition: Def) {
    symbols.override_input(name);
    symbols.absolutes.remove(name);
    symbols.replace_definition(name, definition);
}

fn mingw_bounds<'a>(
    par: &bald_par::Par,
    symbols: &mut Symbols<'a>,
    objects: &'a [CoffObject<'a>],
    prepared: &Prepared<'a>,
) {
    type Range = Option<(u64, u64, OutputSectionId)>;
    let widen = |range: Range, (rva, finish, out): (u64, u64, OutputSectionId)| {
        Some(range.map_or((rva, finish, out), |(lo, hi, id)| (lo.min(rva), hi.max(finish), id)))
    };
    let data = named(prepared, b".data");
    let sections = [b".data".as_slice(), b".bss"];
    // Each object's spans of both, in parallel,
    // combined in input order: the first contribution names the section.
    let spans: Vec<[Range; 2]> = par
        .iter(objects)
        .enumerate()
        .map(|(oi, object)| {
            let mut spans = [None, None];
            for (si, header) in object.sections.iter().enumerate() {
                let name = object.section_name_at(si);
                let Some(which) = sections.iter().position(|section| {
                    name == *section || name.starts_with(section) && name.get(section.len()) == Some(&b'$')
                }) else {
                    continue;
                };
                let placement = prepared.placements[oi][si];
                if placement.dropped() {
                    continue;
                }
                let rva = prepared.outsecs[placement.out.index()].rva + placement.off;
                spans[which] = widen(spans[which], (rva, rva + u64::from(header.size_of_raw_data), placement.out));
            }
            spans
        })
        .collect();
    for (which, (section, start, end)) in [
        (b".data".as_slice(), b"__data_start__".as_slice(), b"__data_end__".as_slice()),
        (b".bss", b"__bss_start__", b"__bss_end__"),
    ]
    .into_iter()
    .enumerate()
    {
        let mut range: Range = None;
        for span in spans.iter().filter_map(|spans| spans[which]) {
            range = widen(range, span);
        }
        if section == b".bss"
            && let Some(out) = prepared.symbols.common_out
        {
            for &(offset, size) in &prepared.symbols.common_spans {
                let rva = prepared.outsecs[out.index()].rva + offset;
                range =
                    Some(range.map_or((rva, rva + size, out), |(lo, hi, id)| (lo.min(rva), hi.max(rva + size), id)));
            }
        }
        let fallback = data.map(|id| {
            let output = &prepared.outsecs[id.index()];
            let at = output.rva + if section == b".bss" { output.size } else { 0 };
            (at, at, id)
        });
        if let Some((lo, hi, out)) = range.or(fallback) {
            // LLD's own values count too, whatever a file defines.
            replace(symbols, start, Def::synthetic(lo, out));
            replace(symbols, end, Def::synthetic(hi, out));
        }
    }
}

/// The output section whose range `[start, end]` holds `rva`, first in
/// layout order.
fn section_at(prepared: &Prepared<'_>, rva: u64) -> Option<OutputSectionId> {
    prepared.order.iter().copied().find(|id| {
        let out = &prepared.outsecs[id.index()];
        out.rva <= rva && rva <= out.rva + out.size
    })
}

fn named(prepared: &Prepared<'_>, name: &[u8]) -> Option<OutputSectionId> {
    prepared.order.iter().copied().find(|id| prepared.outsecs[id.index()].name == name)
}

fn define<'a>(
    symbols: &mut Symbols<'a>,
    objects: &'a [CoffObject<'a>],
    prepared: &Prepared<'a>,
    addresses: &ImportAddresses,
    opts: &PeOptions,
) {
    let mut defined: Vec<(&'static [u8], u64, OutputSectionId)> = Vec::new();
    // Bounds of whole output sections.
    for (section, start, end) in [
        (b".data".as_slice(), b"__data_start__".as_slice(), b"__data_end__".as_slice()),
        (b".bss", b"__bss_start__", b"__bss_end__"),
        (b".tls", b"___tls_start__", b"___tls_end__"),
    ] {
        if let Some(id) = named(prepared, section) {
            let out = &prepared.outsecs[id.index()];
            defined.push((start, out.rva, id));
            defined.push((end, out.rva + out.size, id));
        }
    }
    // The import address table.
    let [_, _, iat, iat_size] = bald_pe_image_metadata::metadata::import_directories(prepared, addresses);
    if iat_size != 0
        && let Some(id) = section_at(prepared, iat)
    {
        defined.push((b"__IAT_start__", iat, id));
        defined.push((b"__IAT_end__", iat + iat_size, id));
    } else if let Some(id) = named(prepared, b".idata") {
        let section = &prepared.outsecs[id.index()];
        let at = section.rva + section.size;
        defined.push((b"__IAT_start__", at, id));
        defined.push((b"__IAT_end__", at, id));
    }
    let mut text_refs = 0u8;
    for object in objects.iter().filter(|object| object.marker_references()) {
        for symbol in object.symbols.iter() {
            if symbol.section_number == 0 {
                text_refs |= match object.symbol_name(&symbol) {
                    b"etext" => 1,
                    b"_etext" if prepared.i386 => 2,
                    _ => 0,
                };
            }
        }
    }
    if text_refs != 0
        && let Some(id) = named(prepared, b".text")
    {
        let output = &prepared.outsecs[id.index()];
        for (bit, name) in [(1, b"etext".as_slice()), (2, b"_etext")] {
            if text_refs & bit != 0 {
                defined.push((name, output.rva + output.size, id));
            }
        }
    }
    // `.CRT`'s groups in script order; an empty group's markers stand
    // where the previous group ended.
    if let Some(crt) = named(prepared, b".CRT").or_else(|| named(prepared, b".rdata")) {
        let mut at = prepared
            .out_index
            .get(b".CRT".as_slice())
            .map(|id| prepared.outsecs[id.index()].rva)
            .or_else(|| {
                prepared.symbols.dtor_list.map(|list| {
                    // GNU's constructor lists live in .text. Empty CRT
                    // bounds in .rdata must use their own section's cursor.
                    let id = if prepared.canonical(list.out) == crt { list.out } else { crt };
                    let section = &prepared.outsecs[id.index()];
                    section.rva + section.size
                })
            })
            .unwrap_or(prepared.outsecs[crt.index()].rva);
        let has_crt = prepared.out_index.contains_key(b".CRT".as_slice());
        for (group, start, end) in [
            (b".CRT$XC".as_slice(), b"___crt_xc_start__".as_slice(), Some(b"___crt_xc_end__".as_slice())),
            (b".CRT$XI", b"___crt_xi_start__", Some(b"___crt_xi_end__")),
            (b".CRT$XL", b"___crt_xl_start__", None),
            (b".CRT$XP", b"___crt_xp_start__", Some(b"___crt_xp_end__")),
            (b".CRT$XT", b"___crt_xt_start__", Some(b"___crt_xt_end__")),
            (b".CRT$XD", b"___crt_xd_start__", Some(b"___crt_xd_end__")),
        ] {
            let mut range: Option<(u64, u64)> = None;
            if has_crt {
                for (oi, object) in objects.iter().enumerate() {
                    for (si, section) in object.sections.iter().enumerate() {
                        let placement = prepared.placements[oi][si];
                        if placement.dropped() || placement.out != crt || !object.section_name_at(si).starts_with(group)
                        {
                            continue;
                        }
                        let rva = prepared.outsecs[crt.index()].rva + placement.off;
                        let size = u64::from(section.size_of_raw_data);
                        range = Some(range.map_or((rva, rva + size), |(lo, hi)| (lo.min(rva), hi.max(rva + size))));
                    }
                }
            }
            let (lo, hi) = range.unwrap_or((at, at));
            defined.push((start, lo, crt));
            if let Some(end) = end {
                defined.push((end, hi, crt));
            }
            at = hi;
        }
    }
    // The pseudo-relocation list bald built, under the script's names.
    if let (Some(start), Some(end)) = (
        symbols.definitions.get(b"__RUNTIME_PSEUDO_RELOC_LIST__").copied(),
        symbols.definitions.get(b"__RUNTIME_PSEUDO_RELOC_LIST_END__").copied(),
    ) {
        defined.push((b"__rt_psrelocs_start", start.rva, start.out));
        defined.push((b"__rt_psrelocs_end", end.rva, end.out));
        // GNU 2.44 omits this legacy alias from ordinary images. Provide it
        // for explicit consumers and Bald's incremental ownership ledger.
        // Input-owned section and absolute definitions retain precedence.
        let name = b"__rt_psrelocs_size".as_slice();
        if !symbols.definitions.contains_key(name)
            && !symbols.absolutes.contains_key(name)
            && (opts.incremental
                || prepared.forced_symbols.contains(&name)
                || objects.iter().any(|object| {
                    object.without_section().any(|symbol| symbol.value == 0 && object.symbol_name(&symbol) == name)
                }))
        {
            symbols.absolutes.insert(name, end.rva - start.rva);
        }
    }
    for (name, rva, out) in defined {
        let provided = opts.script_sections.is_some() || matches!(name, b"etext" | b"_etext");
        if !provided {
            replace(symbols, name, Def::synthetic(rva, out));
        } else if !symbols.absolutes.contains_key(name) {
            symbols.definitions.insert_if_absent(name, Def::synthetic(rva, out));
        }
    }
    let command = objects.first().filter(|object| bald_coff_types::SyntheticObject::Defsym.is(&object.name));
    let commanded =
        |name: &[u8]| command.is_some_and(|o| o.symbols.iter().any(|symbol| o.symbol_name(&symbol) == name));
    for name in bald_pe_image_base::gnu_header_names(prepared.i386).filter(|name| !commanded(name)) {
        symbols.override_input(name);
        symbols.definitions.remove(name);
        symbols.absolutes.remove(name);
    }
    // The header settings, as the emulation defines them.
    let characteristics = u64::from(opts.image.dll_characteristics)
        | if opts.image.high_entropy_va { 0x20 } else { 0 }
        | if opts.image.dynamic_base { 0x40 } else { 0 }
        | if opts.image.nx_compat { 0x100 } else { 0 }
        | if opts.guard_cf { 0x4000 } else { 0 };
    for (name, value) in [
        (b"__dll__".as_slice(), u64::from(opts.gnu_dll)),
        (b"__dll_characteristics__", characteristics),
        (b"__file_alignment__", u64::from(opts.image.file_alignment)),
        (b"__section_alignment__", prepared.sect_align),
        (b"__loader_flags__", 0),
        (b"__major_image_version__", u64::from(opts.image.version.0)),
        (b"__minor_image_version__", u64::from(opts.image.version.1)),
        (b"__major_os_version__", u64::from(opts.image.os_version.0)),
        (b"__minor_os_version__", u64::from(opts.image.os_version.1)),
        (b"__major_subsystem_version__", u64::from(opts.image.subsystem_version.0)),
        (b"__minor_subsystem_version__", u64::from(opts.image.subsystem_version.1)),
        (b"__subsystem__", u64::from(opts.image.subsystem)),
        (b"__size_of_stack_reserve__", opts.image.stack_reserve),
        (b"__size_of_stack_commit__", opts.image.stack_commit),
        (b"__size_of_heap_reserve__", opts.image.heap_reserve),
        (b"__size_of_heap_commit__", opts.image.heap_commit),
    ] {
        symbols.absolutes.entry(name).or_insert(value);
    }
}

fn start_stop<'a>(symbols: &mut Symbols<'a>, objects: &'a [CoffObject<'a>], prepared: &Prepared<'a>) {
    for object in objects.iter().filter(|object| object.marker_references()) {
        for symbol in object.symbols.iter() {
            if symbol.section_number != 0 || symbol.value != 0 {
                continue;
            }
            let name = object.symbol_name(&symbol);
            let plain = if prepared.i386 { name.strip_prefix(b"_").unwrap_or(name) } else { name };
            let (section, stop) = if let Some(s) = plain.strip_prefix(b"__start_") {
                (s, false)
            } else if let Some(s) = plain.strip_prefix(b"__stop_") {
                (s, true)
            } else {
                continue;
            };
            if section.is_empty()
                || !(section[0].is_ascii_alphabetic() || section[0] == b'_')
                || !section.iter().all(|c| c.is_ascii_alphanumeric() || *c == b'_')
            {
                continue;
            }
            if let Some(&id) = prepared.out_index.get(section) {
                if !prepared.order.contains(&id) || symbols.absolutes.contains_key(name) {
                    continue;
                }
                let out = &prepared.outsecs[id.index()];
                symbols
                    .definitions
                    .insert_if_absent(name, Def::synthetic(out.rva + if stop { out.size } else { 0 }, id));
            }
        }
    }
}
