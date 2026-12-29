//! GNU ld's `.gnu.warning` and `.gnu.warning.SYM` messages, which ld.lld
//! does not deliver.
use anyhow::Result;
use bald_args_diagnostics::Diagnostics;
use bald_dynamic::SharedObject;
use bald_input_types::FileRef;
use bald_layout_placement::Placement;
use bald_layout_types::LinkWarning;
use bald_resolve_types::{Definition, Resolution};
use bald_undefined_references::lines::LineCache;
use rayon::prelude::*;
use rustc_hash::FxHashMap;

/// Report the inputs' `.gnu.warning` text, and each `.gnu.warning.SYM`
/// whose symbol another input references.
#[expect(clippy::too_many_arguments, reason = "the link's `Par` joins the inputs it already took")]
pub fn report(
    par: &bald_par::Par,
    files: &[FileRef<'_>],
    warnings: &[LinkWarning<'_>],
    resolution: &Resolution<'_>,
    entry: &[u8],
    gc: bool,
    live: Option<&[&mut [Placement]]>,
    diagnostics: &Diagnostics,
) -> Result<()> {
    for object in files.iter().filter(|o| o.name_flags.gnu_warnings()) {
        if let Some((index, _)) =
            object.sections.iter().enumerate().find(|(_, h)| object.section_name(h) == b".gnu.warning")
        {
            let text = String::from_utf8_lossy(object.section_bytes(index)?);
            diagnostics.warn(format_args!("{}: warning: {}", object.name, text.trim_end_matches('\0')));
        }
    }
    let all_warnings;
    let warnings = if gc {
        // GNU diagnostics belong to the input's warning contract even when
        // GC collects the allocated message section. No ordinary link scans
        // extra section names; the GC route first screens each string table.
        all_warnings = collect_link_warnings(files)?;
        &all_warnings
    } else {
        warnings
    };
    if warnings.is_empty() {
        return Ok(());
    }
    // `.gnu.warning.SYM`: report a warning only when some other input
    // references the symbol, not merely because its defining object exists.
    let references = References::of(par, files, warnings.iter().map(|warning| warning.symbol), live);
    let lines = references.lines();
    for warning in warnings {
        let symbol = warning.symbol;
        let (referenced, site) = references.to(symbol);
        let referenced = referenced
            || symbol == entry
            || resolution
                .lookup(symbol)
                .is_some_and(|global| global.strong_reference() == Some(bald_resolve_types::StrongReference::Forced));
        if referenced {
            deliver(files, &lines, site, warning.text, diagnostics);
        }
    }
    Ok(())
}

/// Print a warning's text at the first reference in input order, where GNU ld
/// names it as for an undefined reference; one only `-u` or the entry makes
/// has none.
fn deliver(files: &[FileRef<'_>], lines: &LineCache, site: Option<Site>, text: &[u8], diagnostics: &Diagnostics) {
    let text = String::from_utf8_lossy(text);
    let text = text.trim_end_matches('\0');
    match site {
        Some(site) => {
            let symbol = |name: &[u8]| diagnostics.symbol(name).into_owned();
            let at = bald_undefined_references::gnu_located((files, lines), site, symbol, &mut None);
            diagnostics.warn(format_args!("{at}: warning: {text}"));
        }
        None => diagnostics.warn(format_args!("{text}")),
    }
}

/// A (file, section, offset) that refers to a symbol.
type Site = (usize, usize, u64);

/// The inputs' references to the symbols that carry a warning, found in one
/// pass over the undefined symbols: a libc has dozens of warnings, and a
/// link millions of symbols.
struct References<'a> {
    ids: FxHashMap<&'a [u8], usize>,
    /// Per symbol, whether an object needs it and the first relocation in
    /// input order that refers to it from a live allocated section.
    found: Vec<(bool, Option<Site>)>,
}

impl<'a> References<'a> {
    fn lines(&self) -> LineCache {
        LineCache::warnings(self.found.iter().filter_map(|&(_, site)| site))
    }

    fn of(
        par: &bald_par::Par,
        files: &[FileRef<'_>],
        symbols: impl Iterator<Item = &'a [u8]>,
        live: Option<&[&mut [Placement]]>,
    ) -> Self {
        let mut ids = FxHashMap::default();
        for symbol in symbols {
            let next = ids.len();
            ids.entry(symbol).or_insert(next);
        }
        // Most names differ from every warned one within two bytes.
        let start =
            |name: &[u8]| name.first().map_or(0, |&a| usize::from(a) << 8 | usize::from(*name.get(1).unwrap_or(&0)));
        let mut starts = vec![false; 1 << 16];
        ids.keys().for_each(|name| starts[start(name)] = true);
        let per_file: Vec<Vec<(usize, bool, Option<Site>)>> = (par.iter(files).enumerate())
            .map(|(file, object)| {
                let first = object.first_global.min(object.symbols.len());
                let mut wanted: FxHashMap<usize, (usize, bool)> = FxHashMap::default();
                for (index, candidate) in object.symbols.iter().enumerate().skip(first) {
                    if candidate.is_undef()
                        && starts[start(object.sym_name_tail(candidate))]
                        && let Some(&id) = ids.get(object.sym_name(candidate))
                    {
                        wanted.insert(index, (id, candidate.binding() != bald_elf_types::STB_WEAK));
                    }
                }
                if wanted.is_empty() {
                    return Vec::new();
                }
                references_from((file, object), &wanted, live.map(|placements| &*placements[file]))
            })
            .collect();
        let mut found = vec![(false, None); ids.len()];
        for (id, needed, site) in per_file.into_iter().flatten() {
            found[id].0 |= needed;
            found[id].1 = found[id].1.or(site);
        }
        Self { ids, found }
    }

    fn to(&self, symbol: &[u8]) -> (bool, Option<Site>) {
        self.ids.get(symbol).map_or((false, None), |&id| self.found[id])
    }
}

/// One object's references to its undefined symbols `wanted`, each with the
/// number of its name and whether it is strong. Under `--gc-sections`
/// (`placements`) one needs its name only from a section that was kept: a
/// reference only collected code made does not trigger the symbol's
/// `.gnu.warning.SYM` (GNU ld PR 31067).
fn references_from(
    (file, object): (usize, &FileRef<'_>),
    wanted: &FxHashMap<usize, (usize, bool)>,
    placements: Option<&[Placement]>,
) -> Vec<(usize, bool, Option<Site>)> {
    let mut found: FxHashMap<usize, (bool, Option<Site>)> = FxHashMap::default();
    if placements.is_none() {
        for &(id, strong) in wanted.values() {
            found.entry(id).or_default().0 |= strong;
        }
    }
    for shndx in 0..object.sections.len() {
        let kept = placements.is_none_or(|placements| placements[shndx].out_sec.output_section().is_some());
        if object.sections[shndx].sh_flags & bald_elf_types::SHF_ALLOC == 0 || !kept {
            continue;
        }
        let Ok(relas) = object.relas_for(shndx) else { continue };
        for rela in relas {
            if let Some(&(id, strong)) = wanted.get(&(rela.sym() as usize)) {
                let (needed, site) = found.entry(id).or_default();
                *needed |= strong;
                site.get_or_insert((file, shndx, rela.r_offset));
            }
        }
    }
    found.into_iter().map(|(id, (needed, site))| (id, needed, site)).collect()
}

/// The symbols whose use the input objects warn of.
pub fn warned<'link>(files: &[FileRef<'link>]) -> Result<Vec<&'link [u8]>> {
    Ok(collect_link_warnings(files)?.into_iter().map(|warning| warning.symbol).collect())
}

fn collect_link_warnings<'link>(files: &[FileRef<'link>]) -> Result<Vec<LinkWarning<'link>>> {
    let mut warnings = Vec::new();
    for object in files {
        // Parsing flags every section named `.gnu.warning*`; most objects
        // have none, so their string tables need no search.
        if !object.name_flags.gnu_warnings() || memchr::memmem::find(object.shstrtab, b".gnu.warning.").is_none() {
            continue;
        }
        for (index, header) in object.sections.iter().enumerate() {
            if !bald_layout_bin_names::name_irrelevant_type(header.sh_type)
                && let Some(symbol) = object.section_name(header).strip_prefix(b".gnu.warning.")
            {
                warnings.push(LinkWarning { symbol, text: object.section_bytes(index)? });
            }
        }
    }
    Ok(warnings)
}

/// Report each shared library's `.gnu.warning.SYM` whose definition of SYM the
/// link's inputs reference.
pub fn report_dso(
    par: &bald_par::Par,
    (files, dsos): (&[FileRef<'_>], &[SharedObject<'_>]),
    resolution: &Resolution<'_>,
    live: Option<&[&mut [Placement]]>,
    diagnostics: &Diagnostics,
) {
    let mut warnings = Vec::new();
    for (index, dso) in dsos.iter().enumerate() {
        for &(symbol, text) in dso.link_warnings() {
            let Some(global) = resolution.lookup(symbol) else {
                continue;
            };
            // A weak reference does not trigger GNU's warning. Neither does
            // a warning in a library whose definition lost to another input.
            if global.strong_reference().is_some()
                && matches!(global.def, Definition::Dynamic { source, .. }
                    if source.dso().is_some_and(|id| id.index() == index))
            {
                warnings.push((symbol, text));
            }
        }
    }
    if warnings.is_empty() {
        return;
    }
    let references = References::of(par, files, warnings.iter().map(|&(symbol, _)| symbol), live);
    let lines = references.lines();
    for (symbol, text) in warnings {
        deliver(files, &lines, references.to(symbol).1, text, diagnostics);
    }
}
