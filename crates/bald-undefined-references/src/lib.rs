//! Where a place in an object file is, as GNU ld and ld.lld write it in
//! their diagnostics: its source line, function or section, and object.
use bald_input_types::{FileRef, GlobalId, ObjectFile};
use rustc_hash::{FxHashMap, FxHashSet};

pub mod lines;
pub mod refused;
mod symbols;

/// Where an undefined symbol is referenced, as ld.lld lists it: the first
/// three (file, section, offset) sites in input order and how many in all.
#[derive(Default)]
pub struct Locations {
    pub sites: Vec<(usize, usize, u64)>,
    count: usize,
}

impl Locations {
    /// Count a (file, section, offset) reference, listing it among the first
    /// `limit`.
    pub fn push(&mut self, site: (usize, usize, u64), limit: usize) {
        if self.sites.len() < limit {
            self.sites.push(site);
        }
        self.count += 1;
    }
}

/// A place as lld writes it: the line table's file and line, else the
/// STT_FILE name (getSrcMsg), then after `indent` the object and enclosing
/// symbol, or the section and offset when none encloses it (getObjMsg).
fn lld_place(
    (files, lines): (&[FileRef<'_>], &lines::LineCache),
    site: (usize, usize, u64),
    symbol: impl Fn(&[u8]) -> String,
    indent: &str,
) -> String {
    let (file, section, offset) = site;
    let object = &files[file];
    let (archive, member) = object.source().encoded_parts();
    let name = member.unwrap_or(archive);
    let symbols = lines.symbols(files, file);
    let place = match symbols.enclosing(section, offset) {
        Some(index) => symbol(object.sym_name(&object.symbols[index])),
        None => {
            let section_name = String::from_utf8_lossy(object.section_name(&object.sections[section]));
            format!("{section_name}+0x{offset:x}")
        }
    };
    let mut text = String::new();
    if let Some(found) = lines.find(files, site) {
        text.push_str(&format!("{}:{}", found.name, found.line));
        if let Some(full) = found.full.filter(|full| *full != found.name) {
            text.push_str(&format!(" ({full}:{})", found.line));
        }
        text.push_str(indent);
    } else if let Some(source) =
        symbols.source.map(|index| object.sym_name(&object.symbols[index])).filter(|name| !name.is_empty())
    {
        text.push_str(&format!("{}{indent}", String::from_utf8_lossy(source)));
    }
    text.push_str(&format!("{name}:({place})"));
    if member.is_some() {
        text.push_str(&format!(" in archive {archive}"));
    }
    text
}

/// `>>> defined at` for symbol `index` of `files[file]`, as lld's
/// reportDuplicate has it, or `>>> defined in` its object when no section
/// holds it.
#[cold]
pub fn lld_definition(
    (files, lines): (&[FileRef<'_>], &lines::LineCache),
    (file, index): (usize, usize),
    symbol: impl Fn(&[u8]) -> String,
) -> String {
    let object = &files[file];
    match object.sym_real_section(index) {
        Some(section) => {
            let site = (file, section.index(), object.symbols[index].st_value);
            format!(">>> defined at {}", lld_place((files, lines), site, symbol, "\n>>>            "))
        }
        None => format!(">>> defined in {}", object.name),
    }
}

/// `>>> referenced by` lines for `locations`, as lld's reportUndefinedSymbol
/// writes them: each site's file and enclosing symbol (getObjMsg), or the
/// section and offset when none encloses it, then the remainder's count.
pub fn lld_references(
    files: &[FileRef<'_>],
    (locations, lines): (&Locations, &lines::LineCache),
    symbol: impl Fn(&[u8]) -> String,
) -> String {
    let mut text = String::new();
    for &site in &locations.sites {
        text.push_str("\n>>> referenced by ");
        text.push_str(&lld_place((files, lines), site, &symbol, "\n>>>               "));
    }
    if locations.count > locations.sites.len() {
        text.push_str(&format!("\n>>> referenced {} more times", locations.count - locations.sites.len()));
    }
    text
}

/// One line of GNU ld's report, as ldmain.c's undefined_symbol prints the
/// `ordinal`th reference (0-based) to `name` at `site`: up to the fifth,
/// after an `in function` line whenever the function changes from `last`,
/// and at the sixth that more follow.
pub fn gnu_reference(
    (files, lines): (&[FileRef<'_>], &lines::LineCache),
    (site, ordinal): ((usize, usize, u64), usize),
    (name, warning): (&str, bool),
    symbol: impl Fn(&[u8]) -> String,
    last: &mut Option<(usize, Vec<u8>)>,
) -> String {
    if ordinal >= 5 {
        let (place, _) = gnu_line_place((files, lines), site);
        return format!("{}:{place}: more undefined references to `{name}' follow", files[site.0].name);
    }
    let what = if warning { "warning: undefined reference" } else { "undefined reference" };
    format!("{}: {what} to `{name}'", gnu_located((files, lines), site, symbol, last))
}

/// GNU ld's place for a message about `site`: an `in function` line when
/// the function changes from `last`, then the source line or section and
/// offset (bfd's `%C`), ready for `: message`.
pub fn gnu_located(
    (files, lines): (&[FileRef<'_>], &lines::LineCache),
    site: (usize, usize, u64),
    symbol: impl Fn(&[u8]) -> String,
    last: &mut Option<(usize, Vec<u8>)>,
) -> String {
    let file = site.0;
    let object = &files[file];
    let (place, function) = gnu_line_place((files, lines), site);
    let function = function.map(|index| object.sym_name(&object.symbols[index]));
    let mut text = String::new();
    if let Some(function) = function {
        if last.as_ref().is_none_or(|(at, known)| (*at, known.as_slice()) != (file, function)) {
            text.push_str(&format!("{}: in function `{}':\n", object.name, symbol(function)));
            *last = Some((file, function.to_vec()));
        }
        text.push_str(&place);
    } else {
        // Without an enclosing function the place names its object.
        text.push_str(&format!("{}:{place}", object.name));
    }
    text
}

/// The source line of `site` and its section and offset, or without a
/// line table [`gnu_place`]; and the symbol of its function. With a line
/// table that is the function the compiler described, not a label in it.
fn gnu_line_place(
    (files, lines): (&[FileRef<'_>], &lines::LineCache),
    site: (usize, usize, u64),
) -> (String, Option<usize>) {
    let (file, section, offset) = site;
    let object = &files[file];
    let symbols = lines.symbols(files, file);
    let found = lines.find(files, site);
    let function = found.as_ref().and_then(|_| symbols.function(section, offset));
    let function = function.or_else(|| symbols.preceding(section, offset));
    let place = match found {
        Some(found) if found.line != 0 => {
            let section_name = String::from_utf8_lossy(object.section_name(&object.sections[section]));
            format!("{}:{}:({section_name}+0x{offset:x})", found.gnu, found.line)
        }
        _ => gnu_place(object, symbols.source, section, offset),
    };
    (place, function)
}

/// bfd's `%H` place without line tables: the STT_FILE name, if any, then
/// the section and offset.
fn gnu_place(object: &FileRef<'_>, source: Option<usize>, section: usize, offset: u64) -> String {
    let source = source
        .map(|index| String::from_utf8_lossy(object.sym_name(&object.symbols[index])))
        .filter(|name| !name.is_empty());
    let section_name = String::from_utf8_lossy(object.section_name(&object.sections[section]));
    let prefix = source.map_or_else(String::new, |source| format!("{source}:"));
    format!("{prefix}({section_name}+0x{offset:x})")
}

/// `error`, which starts with `object`'s name, about the relocation at
/// `offset` in `section`: with the section and offset after the name, as
/// `objdump -r` lists it (GNU ld PR 10957).
#[cold]
#[inline(never)]
fn at_relocation(object: &ObjectFile<'_>, section: usize, offset: u64, error: anyhow::Error) -> anyhow::Error {
    let text = format!("{error:#}");
    let Some(rest) = text.strip_prefix(object.name).and_then(|rest| rest.strip_prefix(": ")) else { return error };
    let name = object.sections.get(section).map_or(&b""[..], |header| object.section_name(header));
    let text = format!("{}:({}+{offset:#x}): {rest}", object.name, String::from_utf8_lossy(name));
    match bald_error::category_in(&error) {
        Some(kind) => bald_error::message(kind, text).into(),
        None => anyhow::Error::msg(text),
    }
}

/// Where the inputs refer to the `wanted` symbols, outside the sections
/// `(file, section)` that are `dropped`: the first `limit` places of each.
#[cold]
pub fn references(
    files: &[FileRef<'_>],
    file_globals: &[&mut [GlobalId]],
    wanted: &FxHashSet<GlobalId>,
    dropped: impl Fn(usize, usize) -> bool,
    limit: usize,
) -> anyhow::Result<FxHashMap<GlobalId, Locations>> {
    let mut sites = FxHashMap::<_, Locations>::default();
    for (index, file) in files.iter().enumerate() {
        for section in (0..file.sections.len()).filter(|&section| !dropped(index, section)) {
            for rela in file.relas_for(section)? {
                if let Some(at) = (rela.sym() as usize).checked_sub(file.first_global)
                    && let Some(&id) = file_globals[index].get(at)
                    && wanted.contains(&id)
                {
                    sites.entry(id).or_default().push((index, section, rela.r_offset), limit);
                }
            }
        }
    }
    Ok(sites)
}

/// Where allocated sections refer to undefined symbols with one of the
/// `names`: `(file, section, offset)` of the first `limit` places of each.
#[cold]
pub fn named(files: &[FileRef<'_>], names: &[&[u8]], limit: usize) -> Vec<Vec<(usize, usize, u64)>> {
    let places: FxHashMap<&[u8], usize> = names.iter().enumerate().map(|(at, &name)| (name, at)).collect();
    let mut sites = vec![Vec::new(); names.len()];
    for (index, file) in files.iter().enumerate() {
        // By symbol index, in order.
        let wanted: Vec<(usize, usize)> = (file.symbols.iter().enumerate().skip(file.first_global))
            .filter(|(_, symbol)| symbol.is_undef())
            .filter_map(|(at, symbol)| Some((at, *places.get(file.sym_name(symbol))?)))
            .collect();
        if wanted.is_empty() {
            continue;
        }
        for (section, header) in file.sections.iter().enumerate() {
            if header.sh_flags & bald_elf_types::SHF_ALLOC == 0 {
                continue;
            }
            let Ok(relas) = file.relas_for(section) else { continue };
            for rela in relas {
                if let Ok(at) = wanted.binary_search_by_key(&(rela.sym() as usize), |&(at, _)| at) {
                    let sites = &mut sites[wanted[at].1];
                    if sites.len() < limit {
                        sites.push((index, section, rela.r_offset));
                    }
                }
            }
        }
    }
    sites
}
