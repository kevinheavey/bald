//! lld-link's `/LLDMAP` text link map, written from the same placements and
//! symbol addresses the image is built from.
//!
//! The format is lld's: a header line; for each output section, its line;
//! under it, one line per input section placed in it (`file:(section)`), and
//! under that, one line per regular symbol each object's symbol table names
//! there. lld lists a global once for every object whose table names it, at
//! its definition, so a referenced global appears more than once. Addresses
//! are RVAs, as lld prints them.

use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_STATIC, IMAGE_SYM_CLASS_WEAK_EXTERNAL};
use bald_msvc_demangle::Demangler;
use bald_pe_image_layout::symbols::Symbols;
use bald_pe_write_plan::NO_RVA;
use bald_pe_write_prepare::Prepared;
use bald_pe_write_types::OutputSectionId;
use rayon::prelude::*;
use rustc_hash::FxHashMap;
use std::fmt::Write as _;
use std::path::PathBuf;

/// lld gives every output section this alignment in the map.
const PAGE_SIZE: u64 = 4096;

/// x86 COFF objects decorate C names with a leading `_`.
const IMAGE_FILE_MACHINE_I386: u16 = 0x14c;

/// The input files by name, and whether each is a thin archive, whose members
/// are files of their own.
struct Inputs(FxHashMap<String, bool>);

impl Inputs {
    fn new(paths: &[PathBuf], datas: &[&[u8]]) -> Self {
        let inputs = paths.iter().zip(datas);
        Self(
            inputs
                .map(|(path, data)| (bald_input_file_name::of_path(path).into_owned(), data.starts_with(b"!<thin>\n")))
                .collect(),
        )
    }

    /// `member` of an `archive(member)` object name, and whether the archive
    /// is thin. A `/wholearchive` member is an input itself, beside its archive.
    fn member<'n>(&self, name: &'n str) -> Option<(&'n str, bool)> {
        let inner = name.strip_suffix(')')?;
        let archives = inner.match_indices('(').map(|(at, _)| at);
        archives.filter_map(|at| Some((&inner[at + 1..], *self.0.get(&name[..at])?))).next()
    }
}

/// Each object's name as lld's map shows it: archive members by their member
/// name, everything else as named on the command line. And whether the object
/// is a thin archive's member.
pub fn display_names(objects: &[CoffObject<'_>], paths: &[PathBuf], datas: &[&[u8]]) -> Vec<(String, bool)> {
    let inputs = Inputs::new(paths, datas);
    let name = |object: &CoffObject<'_>| {
        let (name, thin) = inputs.member(&object.name).unwrap_or((&object.name, false));
        (name.to_owned(), thin)
    };
    objects.iter().map(name).collect()
}

/// Each object's PDB module and object file names, as lld-link writes them:
/// an archive member's module is the member and its object the absolute
/// archive path; any other object, a thin archive's member too, is its
/// absolute path for both. A relative
/// path is made absolute under `/PDBSOURCEPATH` (`source_base`) when given.
pub fn pdb_names(
    par: &bald_par::Par,
    objects: &[CoffObject<'_>],
    (paths, datas): (&[PathBuf], &[&[u8]]),
    source_base: Option<&str>,
) -> Vec<(String, String)> {
    let inputs = Inputs::new(paths, datas);
    let absolute = |path: &str| match source_base {
        _ if matches!(
            bald_coff_types::SyntheticObject::of(path),
            Some(bald_coff_types::SyntheticObject::Defsym | bald_coff_types::SyntheticObject::CommandLine)
        ) =>
        {
            path.to_owned()
        }
        Some(base) => bald_pe_write_types::pdb_absolute_path(base, path),
        None => bald_pe_write_types::pdb_working_path(path),
    };
    // In parallel, each thread making an archive's path absolute once:
    // serially, Chromium's 44,000 objects took ~30 ms.
    par.iter(objects)
        .map_init(FxHashMap::<&str, String>::default, |archives, object| match inputs.member(&object.name) {
            Some((member, false)) => {
                let archive = &object.name[..object.name.len() - member.len() - 2];
                let path = archives.entry(archive).or_insert_with(|| absolute(archive)).clone();
                (member.to_owned(), path)
            }
            file => {
                let path = absolute(file.map_or(&object.name, |(member, _)| member));
                (path.clone(), path)
            }
        })
        .collect()
}

pub(crate) mod msvc;

/// The `/LLDMAP` (and `-Map`) text and the `/MAP` text, as `opts` asks.
pub fn maps(
    par: &bald_par::Par,
    objects: &[CoffObject<'_>],
    imports: &[bald_coff_archive::ShortImport],
    prepared: &Prepared<'_>,
    symbols: &Symbols<'_>,
    import_addresses: &bald_pe_image_layout::symbols::ImportAddresses,
    opts: &bald_pe_write_plan::PeOptions,
) -> (Option<Vec<u8>>, Option<Vec<u8>>) {
    let Some(names) = &opts.map_names else {
        return (None, None);
    };
    let lld =
        (opts.lld_map).then(|| write(par, objects, names, prepared, symbols, opts.guard_cf, !opts.no_map_demangle));
    let msvc = (opts.msvc_map).then(|| {
        let symbols = (symbols, import_addresses);
        msvc::write(objects, imports, names, prepared, symbols, opts)
    });
    (lld, msvc)
}

/// Contributions whose lines one thread renders at once.
const ROWS_PER_PART: usize = 2048;

/// One input section's contribution.
struct Row {
    position: usize,
    off: u64,
    object: usize,
    section: usize,
    size: u64,
    align: u64,
}

/// One symbol line: its contribution row, address and name.
struct Line<'a> {
    row: usize,
    rva: u64,
    name: &'a [u8],
}

/// The map text. `names` are `display_names`; `guard_cf` raises code
/// alignment as the layout did.
fn write<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    names: &[(String, bool)],
    prepared: &Prepared<'_>,
    symbols: &Symbols<'_>,
    guard_cf: bool,
    demangle_names: bool,
) -> Vec<u8> {
    let mut position = vec![usize::MAX; prepared.outsecs.len()];
    for (at, out) in prepared.order.iter().enumerate() {
        position[out.index()] = at;
    }
    let mut rows: Vec<Row> = par
        .iter(objects)
        .zip(&prepared.placements)
        .enumerate()
        .flat_map_iter(|(object, (coff, placements))| {
            let position = &position;
            placements
                .iter()
                .zip(&coff.sections)
                .enumerate()
                .filter(move |(_, (p, _))| !p.dropped() && !p.folded && position[p.out.index()] != usize::MAX)
                .map(move |(section, (p, header))| Row {
                    position: position[p.out.index()],
                    off: p.off,
                    object,
                    section,
                    size: header.contribution_size().into(),
                    align: header.contribution_alignment(guard_cf),
                })
        })
        .collect();
    par.sort_unstable_by_key(&mut rows, |r| (r.position, r.off, r.object, r.section));
    let index: FxHashMap<(usize, usize), usize> =
        rows.iter().enumerate().map(|(at, row)| ((row.object, row.section), at)).collect();
    // The row holding an input section's bytes: its own, or for a folded
    // section the representative's, which shares its placement.
    let row_of = |object: usize, section: usize| -> Option<usize> {
        let placement = prepared.placements.get(object)?.get(section)?;
        if placement.dropped() {
            return None;
        }
        if !placement.folded {
            return index.get(&(object, section)).copied();
        }
        let key = (*position.get(placement.out.index())?, placement.off);
        let start = rows.partition_point(|r| (r.position, r.off) < key);
        (start..rows.len()).take_while(|&at| (rows[at].position, rows[at].off) == key).max_by_key(|&at| rows[at].size)
    };
    let mut lines: Vec<Line<'a>> = par
        .iter(objects)
        .enumerate()
        .flat_map_iter(|(object_index, object)| {
            let mut lines = Vec::new();
            let locals = symbols.local_rvas.object(object_index, object, &prepared.placements[object_index]);
            let mut at = 0;
            while let Some(symbol) = object.symbols.get(at) {
                let index = at;
                at += 1 + usize::from(symbol.aux_count);
                let class = symbol.storage_class;
                if matches!(class, IMAGE_SYM_CLASS_EXTERNAL | IMAGE_SYM_CLASS_WEAK_EXTERNAL) {
                    // The global the name resolved to, wherever it is defined,
                    // when an input section defines it under this name.
                    let name = object.symbol_name(&symbol);
                    let Some(definition) = symbols.definitions.get(name) else {
                        continue;
                    };
                    let Some((definer, defining)) = definition.source() else {
                        continue;
                    };
                    let Some(source) = objects[definer].symbols.get(defining) else {
                        continue;
                    };
                    // An alias (a weak external or /ALTERNATENAME naming
                    // another symbol) is listed at its definition, as lld
                    // lists it.
                    if source.section_number <= 0 {
                        continue;
                    }
                    if let Some(row) = row_of(definer, source.section_number as usize - 1) {
                        lines.push(Line { row, rva: definition.rva, name });
                    }
                } else if symbol.section_number > 0 && !(class == IMAGE_SYM_CLASS_STATIC && symbol.aux_count > 0) {
                    // A local label; a static with auxiliary records is a
                    // section definition, which lld leaves out.
                    let rva = locals.and_then(|locals| locals.get(index)).unwrap_or(NO_RVA);
                    if rva == NO_RVA {
                        continue;
                    }
                    if let Some(row) = row_of(object_index, symbol.section_number as usize - 1) {
                        lines.push(Line { row, rva, name: object.symbol_name(&symbol) });
                    }
                }
            }
            lines
        })
        .collect();
    // lld sorts each section's symbols by address, stably.
    par.sort_by_key(&mut lines, |line| (line.row, line.rva));
    let i386 = objects.iter().any(|object| object.header.machine == IMAGE_FILE_MACHINE_I386);
    let demangled: Vec<Option<String>> = if demangle_names {
        par.iter(&lines).map_init(Demangler::new, |demangler, line| demangle(line.name, i386, demangler)).collect()
    } else {
        Vec::new()
    };

    // Each part of the text: a section's line, if it starts one, and rows.
    let mut parts = Vec::new();
    let mut start = 0;
    for (at, out) in prepared.order.iter().enumerate() {
        let end = start + rows[start..].partition_point(|row| row.position == at);
        let mut section = Some(out);
        while section.is_some() || start < end {
            let next = end.min(start + ROWS_PER_PART);
            parts.push((*out, section.take().is_some(), start..next));
            start = next;
        }
    }
    let render = |(out, first, part): (OutputSectionId, bool, std::ops::Range<usize>)| {
        let from = lines.partition_point(|line| line.row < part.start);
        let mut own = (from..).zip(&lines[from..]).peekable();
        let section = &prepared.outsecs[out.index()];
        let mut text = String::new();
        if first {
            header(&mut text, section.rva, section.size, PAGE_SIZE);
            text.push_str(&String::from_utf8_lossy(&section.name));
            text.push('\n');
        }
        for row_at in part {
            let row = &rows[row_at];
            let object = &objects[row.object];
            header(&mut text, section.rva + row.off, row.size, row.align);
            let name = names.get(row.object).map_or(&object.name, |(name, _)| name);
            let _ = writeln!(text, "        {name}:({})", String::from_utf8_lossy(object.section_name_at(row.section)));
            while let Some((at, line)) = own.next_if(|(_, line)| line.row == row_at) {
                header(&mut text, line.rva, 0, 0);
                text.push_str("                ");
                match demangled.get(at) {
                    Some(Some(name)) => text.push_str(name),
                    _ => text.push_str(&String::from_utf8_lossy(line.name)),
                }
                text.push('\n');
            }
        }
        bald_input_file_name::restore(text.as_bytes()).into_owned()
    };
    let mut text = vec![b"Address  Size     Align Out     In      Symbol\n".to_vec()];
    text.extend(par.into_iter(parts).map(render).collect::<Vec<_>>());
    bald_parallel_write::par_flatten(par, text)
}

/// lld's `%08llx %08llx %5lld ` line prefix.
fn header(text: &mut String, address: u64, size: u64, align: u64) {
    let _ = write!(text, "{address:08x} {size:08x} {align:5} ");
}

/// A name as lld's map shows it with its default `/DEMANGLE`
/// (`maybeDemangleSymbol`), or `None` when that is the name itself: an
/// import pointer's `__imp_` becomes `__declspec(dllimport) `, x86 drops a
/// C name's `_` before demangling, and what does not demangle stays as is.
fn demangle(name: &[u8], i386: bool, demangler: &mut Demangler) -> Option<String> {
    let (prefix, prefixless) = match name.strip_prefix(b"__imp_") {
        Some(rest) => ("__declspec(dllimport) ", rest),
        None => ("", name),
    };
    let input = match prefixless.strip_prefix(b"_") {
        Some(rest) if i386 => rest,
        _ => prefixless,
    };
    let mut out = prefix.as_bytes().to_vec();
    if !(llvm_demangle(input, demangler, &mut out) && out[prefix.len()..] != *input) {
        if prefix.is_empty() {
            return None;
        }
        out.truncate(prefix.len());
        out.extend_from_slice(prefixless);
    }
    Some(String::from_utf8_lossy(&out).into_owned())
}

/// `llvm::demangle`: appends `name` demangled, if it demangles.
fn llvm_demangle(name: &[u8], demangler: &mut Demangler, out: &mut Vec<u8>) -> bool {
    bald_demangle::llvm_into(name, demangler, out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn archive_members_print_by_member_name() {
        let inputs = |names: &[&str]| Inputs(names.iter().map(|name| ((*name).to_owned(), false)).collect());
        let some = inputs(&["a.obj", "dir(1)/lib.lib", "x(y).obj"]);
        assert_eq!(some.member("a.obj"), None);
        assert_eq!(some.member("x(y).obj"), None);
        assert_eq!(some.member("dir(1)/lib.lib(c(2).obj)"), Some(("c(2).obj", false)));
        assert_eq!(some.member("other.lib(c.obj)"), None);
        assert_eq!(inputs(&["w.lib(c.obj)", "w.lib"]).member("w.lib(c.obj)"), Some(("c.obj", false)));
    }

    #[test]
    fn names_demangle_as_in_lld_maps() {
        let mut demangler = Demangler::new();
        let mut map =
            |name: &str, i386: bool| demangle(name.as_bytes(), i386, &mut demangler).unwrap_or_else(|| name.to_owned());
        // What lld-link 23.1.1 prints for these, on x64 and on x86.
        for (name, x64, x86) in [
            ("entry", "entry", "entry"),
            ("_plain", "_plain", "_plain"),
            ("?f@ns@@YAHHPEAD@Z", "int __cdecl ns::f(int, char *)", "int __cdecl ns::f(int, char *)"),
            ("?g@@YGHH@Z", "int __stdcall g(int)", "int __stdcall g(int)"),
            (
                "__imp_?f@@YAHH@Z",
                "__declspec(dllimport) int __cdecl f(int)",
                "__declspec(dllimport) int __cdecl f(int)",
            ),
            ("__imp_bar", "__declspec(dllimport) bar", "__declspec(dllimport) bar"),
            ("__imp_?bad@@", "__declspec(dllimport) ?bad@@", "__declspec(dllimport) ?bad@@"),
            ("_Z3foov", "foo()", "_Z3foov"),
            ("__Z3barv", "bar()", "bar()"),
            ("__imp__Z3bazv", "__declspec(dllimport) baz()", "__declspec(dllimport) _Z3bazv"),
            (".?AVfoo@@", "class foo `RTTI Type Descriptor Name'", "class foo `RTTI Type Descriptor Name'"),
            ("_?f@@YAHH@Z", "_?f@@YAHH@Z", "int __cdecl f(int)"),
        ] {
            assert_eq!(map(name, false), x64, "{name} on x64");
            assert_eq!(map(name, true), x86, "{name} on x86");
        }
    }

    #[test]
    fn header_matches_lld_spacing() {
        let mut text = String::new();
        header(&mut text, 0x1000, 0x5a, 4096);
        header(&mut text, 0x1_4000_1000, 0, 0);
        assert_eq!(text, "00001000 0000005a  4096 140001000 00000000     0 ");
    }
}
