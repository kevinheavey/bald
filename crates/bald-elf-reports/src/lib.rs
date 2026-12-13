pub mod dependencies;
pub mod symbol_trace;

use anyhow::{Context, Result};
use bald_input_origin::{Origin, Source};
use bald_input_types as input;
use bald_resolve_extract_types::{ExtractionInput, ExtractionView, WhyExtract, WhyReferrer};
use bald_resolve_scan_order::ScanOrder;
use bald_resolve_types::{Definition, Resolution};

/// A unit's name with the provenance that splits archive from member.
pub fn raw_unit_name<'a>(unit: &'a input::RawInput<'_>) -> Source<'a> {
    match unit {
        input::RawInput::Object(obj) => obj.origin.source(obj.name),
        input::RawInput::Lto(u) => member_source(u.name, u.archive_name_len),
        input::RawInput::Member(u) => member_source(u.name, u.archive_name_len),
        input::RawInput::Dso(dso) => Source::from(dso.name.as_str()),
    }
}

pub fn loaded_unit_name<'a>(file: &'a input::LoadedFile<'_>) -> Source<'a> {
    match file {
        input::LoadedFile::Eager(obj) => obj.origin.source(obj.name),
        input::LoadedFile::Lazy(member) => member_source(member.name, member.archive_name_len),
        input::LoadedFile::Dso(dso) => Source::from(dso.name.as_str()),
    }
}

fn member_source(name: &str, archive_name_len: u32) -> Source<'_> {
    Origin::default().with_archive_name_len(archive_name_len).source(name)
}

/// `--why-extract` and `--print-archive-stats`, both answered from the
/// extraction fixpoint's result: which units are live, and for each extracted
/// member, the reference that reached it. A `--start-lib` object has no
/// `archive(member)` name and so belongs to no archive.
#[derive(Clone, Copy)]
pub struct ExtractionReports<'a> {
    pub why_extract: Option<&'a std::path::Path>,
    pub archive_stats: Option<&'a std::path::Path>,
    pub archive_occurrences: Option<&'a bald_input_cache_notes::archives::Archives>,
    pub count_symbols: bool,
    /// A link map was asked for: it opens with the archive members and
    /// what pulled each in, as GNU ld's does.
    pub map: bool,
    /// How many times `-t` was given.
    pub trace: u8,
    pub trace_inputs: &'a [(Source<'a>, bool)],
    pub lld: bool,
    /// An entry root not also explicitly forced undefined.
    pub entry: Option<&'a [u8]>,
    pub undefined_glob: &'a [String],
    /// `--warn-backrefs` is in force.
    pub backrefs: Option<&'a bald_args_diagnostics::Diagnostics>,
}

/// `--warn-backrefs`, worded and filtered as lld does: the
/// `--warn-backrefs-exclude` globs match the extracted member's name.
/// Warn for each member an input's reference extracted from an archive GNU
/// ld would have passed for good, unless the member's
/// definition is weak: a traditional linker would leave the
/// reference undefined. Nor when an archive member or `--start-lib` object
/// after the referrer defines the symbol too: lld drops the
/// pending warning on seeing that lazy definition, as a traditional linker
/// would extract it instead.
///
/// Final extraction indexes later providers only when a warning needs the
/// lookup. Pre-codegen reporting scans on demand without allocating an index.
pub fn warn_backward_references<'a, 'link, const INDEX_LATER: bool>(
    diagnostics: &bald_args_diagnostics::Diagnostics,
    why: &[WhyExtract],
    inputs: &[impl ExtractionInput<'link>],
    name_of: &dyn Fn(input::FileId) -> Source<'a>,
) {
    let order = ScanOrder::new(inputs);
    let exclude = diagnostics.backrefs_exclude().unwrap_or_default();
    let mut latest = None;
    for record in why {
        let WhyReferrer::File(referrer) = record.referrer else {
            continue;
        };
        let referrer_index = referrer.index();
        if !order.backward(record.member.index(), referrer_index) {
            continue;
        }
        if let ExtractionView::Summary { syms, .. } = inputs[record.member.index()].extraction_view()
            && syms.iter().any(|symbol| matches!(symbol, input::LazySym::Def(name) if *name == record.symbol))
        {
            continue;
        }
        let later = if INDEX_LATER {
            latest
                .get_or_insert_with(|| {
                    let mut latest = rustc_hash::FxHashMap::<&[u8], usize>::default();
                    for (index, unit) in inputs.iter().enumerate() {
                        for name in lazy_definitions(unit.extraction_view()) {
                            let best = latest.entry(name).or_insert(index);
                            if order.backward(*best, index) {
                                *best = index;
                            }
                        }
                    }
                    latest
                })
                .get(record.symbol)
                .is_some_and(|&index| order.backward(referrer_index, index))
        } else {
            inputs.iter().enumerate().any(|(index, unit)| {
                order.backward(referrer_index, index)
                    && lazy_definitions(unit.extraction_view()).any(|name| name == record.symbol)
            })
        };
        if later {
            continue;
        }
        // LLD globs the member's native name, not the link-internal encoding.
        let to = name_of(record.member).display_bytes();
        let excluded = (exclude.iter()).any(|pattern| bald_symbol_pattern::matches_glob(pattern, &to));
        if !excluded {
            diagnostics.warn(format_args!(
                "backward reference detected: {} in {} refers to {}",
                String::from_utf8_lossy(record.symbol),
                String::from_utf8_lossy(&name_of(referrer).display_bytes()),
                String::from_utf8_lossy(&to),
            ));
        }
    }
}

fn lazy_definitions<'link>(view: ExtractionView<'_, 'link>) -> impl Iterator<Item = &'link [u8]> {
    let symbols = if let ExtractionView::Summary { syms, lazy: true, .. } = view { syms.rows() } else { &[] };
    symbols.iter().filter_map(|symbol| match *symbol {
        input::LazySym::Def(name) | input::LazySym::StrongDef(name) | input::LazySym::Common(name) => Some(name),
        input::LazySym::StrongUndef(_) | input::LazySym::WeakUndef(_) => None,
    })
}

/// GNU ld's opening map section: each extracted archive member, then the
/// file and symbol whose reference extracted it. Tools read it (glibc's
/// build finds the dynamic loader's archive members there).
pub fn render_archive_members<'a>(why: &[WhyExtract], name_of: &dyn Fn(input::FileId) -> Source<'a>) -> Vec<u8> {
    let mut out = b"Archive member included to satisfy reference by file (symbol)\n\n".to_vec();
    for record in why {
        let mut column = name_of(record.member).with_gnu_display_bytes(|member| {
            out.extend_from_slice(member);
            member.len()
        });
        if column >= 29 {
            out.push(b'\n');
            column = 0;
        }
        out.extend(std::iter::repeat_n(b' ', 30 - column));
        // GNU names no file for a command-line or script reference (`-u`,
        // `-e`, `EXTERN`): the symbol follows the padding directly.
        if let WhyReferrer::File(file) = record.referrer {
            name_of(file).with_gnu_display_bytes(|name| out.extend_from_slice(name));
            out.push(b' ');
        }
        out.push(b'(');
        out.extend_from_slice(record.symbol);
        out.extend_from_slice(b")\n");
    }
    out.push(b'\n');
    out
}

pub fn write_extraction_reports<'a>(
    par: &bald_par::Par,
    reports: ExtractionReports<'_>,
    output_transaction: &bald_output_io::OutputTransaction,
    live: &[bool],
    why: &[WhyExtract],
    units: usize,
    name_of: &dyn Fn(input::FileId) -> Source<'a>,
) -> Result<Vec<(String, usize, usize)>> {
    use std::io::Write as _;
    if reports.trace != 0 {
        let mut out = std::io::stdout().lock();
        if reports.trace_inputs.is_empty() {
            out.write_all(&render_trace(reports.trace, reports.lld, live, units, name_of))?;
        } else {
            let selected: rustc_hash::FxHashSet<_> = live
                .iter()
                .take(units)
                .enumerate()
                .filter(|(_, live)| **live)
                .map(|(i, _)| name_of(input::FileId::from_usize_unchecked(i)).buffer_key())
                .collect();
            let opened: Vec<_> = reports
                .trace_inputs
                .iter()
                .map(|(source, dso)| *dso || selected.contains(&source.buffer_key()))
                .collect();
            out.write_all(&render_trace(reports.trace, reports.lld, &opened, opened.len(), &|id| {
                reports.trace_inputs[id.index()].0
            }))?;
        }
        out.flush()?;
    }
    if let Some(path) = reports.why_extract {
        bald_output_io::write_failure_report(par, path, output_transaction, |out| {
            writeln!(out, "reference\textracted\tsymbol")?;
            for record in why {
                match record.referrer {
                    WhyReferrer::CommandLine if reports.entry.is_some_and(|entry| entry == record.symbol) => {
                        out.write_all(b"--entry")?
                    }
                    WhyReferrer::CommandLine
                        if reports.undefined_glob.iter().any(|pattern| {
                            bald_symbol_pattern::Pattern::parse_lld(pattern)
                                .is_ok_and(|pattern| pattern.matches(record.symbol))
                        }) =>
                    {
                        out.write_all(b"--undefined-glob")?
                    }
                    WhyReferrer::CommandLine => out.write_all(b"<internal>")?,
                    WhyReferrer::File(file) => out.write_all(&name_of(file).display_bytes())?,
                }
                out.write_all(b"\t")?;
                out.write_all(&name_of(record.member).display_bytes())?;
                out.write_all(b"\t")?;
                out.write_all(record.symbol)?;
                out.write_all(b"\n")?;
            }
            Ok(())
        })
        .with_context(|| format!("cannot write --why-extract {}", path.display()))?;
    }
    if reports.archive_stats.is_some() || reports.count_symbols {
        let counts = if reports.archive_stats.is_some()
            && let Some(archives) = reports.archive_occurrences
        {
            archives.counts(
                live.iter()
                    .take(units)
                    .enumerate()
                    .filter(|&(_, selected)| *selected)
                    .map(|(index, _)| name_of(input::FileId::from_usize_unchecked(index)).buffer_key()),
            )
        } else {
            archive_extraction_counts(live, units, name_of)
        };
        if let Some(path) = reports.archive_stats {
            let mut out = std::io::BufWriter::new(
                bald_output_io::create_artifact(par, path, output_transaction)
                    .with_context(|| format!("cannot write --print-archive-stats {}", path.display()))?,
            );
            writeln!(out, "members\textracted\tarchive")?;
            for (archive, members, extracted) in &counts {
                write!(out, "{members}\t{extracted}\t")?;
                out.write_all(&bald_input_file_name::decode(archive))?;
                out.write_all(b"\n")?;
            }
            out.flush()?;
        }
        return Ok(counts);
    }
    Ok(Vec::new())
}

/// `-t` as GNU ld 2.42 prints it: each input in command-line order, an
/// archive once by its own name; a second `-t` adds each member the link
/// extracted from it as `(archive)member`.
fn render_trace<'a>(
    trace: u8,
    lld: bool,
    live: &[bool],
    units: usize,
    name_of: &dyn Fn(input::FileId) -> Source<'a>,
) -> Vec<u8> {
    let mut out = Vec::new();
    let mut archive_open = None;
    for (i, &is_live) in live.iter().take(units).enumerate() {
        // Provenance, not display punctuation, says which names are members.
        let source = name_of(input::FileId::from_usize_unchecked(i));
        match source.encoded_parts() {
            (archive, Some(_)) => {
                let (bytes, member) = source.native_parts();
                if !lld && archive_open != Some(archive) {
                    out.extend_from_slice(&bytes);
                    out.push(b'\n');
                    archive_open = Some(archive);
                }
                let member = member.unwrap_or_default();
                if is_live && lld {
                    out.extend_from_slice(&[&bytes[..], b"(", &member, b")\n"].concat());
                } else if is_live && trace > 1 {
                    let gnu_name = source.gnu_display_bytes();
                    if gnu_name.as_ref() != source.display_bytes().as_ref() {
                        out.extend_from_slice(&gnu_name);
                        out.push(b'\n');
                    } else {
                        out.extend_from_slice(&[b"(", &bytes[..], b")", &member, b"\n"].concat());
                    }
                }
            }
            (_, None) => {
                archive_open = None;
                if is_live {
                    out.extend_from_slice(&source.display_bytes());
                    out.push(b'\n');
                }
            }
        }
    }
    out
}

/// Fold the live mask over the archives the members came from, in the order
/// the archives first appear on the command line.
fn archive_extraction_counts<'a>(
    live: &[bool],
    units: usize,
    name_of: &dyn Fn(input::FileId) -> Source<'a>,
) -> Vec<(String, usize, usize)> {
    let mut order: Vec<&str> = Vec::new();
    let mut counts: rustc_hash::FxHashMap<&str, (usize, usize)> = Default::default();
    for (i, &is_live) in live.iter().take(units).enumerate() {
        let source = name_of(input::FileId::from_usize_unchecked(i));
        let (archive, Some(_)) = source.encoded_parts() else {
            continue;
        };
        let entry = counts.entry(archive).or_insert_with(|| {
            order.push(archive);
            (0, 0)
        });
        entry.0 += 1;
        entry.1 += usize::from(is_live);
    }
    order
        .into_iter()
        .map(|a| {
            let (members, extracted) = counts[a];
            (a.to_string(), members, extracted)
        })
        .collect()
}

/// `--print-symbol-counts=FILE`, in gold's format: one `symbols` line per
/// input naming how many symbols it brought and how many the link took from
/// it, and one `archive` line per archive.
///
/// gold counts a relocatable object's DEFINED globals as what it "read", and
/// the definitions that won as what was "used"; bald's numbers agree there.
/// For a shared object gold reports its whole dynamic symbol table twice;
/// bald reports how many of its definitions this link actually bound.
pub fn write_symbol_counts(
    par: &bald_par::Par,
    path: &std::path::Path,
    output_transaction: &bald_output_io::OutputTransaction,
    files: &[input::FileRef],
    dsos: &[bald_dynamic::SharedObject],
    resolution: &Resolution,
    archives: &[(String, usize, usize)],
) -> Result<()> {
    use std::io::Write as _;
    let mut won_by_file = vec![0usize; files.len()];
    let mut won_by_dso = vec![0usize; dsos.len()];
    for global in &resolution.globals {
        match global.def {
            Definition::Section(r) => {
                if let Some(slot) = won_by_file.get_mut(r.file.index()) {
                    *slot += 1;
                }
            }
            Definition::Dynamic { source, .. } => {
                if let Some(slot) = source.dso().and_then(|dso| won_by_dso.get_mut(dso.index())) {
                    *slot += 1;
                }
            }
            Definition::Common { .. }
            | Definition::LinkerDefined
            | Definition::Absolute { .. }
            | Definition::WeakUndef
            | Definition::DeferredUndef
            | Definition::DiscardedCommon { .. } => {}
        }
    }
    let mut out = std::io::BufWriter::new(
        bald_output_io::create_artifact(par, path, output_transaction)
            .with_context(|| format!("cannot write --print-symbol-counts {}", path.display()))?,
    );
    for (fi, obj) in files.iter().enumerate() {
        let defined = obj.symbols[obj.first_global..]
            .iter()
            .filter(|sym| sym.st_shndx != bald_elf_types::SHN_UNDEF && !obj.sym_name(sym).is_empty())
            .count();
        out.write_all(b"symbols ")?;
        out.write_all(&obj.origin.source(obj.name).display_bytes())?;
        writeln!(out, " {defined} {}", won_by_file[fi])?;
    }
    for (di, dso) in dsos.iter().enumerate() {
        // A versioned definition is interned twice, under `name@@VERSION`
        // and (when it is the default version) under the plain `name`, so
        // the versioned spellings are the count of definitions. A library
        // with no version definitions at all has only plain ones.
        let plain = dso.defs.keys().filter(|name| !name.contains(&b'@')).count();
        let versioned = dso.defs.len() - plain;
        let defined = if versioned > 0 { versioned } else { plain };
        out.write_all(b"symbols ")?;
        out.write_all(&bald_input_file_name::decode(&dso.name))?;
        writeln!(out, " {defined} {}", won_by_dso[di])?;
    }
    for (archive, members, extracted) in archives {
        out.write_all(b"archive ")?;
        out.write_all(&bald_input_file_name::decode(archive))?;
        writeln!(out, " {members} {extracted}")?;
    }
    out.flush()?;
    Ok(())
}
