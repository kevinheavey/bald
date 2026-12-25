//! What the link says about names that nothing defines, and in which order.
use crate::verdict::DiagnosticOrigin;
use bald_args_diagnostics::{Diagnostics, ResolveError, ResolveErrorKind};
use bald_args_elf::UndefAction;
use bald_input_types::{FileRef, GlobalId};
use bald_resolve_types::{Global, LostCopy};
use bald_undefined_references::Locations;
use bald_undefined_references::lines::LineCache;
use rustc_hash::FxHashMap;

/// A file, a section and an offset.
type Site = (usize, usize, u64);

pub(crate) struct Context<'a, 'link> {
    pub diagnostics: &'a Diagnostics,
    pub files: &'a [FileRef<'link>],
    pub globals: &'a [Global<'link>],
    pub lines: LineCache,
    pub ld_lld: bool,
}
impl Context<'_, '_> {
    /// The places that LLD lists under a message.
    fn references(&self, sites: &Locations) -> String {
        let symbol = |name: &[u8]| self.diagnostics.symbol(name).into();
        bald_undefined_references::lld_references(self.files, (sites, &self.lines), symbol)
    }
}

/// A name that the link reports.
pub(crate) struct Undefined<'a, 'link> {
    pub index: GlobalId,
    pub global: &'a Global<'link>,
    pub sites: Option<&'a Locations>,
    /// A relocation in a section that stays names it.
    pub live: bool,
    pub origin: DiagnosticOrigin,
    pub action: UndefAction,
}

#[derive(Default)]
pub(crate) struct Messages {
    warnings: Vec<String>,
    reports: Vec<String>,
    /// LLD reports each symbol where it is first referenced. The references of
    /// the name in the last field are added once the shown errors are known: a
    /// source line needs its whole file's line table.
    failures: Vec<(Option<Site>, ResolveError, Option<GlobalId>)>,
    /// GNU ld's references: the place, its number for this name, the name, and
    /// whether it is an error (0), a warning (1) or a report (2).
    pending: Vec<(Site, usize, GlobalId, u8)>,
    /// GNU ld's errors about hidden names, which follow the references.
    hidden: Vec<String>,
}

/// Every reference GNU ld prints, the sixth saying more follow.
fn pend(pending: &mut Vec<(Site, usize, GlobalId, u8)>, sites: Option<&Locations>, index: GlobalId, bucket: u8) {
    let Some(sites) = sites else { return };
    for (number, &site) in sites.sites.iter().enumerate() {
        pending.push((site, number, index, bucket));
    }
}

/// The first place of a name.
fn place(sites: Option<&Locations>) -> Option<Site> {
    sites.and_then(|sites| sites.sites.iter().min().copied())
}

/// The error for a name that no file was recorded to need.
pub(crate) fn unrooted(context: &Context<'_, '_>, global: &Global<'_>, file: usize) -> ResolveError {
    ResolveError::other(format!(
        "undefined symbol: {}\n>>> referenced by {}",
        context.diagnostics.symbol(global.name()),
        context.files[file].name
    ))
}

/// A hidden or protected name. lld: "undefined hidden symbol: p" and who
/// refers to it; GNU ld: "hidden symbol `p' isn't defined".
pub(crate) fn hidden(context: &Context<'_, '_>, undefined: &Undefined<'_, '_>, kind: &str, messages: &mut Messages) {
    let name = context.diagnostics.symbol(undefined.global.name());
    if !context.ld_lld {
        // GNU ld says nothing of a name defined in a section it leaves out, if nothing uses it.
        if !undefined.live && defined_in_excluded(context.files, undefined.global.name()) {
            return;
        }
        // After the references, as GNU ld has it.
        pend(&mut messages.pending, undefined.sites, undefined.index, 0);
        messages.hidden.push(format!("{kind} symbol `{name}' isn't defined"));
        return;
    }
    let mut text = format!("undefined {kind} symbol: {name}");
    let fails = undefined.action == UndefAction::Fail;
    let listed = undefined.sites.is_some();
    if !listed || !fails {
        text.push_str(&hidden_by(context, undefined));
    }
    if fails {
        let error = ResolveError::new(ResolveErrorKind::UndefinedNonDefault, text);
        messages.failures.push((place(undefined.sites), error, listed.then_some(undefined.index)));
    } else {
        messages.warnings.push(text);
    }
}

/// Where a hidden name is needed: its places, or else a file.
fn hidden_by(context: &Context<'_, '_>, undefined: &Undefined<'_, '_>) -> String {
    match (undefined.sites, undefined.origin) {
        (Some(sites), _) => context.references(sites),
        (None, DiagnosticOrigin::File(file)) => format!("\n>>> referenced by {}", context.files[file.index()].name),
        (None, DiagnosticOrigin::Expression) => String::new(),
    }
}

/// A name with default visibility.
pub(crate) fn ordinary(context: &Context<'_, '_>, undefined: &Undefined<'_, '_>, messages: &mut Messages) {
    let action = undefined.action;
    let listed = undefined.sites.is_some() && matches!(undefined.origin, DiagnosticOrigin::File(_));
    if listed && !context.ld_lld {
        pend(&mut messages.pending, undefined.sites, undefined.index, bucket(action));
        return;
    }
    let mut text = format!("undefined symbol: {}", context.diagnostics.symbol(undefined.global.name()));
    if let Some(definition) = dropped(context, undefined.global) {
        text.push_str(&format!("\n>>> {definition}"));
    }
    if !listed || action != UndefAction::Fail {
        text.push_str(&needed_by(context, undefined));
    }
    match action {
        UndefAction::Fail => {
            let listed = listed.then_some(undefined.index);
            messages.failures.push((place(undefined.sites), ResolveError::other(text), listed));
        }
        UndefAction::Warn => messages.warnings.push(text),
        UndefAction::ReportOnly => messages.reports.push(text),
    }
}

/// See `Messages::pending`.
fn bucket(action: UndefAction) -> u8 {
    match action {
        UndefAction::Fail => 0,
        UndefAction::Warn => 1,
        UndefAction::ReportOnly => 2,
    }
}

/// Where a name is needed: its places, or else a file or the script.
fn needed_by(context: &Context<'_, '_>, undefined: &Undefined<'_, '_>) -> String {
    match (undefined.origin, undefined.sites) {
        (DiagnosticOrigin::Expression, _) => String::from("\n>>> referenced by linker script expression"),
        (DiagnosticOrigin::File(_), Some(sites)) => context.references(sites),
        (DiagnosticOrigin::File(file), None) => format!("\n>>> referenced by {}", context.files[file.index()].name),
    }
}

/// The definition of a name that left the link with a losing COMDAT group, or
/// with a section that follows one.
#[cold]
fn dropped(context: &Context<'_, '_>, global: &Global<'_>) -> Option<String> {
    if global.lost_copy == LostCopy::None {
        return None;
    }
    context.files.iter().find_map(|object| {
        let section = (object.first_global..object.symbols.len())
            .filter(|&index| object.sym_name(&object.symbols[index]) == global.name())
            .find_map(|index| object.sym_real_section(index))?;
        let section = String::from_utf8_lossy(object.section_name(&object.sections[section.index()]));
        Some(format!("defined in discarded section `{section}' of {}", object.name))
    })
}

/// Whether an object defines `name` in a section that no output gets.
#[cold]
fn defined_in_excluded(files: &[FileRef<'_>], name: &[u8]) -> bool {
    files.iter().filter(|object| object.section_features.has_excluded(false)).any(|object| {
        (object.first_global..object.symbols.len()).any(|index| {
            object.sym_real_section(index).is_some_and(|section| {
                object.sections[section.index()].sh_flags & bald_elf_types::SHF_EXCLUDE != 0
                    && object.sym_name(&object.symbols[index]) == name
            })
        })
    })
}

/// Order the messages, and hand over all but the errors.
pub(crate) fn conclude(
    context: &Context<'_, '_>,
    locations: &FxHashMap<GlobalId, Locations>,
    mut messages: Messages,
    errors: &mut Vec<ResolveError>,
) {
    messages.warnings.sort();
    messages.reports.sort();
    if context.ld_lld {
        messages.failures.sort_by(|(a, left, _), (b, right, _)| (a.is_none(), a, left).cmp(&(b.is_none(), b, right)));
    }
    let limit = context.diagnostics.error_limit();
    failures((context, locations), messages.failures, limit, errors);
    // GNU ld reports in reference order, with an `in function` line only
    // when the function changes from the last reference it reported.
    messages.pending.sort_unstable_by_key(|&(site, number, ..)| (site, number));
    references(context, messages.pending, limit, (errors, &mut messages.warnings, &mut messages.reports));
    for text in messages.hidden {
        errors.push(ResolveError::new(ResolveErrorKind::UndefinedNonDefault, text));
    }
    for text in messages.warnings {
        context.diagnostics.warn(format_args!("{text}"));
    }
    for text in messages.reports {
        // GNU ld reports it as it would an error, and writes the output.
        context.diagnostics.recovered_error(format_args!("{text}"));
    }
}

/// LLD's errors, with their places as long as they are shown.
fn failures(
    (context, locations): (&Context<'_, '_>, &FxHashMap<GlobalId, Locations>),
    failures: Vec<(Option<Site>, ResolveError, Option<GlobalId>)>,
    limit: usize,
    errors: &mut Vec<ResolveError>,
) {
    for (_, mut error, listed) in failures {
        if let Some(sites) = listed.and_then(|index| locations.get(&index))
            && (limit == 0 || errors.len() < limit)
        {
            error.message.push_str(&context.references(sites));
        }
        errors.push(error);
    }
}

/// GNU ld's references.
fn references(
    context: &Context<'_, '_>,
    pending: Vec<(Site, usize, GlobalId, u8)>,
    limit: usize,
    (errors, warnings, reports): (&mut Vec<ResolveError>, &mut Vec<String>, &mut Vec<String>),
) {
    let mut last = None;
    // Errors past the limit are only counted.
    let all_errors = limit != 0 && pending.iter().all(|&(.., bucket)| bucket == 0);
    for (site, number, index, bucket) in pending {
        if all_errors && errors.len() >= limit {
            errors.push(ResolveError::other(String::new()));
            continue;
        }
        let symbol = |name: &[u8]| context.diagnostics.symbol(name).into_owned();
        let name = symbol(context.globals[index.index()].name());
        let mut text = bald_undefined_references::gnu_reference(
            (context.files, &context.lines),
            (site, number),
            (&name, bucket == 1),
            symbol,
            &mut last,
        );
        if number == 0
            && let Some(definition) = dropped(context, &context.globals[index.index()])
        {
            text.push_str(&format!("; {definition}"));
        }
        match bucket {
            0 => errors.push(ResolveError::other(text)),
            1 => warnings.push(text),
            _ => reports.push(text),
        }
    }
}
