//! What the link says about names that nothing defines, and in which order.
use crate::verdict::DiagnosticOrigin;
use bald_args_diagnostics::{Diagnostics, ResolveError, ResolveErrorKind};
use bald_args_elf::UndefAction;
use bald_input_types::{FileRef, GlobalId};
use bald_resolve_types::{Global, LostCopy};
use bald_undefined_references::Locations;
use bald_undefined_references::lines::LineCache;
use rustc_hash::FxHashSet;
use std::cell::OnceCell;

/// A file, a section and an offset.
type Site = (usize, usize, u64);

pub(crate) struct Context<'a, 'link> {
    pub diagnostics: &'a Diagnostics,
    pub files: &'a [FileRef<'link>],
    pub globals: &'a [Global<'link>],
    pub lines: LineCache,
    pub ld_lld: bool,
    /// See [`Context::defined_in_excluded`].
    pub excluded: OnceCell<FxHashSet<&'link [u8]>>,
}
impl Context<'_, '_> {
    /// The places that LLD lists under a message.
    fn references(&self, sites: &Locations) -> String {
        let symbol = |name: &[u8]| self.diagnostics.symbol(name).into();
        bald_undefined_references::lld_references(self.files, (sites, &self.lines), symbol)
    }
}

/// A name that the link reports.
#[derive(Clone, Copy)]
pub(crate) struct Undefined<'a, 'link> {
    pub index: GlobalId,
    pub global: &'a Global<'link>,
    pub sites: Option<&'a Locations>,
    /// A relocation in a section that stays names it.
    pub live: bool,
    pub origin: DiagnosticOrigin,
    pub action: UndefAction,
}

/// A name that fails the link under LLD's rules. Its text waits until the shown
/// errors are known: spelling every name of a library left out takes far longer.
struct Failure<'a, 'link> {
    undefined: Undefined<'a, 'link>,
    /// What to call a visibility other than the default.
    visibility: Option<&'static str>,
}

#[derive(Default)]
pub(crate) struct Messages<'a, 'link> {
    warnings: Vec<String>,
    reports: Vec<String>,
    /// LLD reports each symbol where it is first referenced.
    failures: Vec<(Option<Site>, Failure<'a, 'link>)>,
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
pub(crate) fn hidden<'a, 'link>(
    context: &Context<'_, 'link>,
    undefined: Undefined<'a, 'link>,
    kind: &'static str,
    messages: &mut Messages<'a, 'link>,
) {
    if !context.ld_lld {
        // GNU ld says nothing of a name defined in a section it leaves out, if nothing uses it.
        if !undefined.live && context.defined_in_excluded(undefined.global.name()) {
            return;
        }
        let name = context.diagnostics.symbol(undefined.global.name());
        // After the references, as GNU ld has it.
        pend(&mut messages.pending, undefined.sites, undefined.index, 0);
        messages.hidden.push(format!("{kind} symbol `{name}' isn't defined"));
        return;
    }
    if undefined.action == UndefAction::Fail {
        messages.failures.push((place(undefined.sites), Failure { undefined, visibility: Some(kind) }));
    } else {
        let places = hidden_by(context, &undefined);
        messages.warnings.push(hidden_text(context, &undefined, kind) + &places);
    }
}

fn hidden_text(context: &Context<'_, '_>, undefined: &Undefined<'_, '_>, kind: &str) -> String {
    format!("undefined {kind} symbol: {}", context.diagnostics.symbol(undefined.global.name()))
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
pub(crate) fn ordinary<'a, 'link>(
    context: &Context<'_, 'link>,
    undefined: Undefined<'a, 'link>,
    messages: &mut Messages<'a, 'link>,
) {
    let action = undefined.action;
    if undefined.listed() && !context.ld_lld {
        pend(&mut messages.pending, undefined.sites, undefined.index, bucket(action));
        return;
    }
    let bucket = match action {
        UndefAction::Fail => {
            messages.failures.push((place(undefined.sites), Failure { undefined, visibility: None }));
            return;
        }
        UndefAction::Warn => &mut messages.warnings,
        UndefAction::ReportOnly => &mut messages.reports,
    };
    bucket.push(ordinary_text(context, &undefined) + &needed_by(context, &undefined));
}

fn ordinary_text(context: &Context<'_, '_>, undefined: &Undefined<'_, '_>) -> String {
    let mut text = format!("undefined symbol: {}", context.diagnostics.symbol(undefined.global.name()));
    if let Some(definition) = dropped(context, undefined.global) {
        text.push_str(&format!("\n>>> {definition}"));
    }
    text
}

impl Undefined<'_, '_> {
    /// Whether the places of a name with default visibility are known.
    fn listed(&self) -> bool {
        self.sites.is_some() && matches!(self.origin, DiagnosticOrigin::File(_))
    }
}

impl<'a> Failure<'a, '_> {
    /// The error, and the places to list under it if it is shown.
    fn error(&self, context: &Context<'_, '_>) -> (ResolveError, Option<&'a Locations>) {
        let undefined = &self.undefined;
        if let Some(kind) = self.visibility {
            let mut text = hidden_text(context, undefined, kind);
            if undefined.sites.is_none() {
                text.push_str(&hidden_by(context, undefined));
            }
            return (ResolveError::new(ResolveErrorKind::UndefinedNonDefault, text), undefined.sites);
        }
        let mut text = ordinary_text(context, undefined);
        let sites = undefined.sites.filter(|_| undefined.listed());
        if sites.is_none() {
            text.push_str(&needed_by(context, undefined));
        }
        (ResolveError::other(text), sites)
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
    let wanted = || context.globals.iter().filter(|global| global.lost_copy != LostCopy::None).map(Global::name);
    let (file, section) = context.lines.definition(context.files, global.name(), wanted)?;
    let object = context.files[file];
    let section = String::from_utf8_lossy(object.section_name(&object.sections[section.index()]));
    Some(format!("defined in discarded section `{section}' of {}", object.name))
}

impl Context<'_, '_> {
    /// Whether an object defines `name` in a section that no output gets.
    #[cold]
    fn defined_in_excluded(&self, name: &[u8]) -> bool {
        let names = || {
            let mut names = FxHashSet::default();
            for object in self.files {
                if !object.section_features.has_excluded(false) {
                    continue;
                }
                for index in object.first_global..object.symbols.len() {
                    if let Some(section) = object.sym_real_section(index)
                        && object.sections[section.index()].sh_flags & bald_elf_types::SHF_EXCLUDE != 0
                    {
                        names.insert(object.sym_name(&object.symbols[index]));
                    }
                }
            }
            names
        };
        self.excluded.get_or_init(names).contains(name)
    }
}

/// Order the messages, and hand over all but the errors.
pub(crate) fn conclude(context: &Context<'_, '_>, mut messages: Messages<'_, '_>, errors: &mut Vec<ResolveError>) {
    messages.warnings.sort();
    messages.reports.sort();
    if context.ld_lld {
        messages.failures.sort_by_key(|&(site, _)| (site.is_none(), site));
    }
    let limit = context.diagnostics.error_limit();
    failures(context, &messages.failures, limit, errors);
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

/// LLD's errors. Those at one place are in the order of their texts, and those
/// past the limit are only counted.
fn failures(
    context: &Context<'_, '_>,
    failures: &[(Option<Site>, Failure<'_, '_>)],
    limit: usize,
    errors: &mut Vec<ResolveError>,
) {
    let mut group = Vec::new().into_iter();
    for (i, _) in failures.iter().enumerate() {
        let remaining = if limit == 0 { usize::MAX } else { limit.saturating_sub(errors.len()) };
        let error = next_failure(context, &failures[i..], &mut group, remaining);
        errors.push(error);
    }
}

// Each iteration emits one error. When sites tie, the first iteration
// sorts the whole group, even if the limit falls in the middle. Later
// iterations drain those errors in order.
fn next_failure(
    context: &Context<'_, '_>,
    rest: &[(Option<Site>, Failure<'_, '_>)],
    group: &mut std::vec::IntoIter<ResolveError>,
    remaining: usize,
) -> ResolveError {
    if let Some(error) = group.next() {
        return error;
    }
    if remaining == 0 {
        return ResolveError::other(String::new());
    }
    let show = |(mut error, sites): (ResolveError, Option<&Locations>), shown: bool| {
        // A source line needs its whole file's line table.
        if shown && let Some(sites) = sites {
            error.message.push_str(&context.references(sites));
        }
        error
    };
    if rest.len() == 1 || rest[1].0 != rest[0].0 {
        return show(rest[0].1.error(context), true);
    }
    let tied = rest.iter().take_while(|(site, _)| *site == rest[0].0);
    let mut batch: Vec<_> = tied.map(|(_, failure)| failure.error(context)).collect();
    batch.sort_by(|(a, _), (b, _)| a.cmp(b));
    *group = batch.into_iter().enumerate().map(|(i, item)| show(item, i < remaining)).collect::<Vec<_>>().into_iter();
    group.next().unwrap()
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
