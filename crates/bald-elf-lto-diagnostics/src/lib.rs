#![forbid(unsafe_code)]
use anyhow::Result;
use bald_args_elf::{UndefAction, Unresolved};
use bald_input_types::FileRef;
use bald_resolve_types::{Definition, DynamicSource, Resolution};
use bald_undefined_references::lines::LineCache;
use rustc_hash::FxHashSet;

pub struct Policy<'a> {
    pub lld: bool,
    pub unresolved: Unresolved,
    pub action: UndefAction,
    pub shared: bool,
    pub no_undefined: bool,
    pub ignored: &'a [String],
}
pub fn check(
    diagnostics: &bald_args_diagnostics::Diagnostics,
    resolution: &Resolution<'_>,
    files: &[FileRef<'_>],
    names: &[bald_script_name::Name],
    discarded: Option<&[Option<Vec<bool>>]>,
    policy: Policy<'_>,
) -> Result<()> {
    if names.is_empty()
        || matches!(policy.unresolved, Unresolved::IgnoreAll | Unresolved::IgnoreInObjectFiles)
        || (policy.shared && !policy.no_undefined && policy.unresolved == Unresolved::Default)
    {
        return Ok(());
    }
    let wanted: FxHashSet<_> = names
        .iter()
        .filter_map(|name| resolution.lookup_idx(name.as_bytes()))
        .filter(|id| undefined(&resolution.globals[id.index()].def))
        .collect();
    if wanted.is_empty() {
        return Ok(());
    }
    // GNU ld reports references from kept sections only.
    let discarded = discarded.filter(|_| !policy.lld);
    let dropped = |file: usize, section: usize| {
        discarded.and_then(|masks| masks[file].as_ref()).is_some_and(|mask| mask[section])
    };
    let limit = if policy.lld { 3 } else { 6 };
    let sites = bald_undefined_references::references(files, &resolution.file_globals, &wanted, dropped, limit)?;
    let lines = LineCache::new(policy.lld);
    let symbol = |name: &[u8]| diagnostics.symbol(name).into_owned();
    let mut errors = Vec::new();
    for name in names {
        let Some(id) = resolution.lookup_idx(name.as_bytes()).filter(|id| wanted.contains(id)) else {
            continue;
        };
        if policy.ignored.iter().any(|ignored| ignored.as_bytes() == name.as_bytes()) {
            continue;
        }
        let shown = symbol(name.as_bytes());
        let message = match sites.get(&id) {
            Some(found) if policy.lld => {
                let references = bald_undefined_references::lld_references(files, (found, &lines), symbol);
                format!("undefined symbol: {shown}{references}")
            }
            Some(found) => {
                let mut function = None;
                let references = found.sites.iter().enumerate().map(|(ordinal, &site)| {
                    let name = (&*shown, false);
                    bald_undefined_references::gnu_reference(
                        (files, &lines),
                        (site, ordinal),
                        name,
                        symbol,
                        &mut function,
                    )
                });
                references.collect::<Vec<_>>().join("\n")
            }
            None => {
                let source = files.iter().find(|file| {
                    file.symbols[file.first_global..]
                        .iter()
                        .any(|symbol| symbol.is_undef() && file.sym_name(symbol) == name.as_bytes())
                });
                if !policy.lld && (discarded.is_some() || source.is_none()) {
                    continue;
                }
                let source = source.map_or("claimed IR", |file| file.name);
                format!("undefined symbol: {shown} (strong reference from claimed IR)\n>>> referenced by {source}")
            }
        };
        match policy.action {
            UndefAction::Fail => errors.push(message),
            UndefAction::Warn => diagnostics.warn(format_args!("{message}")),
            UndefAction::ReportOnly => eprintln!("bald: error: {message}"),
        }
    }
    errors.sort();
    errors.dedup();
    if !errors.is_empty() {
        diagnostics.set_error_dependencies(true);
        let separator = if policy.lld { "\n\n" } else { "\n" };
        return Err(bald_error::resolution(diagnostics.apply_error_limit(errors).join(separator)));
    }
    Ok(())
}

fn undefined(definition: &Definition) -> bool {
    matches!(definition, Definition::WeakUndef | Definition::DeferredUndef)
        || matches!(definition, Definition::Dynamic { source, .. } if *source == DynamicSource::UNRESOLVED)
}
