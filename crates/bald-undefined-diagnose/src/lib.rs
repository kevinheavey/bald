//! Reports names that nothing defines, after section garbage collection.
use anyhow::Result;
use bald_args_diagnostics::{ResolveError, ResolveErrorKind};
use bald_args_elf::{UndefAction, Unresolved};
use bald_input_types::{FileId, FileRef, GlobalId};
use bald_resolve_types::{Definition, Global, RANK_UNDEF, Resolution, StrongReference, visibility_name};
use bald_undefined_collect::candidates::{Candidate, CandidateRules, undefined_candidates};

/// Script expression reads are references that take up `PROVIDE` definitions.
#[derive(Clone, Copy)]
pub struct UndefinedDiagnosticInputs<'a, 'link> {
    pub gc_sections: bool,
    pub pic: bool,
    pub relocatable: bool,
    pub script: Option<&'a bald_script_sections::Sections>,
    pub discarded: &'a [Option<Vec<bool>>],
    pub files: &'a [FileRef<'link>],
    pub unresolved: Unresolved,
    pub undef_action: UndefAction,
    pub ignore_unresolved: &'a [String],
    /// `--require-defined` names; a forced reference outside this list is a
    /// plain `-u`, which may stay undefined.
    pub require_defined: &'a [String],
    /// A shared library (not `-r`) cannot import an unprovided
    /// `name@VERSION`, so no unresolved-symbols policy waives it.
    pub shared: bool,
    pub no_undefined: bool,
    /// ld.lld's driver: a symbol named only by R_*_NONE is no reference.
    pub ld_lld: bool,
    pub debug: bald_layout_bin_names::DebugOutput,
}

/// A forced root affects extraction but is not itself a diagnostic site.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DiagnosticOrigin {
    File(FileId),
    Expression,
}
impl DiagnosticOrigin {
    fn from_reference(reference: StrongReference, live_file: Option<usize>) -> Option<Self> {
        match reference {
            StrongReference::Forced => live_file.map(|i| Self::File(FileId::from_usize_unchecked(i))),
            StrongReference::File(file) => Some(Self::File(file)),
            StrongReference::Expression => Some(Self::Expression),
        }
    }
}

/// Confirm unresolved candidates are actually relocation-referenced, then
/// apply the requested ignore/warn/report/fail policy.
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
fn diagnose_undefined<'link>(
    par: &bald_par::Par,
    diagnostics: &bald_args_diagnostics::Diagnostics,
    candidates: Vec<Candidate>,
    globals: &[Global<'link>],
    file_globals: &[&'link mut [GlobalId]],
    inputs: UndefinedDiagnosticInputs<'_, 'link>,
    strong_dynamic_references: &mut Vec<GlobalId>,
    errors: &mut Vec<bald_args_diagnostics::ResolveError>,
) {
    if candidates.is_empty() {
        return;
    }
    // Only candidate globals matter. Mark them, then find their live and discarded
    // references with one parallel pass over each file's relocations.
    let mut candidate = vec![false; globals.len()];
    for (index, ..) in &candidates {
        candidate[index.index()] = true;
    }
    let (referenced, discarded_references, locations) = bald_undefined_collect::collect(
        par,
        bald_undefined_collect::Inputs {
            files: inputs.files,
            file_globals,
            globals,
            discarded: inputs.discarded,
            candidate: &candidate,
            script: inputs.script,
            ld_lld: inputs.ld_lld,
            need_dead: candidates.iter().any(|&(_, _, visibility)| visibility != 0),
            debug: inputs.debug,
        },
    );
    let mut warnings = Vec::new();
    let mut reports = Vec::new();
    let (mut gnu_pending, mut gnu_hidden) = (Vec::new(), Vec::new());
    let lines = bald_undefined_references::lines::LineCache::new(inputs.ld_lld);
    let references = |sites| {
        let symbol = |name: &[u8]| diagnostics.symbol(name).into();
        bald_undefined_references::lld_references(inputs.files, (sites, &lines), symbol)
    };
    for (index, reference, visibility) in candidates {
        let global = &globals[index.index()];
        // A --defsym alias may have defined this name after classification.
        if global.rank != RANK_UNDEF {
            continue;
        }
        let Some(reference) = reference else {
            if let Some(&file) = referenced.get(&index) {
                errors.push(ResolveError::other(format!(
                    "undefined symbol: {}\n>>> referenced by {}",
                    diagnostics.symbol(global.name()),
                    inputs.files[file].name
                )));
            }
            continue;
        };
        // A plain -u only roots extraction and collection; ld and mold leave
        // an unsatisfied one undefined without complaint. A live reference
        // from an object is still one, as in ld and lld.
        let live_file = referenced.get(&index).copied();
        let Some(reference) = DiagnosticOrigin::from_reference(reference, live_file) else { continue };
        if matches!(reference, DiagnosticOrigin::File(_))
            && live_file.is_none()
            && (visibility == 0 || inputs.ld_lld || inputs.gc_sections || discarded_references.contains(&index))
        {
            strong_dynamic_references.extend(matches!(global.def, Definition::WeakUndef).then_some(index));
            continue;
        }
        if visibility != 0 {
            // lld: "undefined hidden symbol: p" and who refers to it; GNU ld:
            // "hidden symbol `p' isn't defined".
            let (kind, name) = (visibility_name(visibility), diagnostics.symbol(global.name()));
            let sites = locations.get(&index);
            let text = if !inputs.ld_lld {
                // After the references, as GNU ld has it.
                gnu_pending.extend(
                    sites.into_iter().flat_map(|s| s.sites.iter().enumerate()).map(|(n, &site)| (site, n, index, 0)),
                );
                gnu_hidden.push(format!("{kind} symbol `{name}' isn't defined"));
                continue;
            } else if let Some(sites) = sites {
                format!("undefined {kind} symbol: {name}{}", references(sites))
            } else if let DiagnosticOrigin::File(file) = reference {
                format!("undefined {kind} symbol: {name}\n>>> referenced by {}", inputs.files[file.index()].name)
            } else {
                format!("undefined {kind} symbol: {name}")
            };
            if inputs.ld_lld && inputs.undef_action == UndefAction::ReportOnly {
                warnings.push(text);
            } else {
                errors.push(ResolveError::new(ResolveErrorKind::UndefinedNonDefault, text));
            }
            continue;
        }
        let referenced_by = match reference {
            DiagnosticOrigin::Expression => "linker script expression",
            DiagnosticOrigin::File(file) => inputs.files[file.index()].name,
        };
        // A shared library cannot record an unprovided version requirement.
        let unwaivable = inputs.shared && bald_byte_search::find(b'@', global.name()).is_some();
        let ignored = match inputs.unresolved {
            Unresolved::IgnoreAll => true,
            Unresolved::IgnoreInObjectFiles => {
                matches!(reference, DiagnosticOrigin::File(_))
            }
            Unresolved::Default | Unresolved::ReportAll | Unresolved::IgnoreInSharedLibs => false,
        } || inputs.ignore_unresolved.iter().any(|name| name.as_bytes() == global.name());
        if ignored && !unwaivable {
            continue;
        }
        let text = match (inputs.ld_lld, reference, locations.get(&index)) {
            (true, DiagnosticOrigin::File(_), Some(sites)) => {
                format!("undefined symbol: {}{}", diagnostics.symbol(global.name()), references(sites))
            }
            (false, DiagnosticOrigin::File(_), Some(sites)) => {
                let bucket = match inputs.undef_action {
                    _ if unwaivable => 0,
                    UndefAction::Fail => 0,
                    UndefAction::Warn => 1,
                    UndefAction::ReportOnly => 2,
                };
                // Every reference GNU ld prints, the sixth saying more follow.
                gnu_pending.extend(sites.sites.iter().enumerate().map(|(n, &site)| (site, n, index, bucket)));
                continue;
            }
            _ => {
                format!("undefined symbol: {}\n>>> referenced by {}", diagnostics.symbol(global.name()), referenced_by)
            }
        };
        match inputs.undef_action.diagnostic(inputs.ld_lld) {
            _ if unwaivable => errors.push(ResolveError::other(text)),
            UndefAction::Fail => errors.push(ResolveError::other(text)),
            UndefAction::Warn => warnings.push(text),
            UndefAction::ReportOnly => reports.push(text),
        }
    }
    warnings.sort();
    reports.sort();
    // GNU ld reports in reference order, with an `in function` line only
    // when the function changes from the last reference it reported.
    gnu_pending.sort_unstable_by_key(|&(site, ordinal, ..)| (site, ordinal));
    let mut last = None;
    for (site, ordinal, index, bucket) in gnu_pending {
        let symbol = |name: &[u8]| diagnostics.symbol(name).into_owned();
        let name = symbol(globals[index.index()].name());
        let line = (site, ordinal);
        let text = bald_undefined_references::gnu_reference(
            (inputs.files, &lines),
            line,
            (&name, bucket == 1),
            symbol,
            &mut last,
        );
        match bucket {
            0 => errors.push(ResolveError::other(text)),
            1 => warnings.push(text),
            _ => reports.push(text),
        }
    }
    errors.extend(gnu_hidden.into_iter().map(|text| ResolveError::new(ResolveErrorKind::UndefinedNonDefault, text)));
    for text in warnings {
        diagnostics.warn(format_args!("{text}"));
    }
    for text in reports {
        // GNU ld reports it as it would an error, and writes the output.
        diagnostics.recovered_error(format_args!("{text}"));
    }
}

/// Diagnose references only after COMDAT selection and section garbage collection.
pub fn diagnose_live_undefined<'link>(
    par: &bald_par::Par,
    diagnostics: &bald_args_diagnostics::Diagnostics,
    resolution: &mut Resolution<'link>,
    inputs: UndefinedDiagnosticInputs<'_, 'link>,
) -> Result<()> {
    let refused = [Unresolved::ReportAll, Unresolved::IgnoreInSharedLibs].contains(&inputs.unresolved);
    let rules = CandidateRules {
        relocatable: inputs.relocatable,
        ld_lld: inputs.ld_lld,
        versions_bind: inputs.ld_lld || inputs.pic || inputs.shared,
        reports_imports: inputs.shared && inputs.undef_action != UndefAction::Fail && (inputs.no_undefined || refused),
    };
    let candidates = undefined_candidates(
        &resolution.globals,
        (&resolution.undefined, resolution.undefined_tail),
        &resolution.start_stop_defined,
        &rules,
    );
    let mut errors = Vec::new();
    if let Err(error) =
        bald_dso_selection_policy::required::check(inputs.require_defined, resolution, false, |_| false, diagnostics)
    {
        errors.push(ResolveError::other(error));
    }
    let inputs_ld_lld = inputs.ld_lld;
    diagnose_undefined(
        par,
        diagnostics,
        candidates,
        &resolution.globals,
        &resolution.file_globals,
        inputs,
        &mut resolution.strong_dynamic_references,
        &mut errors,
    );
    if !errors.is_empty() {
        return Err(bald_error::resolution(diagnostics.undefined_errors(errors, inputs_ld_lld)));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn diagnostics_require_an_actual_origin() {
        use DiagnosticOrigin::{Expression, File};
        let from_reference = DiagnosticOrigin::from_reference;
        let original = FileId::from_usize_unchecked(7);
        assert_eq!(from_reference(StrongReference::Forced, None), None);
        assert_eq!(from_reference(StrongReference::Forced, Some(7)), Some(File(original)));
        assert_eq!(from_reference(StrongReference::File(original), Some(1)), Some(File(original)));
        assert_eq!(from_reference(StrongReference::Expression, Some(1)), Some(Expression));
    }
}
