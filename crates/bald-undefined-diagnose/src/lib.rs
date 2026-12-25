//! Reports names that nothing defines, after section garbage collection.
use anyhow::Result;
use bald_args_diagnostics::{ResolveError, ResolveErrorKind};
use bald_args_elf::{UndefAction, Unresolved};
use bald_input_types::{FileRef, GlobalId};
use bald_resolve_types::{Definition, Global, RANK_UNDEF, Resolution, visibility_name};
use bald_undefined_collect::candidates::{Candidate, CandidateRules, undefined_candidates};
use verdict::{DiagnosticOrigin, Name, Policy, Uses, Verdict, judge};

mod verdict;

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
    // LLD reports each symbol where it is first referenced. The references are
    // added once the shown errors are known: a source line needs its whole
    // file's line table.
    let mut failures = Vec::new();
    let place = |index| locations.get(&index).and_then(|sites| sites.sites.iter().min().copied());
    let (mut gnu_pending, mut gnu_hidden) = (Vec::new(), Vec::new());
    let lines = bald_undefined_references::lines::LineCache::new(inputs.ld_lld);
    let references = |sites| {
        let symbol = |name: &[u8]| diagnostics.symbol(name).into();
        bald_undefined_references::lld_references(inputs.files, (sites, &lines), symbol)
    };
    let policy = Policy {
        ld_lld: inputs.ld_lld,
        gc_sections: inputs.gc_sections,
        shared: inputs.shared,
        unresolved: inputs.unresolved,
        action: inputs.undef_action,
    };
    for (index, reference, visibility) in candidates {
        let global = &globals[index.index()];
        // A --defsym alias may have defined this name after classification.
        if global.rank != RANK_UNDEF {
            continue;
        }
        let live_file = referenced.get(&index).copied();
        let name = Name {
            visibility,
            versioned: bald_byte_search::find(b'@', global.name()).is_some(),
            ignored: inputs.ignore_unresolved.iter().any(|name| name.as_bytes() == global.name()),
        };
        let uses = Uses { live: live_file, discarded: discarded_references.contains(&index) };
        let (origin, action) = match judge(&policy, &name, &uses, reference) {
            Verdict::Accepted => continue,
            Verdict::Dropped => {
                strong_dynamic_references.extend(matches!(global.def, Definition::WeakUndef).then_some(index));
                continue;
            }
            Verdict::Unrooted(file) => {
                errors.push(ResolveError::other(format!(
                    "undefined symbol: {}\n>>> referenced by {}",
                    diagnostics.symbol(global.name()),
                    inputs.files[file].name
                )));
                continue;
            }
            Verdict::Undefined { origin, action } => (origin, action),
        };
        let sites = locations.get(&index);
        let mut listed = None;
        if visibility != 0 {
            // lld: "undefined hidden symbol: p" and who refers to it; GNU ld:
            // "hidden symbol `p' isn't defined".
            let (kind, name) = (visibility_name(visibility), diagnostics.symbol(global.name()));
            // GNU ld says nothing of a name defined in a section it leaves out, if nothing uses it.
            if !inputs.ld_lld && live_file.is_none() && defined_in_excluded(inputs.files, global.name()) {
                continue;
            }
            let text = if !inputs.ld_lld {
                // After the references, as GNU ld has it.
                gnu_pending.extend(
                    sites.into_iter().flat_map(|s| s.sites.iter().enumerate()).map(|(n, &site)| (site, n, index, 0)),
                );
                gnu_hidden.push(format!("{kind} symbol `{name}' isn't defined"));
                continue;
            } else if let Some(sites) = sites.filter(|_| action != UndefAction::Fail) {
                format!("undefined {kind} symbol: {name}{}", references(sites))
            } else if let Some(sites) = sites {
                listed = Some(sites);
                format!("undefined {kind} symbol: {name}")
            } else if let DiagnosticOrigin::File(file) = origin {
                format!("undefined {kind} symbol: {name}\n>>> referenced by {}", inputs.files[file.index()].name)
            } else {
                format!("undefined {kind} symbol: {name}")
            };
            if action == UndefAction::Fail {
                failures.push((place(index), ResolveError::new(ResolveErrorKind::UndefinedNonDefault, text), listed));
            } else {
                warnings.push(text);
            }
            continue;
        }
        let referenced_by = match origin {
            DiagnosticOrigin::Expression => "linker script expression",
            DiagnosticOrigin::File(file) => inputs.files[file.index()].name,
        };
        let text = match (inputs.ld_lld, origin, sites) {
            (true, DiagnosticOrigin::File(_), Some(sites)) if action == UndefAction::Fail => {
                listed = Some(sites);
                format!("undefined symbol: {}", diagnostics.symbol(global.name()))
            }
            (true, DiagnosticOrigin::File(_), Some(sites)) => {
                format!("undefined symbol: {}{}", diagnostics.symbol(global.name()), references(sites))
            }
            (false, DiagnosticOrigin::File(_), Some(sites)) => {
                let bucket = match action {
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
        match action {
            UndefAction::Fail => failures.push((place(index), ResolveError::other(text), listed)),
            UndefAction::Warn => warnings.push(text),
            UndefAction::ReportOnly => reports.push(text),
        }
    }
    warnings.sort();
    reports.sort();
    if inputs.ld_lld {
        failures.sort_by(|(a, left, _), (b, right, _)| (a.is_none(), a, left).cmp(&(b.is_none(), b, right)));
    }
    let limit = diagnostics.error_limit();
    for (_, mut error, listed) in failures {
        if let Some(sites) = listed.filter(|_| limit == 0 || errors.len() < limit) {
            error.message.push_str(&references(sites));
        }
        errors.push(error);
    }
    // GNU ld reports in reference order, with an `in function` line only
    // when the function changes from the last reference it reported.
    gnu_pending.sort_unstable_by_key(|&(site, ordinal, ..)| (site, ordinal));
    let mut last = None;
    // Errors past the limit are only counted.
    let all_errors = limit != 0 && gnu_pending.iter().all(|&(.., bucket)| bucket == 0);
    for (site, ordinal, index, bucket) in gnu_pending {
        if all_errors && errors.len() >= limit {
            errors.push(ResolveError::other(String::new()));
            continue;
        }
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
