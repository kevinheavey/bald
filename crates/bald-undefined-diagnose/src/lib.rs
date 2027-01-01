//! Reports names that nothing defines, after section garbage collection.
use anyhow::Result;
use bald_args_diagnostics::ResolveError;
use bald_args_elf::{UndefAction, Unresolved};
use bald_input_types::{FileRef, GlobalId};
use bald_resolve_types::{Definition, Global, RANK_UNDEF, Resolution, visibility_name};
use bald_undefined_collect::candidates::{Candidate, CandidateRules, undefined_candidates};
use messages::{Context, Messages, Undefined, conclude, hidden, ordinary, unrooted};
use verdict::{Name, Policy, Uses, Verdict, judge};

mod messages;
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

// The common case has no exceptions. Skip its hash lookup entirely.
fn ignored_names(names: &[String]) -> Option<rustc_hash::FxHashSet<&[u8]>> {
    if names.is_empty() { None } else { Some(names.iter().map(|name| name.as_bytes()).collect()) }
}

fn ignores(names: &Option<rustc_hash::FxHashSet<&[u8]>>, name: &[u8]) -> bool {
    match names {
        Some(set) => set.contains(name),
        None => false,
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
    let context = Context {
        diagnostics,
        files: inputs.files,
        globals,
        lines: bald_undefined_references::lines::LineCache::new(inputs.ld_lld),
        ld_lld: inputs.ld_lld,
        excluded: std::cell::OnceCell::new(),
    };
    let ignored = ignored_names(inputs.ignore_unresolved);
    let policy = Policy {
        ld_lld: inputs.ld_lld,
        gc_sections: inputs.gc_sections,
        shared: inputs.shared,
        unresolved: inputs.unresolved,
        action: inputs.undef_action,
    };
    let mut messages = Messages::default();
    for (index, reference, visibility) in candidates {
        let global = &globals[index.index()];
        // A --defsym alias may have defined this name after classification.
        if global.rank != RANK_UNDEF {
            continue;
        }
        let live = referenced.get(&index).copied();
        let name = Name {
            visibility,
            versioned: bald_byte_search::find(b'@', global.name()).is_some(),
            ignored: ignores(&ignored, global.name()),
        };
        let uses = Uses { live, discarded: discarded_references.contains(&index) };
        match judge(&policy, &name, &uses, reference) {
            Verdict::Accepted => {}
            Verdict::Dropped => {
                if matches!(global.def, Definition::WeakUndef) {
                    strong_dynamic_references.push(index);
                }
            }
            Verdict::Unrooted(file) => errors.push(unrooted(&context, global, file)),
            Verdict::Undefined { origin, action } => {
                let sites = locations.get(&index);
                let undefined = Undefined { index, global, sites, live: live.is_some(), origin, action };
                if visibility != 0 {
                    hidden(&context, undefined, visibility_name(visibility), &mut messages);
                } else {
                    ordinary(&context, undefined, &mut messages);
                }
            }
        }
    }
    conclude(&context, messages, errors);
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
