//! The undefined names that can make Bald refuse a link.
use bald_input_types::GlobalId;
use bald_resolve_types::{Definition, DynamicSource, Global, LostCopy, RANK_UNDEF, StrongReference};

/// The options that decide which undefined names need a definition.
pub struct CandidateRules {
    pub relocatable: bool,
    pub ld_lld: bool,
    /// The output cannot leave an unprovided version requirement to the loader.
    pub versions_bind: bool,
    /// Report ordinary imports of a shared library, as warnings.
    pub reports_imports: bool,
}

pub type Candidate = (GlobalId, Option<StrongReference>, u8);

/// The names that nothing defines and that a reference would need, among
/// `undefined` and the globals from `tail` on.
pub fn undefined_candidates(
    globals: &[Global<'_>],
    (undefined, tail): (&[GlobalId], usize),
    markers: &[GlobalId],
    rules: &CandidateRules,
) -> Vec<Candidate> {
    let mut candidates = Vec::new();
    for global in undefined {
        add_candidate(globals, markers, rules, global.index(), &mut candidates);
    }
    for index in tail..globals.len() {
        add_candidate(globals, markers, rules, index, &mut candidates);
    }
    candidates
}

fn add_candidate(
    globals: &[Global<'_>],
    markers: &[GlobalId],
    rules: &CandidateRules,
    index: usize,
    candidates: &mut Vec<Candidate>,
) {
    let global = &globals[index];
    if !needs_definition(global, rules) {
        return;
    }
    let id = GlobalId::from_usize_unchecked(index);
    if !(rules.relocatable && markers.contains(&id)) {
        candidates.push((id, global.strong_ref(), global.visibility));
    }
}

fn needs_definition(global: &Global<'_>, rules: &CandidateRules) -> bool {
    if global.rank != RANK_UNDEF {
        return false;
    }
    let weak = matches!(global.def, Definition::WeakUndef);
    // Shared output may retain an ordinary import while reporting it as a warning.
    let import = matches!(global.def, Definition::Dynamic { source, .. } if source == DynamicSource::UNRESOLVED);
    if !weak && !(import && rules.reports_imports) {
        return false;
    }
    let strong = global.strong_ref().is_some();
    if global.lost_copy == LostCopy::Weak && (rules.ld_lld || !strong) {
        return false;
    }
    // GNU non-PIE executables may resolve an unprovided weak version to zero.
    // Other output personalities require a version provider.
    strong || weak && rules.versions_bind && bald_byte_search::find(b'@', global.name()).is_some()
}
