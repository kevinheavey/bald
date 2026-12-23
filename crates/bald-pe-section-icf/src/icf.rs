use crate::IcfOptions;
use bald_coff::CoffObject;
use bald_pe_comdat::Comdat;
use bald_pe_icf_types::Target;
use bald_pe_section_gc::gc;
use bald_pe_write_types::InputSectionRef;
use rustc_hash::FxHashMap;
#[expect(clippy::too_many_arguments, reason = "the link's parallelism and the ICF inputs")]
pub fn fold_reusing<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    roles: &[Vec<Option<Comdat<'a>>>],
    kept: &[Vec<bool>],
    shared_definitions: Option<gc::Definitions<'a>>,
    unique: Option<&[Vec<bool>]>,
    phase: &mut dyn FnMut(&str),
    options: IcfOptions<'_>,
    entry_thunks: &[(InputSectionRef, (InputSectionRef, u32))],
) -> FxHashMap<InputSectionRef, InputSectionRef> {
    let Some(mut candidates) =
        bald_pe_icf_candidates::build_reusing(par, objects, roles, kept, unique, phase, options.reuse)
    else {
        return FxHashMap::default();
    };
    let targets = bald_pe_icf_targets::resolve(
        par,
        objects,
        roles,
        kept,
        shared_definitions,
        &mut candidates,
        phase,
        options.command_absolute_values,
        options.imports,
    );
    // An ARM64EC function folds with one whose entry thunk is the same, as
    // its unwind data does: they are part of what the function is.
    let bald_pe_icf_types::Candidates { ids, nodes, .. } = &mut candidates;
    let id = |input: InputSectionRef| ids[input.object().index()][input.section().index()].get();
    for &(function, (thunk, value)) in entry_thunks {
        if let Some(function) = id(function) {
            let thunk = id(thunk).map_or(Target::Section(thunk, value), |id| Target::Candidate(id, value));
            nodes[function as usize].children.push(thunk);
        }
    }
    bald_pe_icf_refine::fold_reusing(
        par,
        &candidates.nodes,
        &targets,
        candidates.classes,
        candidates.uniform_alignment,
        |input| {
            bald_coff_types::align_of_characteristics(
                objects[input.object().index()].sections[input.section().index()].characteristics,
            )
        },
        phase,
        options.reuse,
    )
}
