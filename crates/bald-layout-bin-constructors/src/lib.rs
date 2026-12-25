//! The order of constructor sections in GNU mode.

#![forbid(unsafe_code)]

use bald_input_types::InputSectionId;
use bald_layout_bin_names::InitPriority;
use bald_layout_merge_types::OutputSectionId;

/// The inputs of each of these output sections with their priorities, in the order of `inputs`.
#[inline(always)]
pub fn inputs_of_each(
    outputs: &[OutputSectionId],
    inputs: &[InputSectionId],
    output_of: impl Fn(InputSectionId) -> Option<OutputSectionId>,
    priority: impl Fn(InputSectionId, OutputSectionId) -> InitPriority,
) -> Vec<Vec<(InputSectionId, InitPriority)>> {
    let mut each = vec![Vec::new(); outputs.len()];
    for &input in inputs {
        let Some(output) = output_of(input) else {
            continue;
        };
        let Some(at) = outputs.iter().position(|&other| other == output) else {
            continue;
        };
        each[at].push((input, priority(input, output)));
    }
    each
}

/// GNU targets are only .init_array and .fini_array. Unsorted default
/// priorities keep the input order. `names` compares the names of two inputs.
pub fn sort_gnu_inits(
    sort_names: bool,
    contribs: &mut [(InputSectionId, InitPriority)],
    names: impl Fn(InputSectionId, InputSectionId) -> std::cmp::Ordering,
) {
    let compare = |&(a, pa): &(InputSectionId, InitPriority), &(b, pb): &(InputSectionId, InitPriority)| {
        gnu_order(pa, pb, sort_names, || names(a, b)).then_with(|| a.cmp(&b))
    };
    if contribs.iter().any(|&(_, p)| p.gnu_compare(p).is_none()) {
        bald_layout_script_input_order::tree_order(contribs, compare);
    } else {
        contribs.sort_by(compare);
    }
}
/// GNU ld's order of two constructor sections. Equal ones keep the input
/// order. Reading the names is slow, so only ties need `names`.
#[inline(always)]
fn gnu_order(
    a: InitPriority,
    b: InitPriority,
    sort_names: bool,
    names: impl FnOnce() -> std::cmp::Ordering,
) -> std::cmp::Ordering {
    use std::cmp::Ordering::Equal;
    match a.gnu_compare(b) {
        Some(Equal) if !sort_names && a == InitPriority::GNU_DEFAULT => Equal,
        Some(Equal) | None => names(),
        Some(order) => order,
    }
}

#[cfg(test)]
mod tests {
    use super::{InitPriority, sort_gnu_inits};
    use bald_input_types::InputSectionId;
    use bald_layout_bin_names::init_priority;

    #[test]
    fn ties_go_by_name_and_defaults_by_place() {
        let names: [&[u8]; 6] =
            [b".init_array", b".init_array.101", b".ctors", b".init_array.00101", b".init_array.7", b".init_array"];
        let name = |id: InputSectionId| names[id.file().index()];
        let mut inputs: Vec<(InputSectionId, InitPriority)> = (0..names.len())
            .map(|file| {
                let id = InputSectionId::from_usize_unchecked(file, 1);
                (id, init_priority(name(id), b".init_array", false))
            })
            .collect();
        sort_gnu_inits(false, &mut inputs, |a, b| name(a).cmp(name(b)));
        let order: Vec<usize> = inputs.iter().map(|(id, _)| id.file().index()).collect();
        assert_eq!(order, [4, 3, 1, 0, 2, 5]);
    }
}
