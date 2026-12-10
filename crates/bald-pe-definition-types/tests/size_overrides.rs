#![cfg(kani)]

use bald_pe_definition_types::{DefinitionSize, ModuleDefinition, override_sizes};

#[kani::proof]
fn definition_sizes_apply_each_present_component_under_the_selected_driver_policy() {
    let previous: (u64, u64) = kani::any();
    let definition: Option<(u64, Option<u64>)> = kani::any();
    let gnu: bool = kani::any();
    let (mut reserve, mut commit) = previous;
    override_sizes(definition, &mut reserve, &mut commit, gnu);

    // BFD distinguishes an absent field from a present zero. lld-link
    // forwards a component from the definition only when it is nonzero.
    let apply = |part: Option<u64>, old| match part {
        None => old,
        Some(0) if !gnu => old,
        Some(value) => value,
    };
    assert_eq!(reserve, apply(definition.map(|pair| pair.0), previous.0));
    assert_eq!(commit, apply(definition.and_then(|pair| pair.1), previous.1));
    kani::cover!(gnu && previous.0 != 0 && definition == Some((0, Some(8192))));
    kani::cover!(!gnu && previous.1 != 0 && definition == Some((32768, Some(0))));
}

type Size = Option<(u64, Option<u64>)>;

fn prior() -> (DefinitionSize, Size, Size) {
    let image: Size = kani::any();
    if let Some((reserve, Some(commit))) = image
        && kani::any()
    {
        (DefinitionSize::InheritedCommit(reserve, commit), Some((reserve, None)), image)
    } else {
        (image.map(Into::into).unwrap_or_default(), image, image)
    }
}

#[kani::proof]
#[kani::unwind(4)]
fn later_gnu_definition_replaces_only_the_size_pairs_it_declares() {
    let (stack, declared_stack, image_stack) = prior();
    let (heap, declared_heap, image_heap) = prior();
    let second_stack: Size = kani::any();
    let second_heap: Size = kani::any();
    let mut first = ModuleDefinition { stack, heap, ..Default::default() };
    let second = ModuleDefinition {
        stack: second_stack.map(Into::into).unwrap_or_default(),
        heap: second_heap.map(Into::into).unwrap_or_default(),
        ..Default::default()
    };
    first.merge(second);
    assert_eq!(first.stack.declared(), second_stack.or(declared_stack));
    assert_eq!(first.heap.declared(), second_heap.or(declared_heap));
    let resolved = |older: Size, newer: Size| {
        let (reserve, commit) = newer.or(older)?;
        Some((reserve, commit.or(older.and_then(|size| size.1))))
    };
    assert_eq!(first.stack.image(), resolved(image_stack, second_stack));
    assert_eq!(first.heap.image(), resolved(image_heap, second_heap));
    kani::cover!(
        image_stack == Some((42, Some(0))) && declared_stack == Some((42, None)) && second_stack == Some((0, None))
    );
    kani::cover!(second_stack.is_none() && second_heap == Some((0, Some(0))));
}
