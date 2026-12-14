use super::{DefinitionOrigin, ModuleDefinition, append_definition_directives, merge_definition};

// One decoded SECTIONS directive per input. Leave unrelated output
// metadata empty and reserve space for both directives before merging.
fn add(current: &mut Option<ModuleDefinition>, explicit: bool, write: bool) {
    let origin = if explicit { DefinitionOrigin::DefOption } else { DefinitionOrigin::Positional };
    let mut directives = Vec::with_capacity(2);
    directives.push(if write { "/section:x,W" } else { "/section:x,R" }.to_owned());
    let next = ModuleDefinition { directives, ..Default::default() };
    merge_definition(current, next, origin, true);
}

#[kani::proof]
#[kani::unwind(3)]
fn definition_origin_controls_merged_section_directives() {
    let (first, last, a, b): (bool, bool, bool, bool) = kani::any();
    let mut merged = None;
    add(&mut merged, first, a);
    add(&mut merged, last, b);
    let mut command = Vec::with_capacity(2);
    append_definition_directives(&mut command, merged.as_ref());
    let count = usize::from(first) + usize::from(last);
    assert!(command.len() == count);
    let flag = |write| if write { b'W' } else { b'R' };
    if first {
        assert!(command[0].as_bytes()[11] == flag(a));
    }
    if last {
        assert!(command[usize::from(first)].as_bytes()[11] == flag(b));
    }
    kani::cover!(first && !last && !a && b, "explicit read survives positional write");
    kani::cover!(!first && last && a && !b, "explicit read follows positional write");
    kani::cover!(count == 2 && a != b, "two explicit directives keep order");
    kani::cover!(count == 0, "positional directives ignored");
    std::mem::forget(merged);
}
