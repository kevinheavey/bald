use super::{DefinitionOrigin, ModuleDefinition, append_definition_directives, merge_definition};

fn add(current: &mut Option<ModuleDefinition>, explicit: bool, directive: &str) {
    let origin = if explicit { DefinitionOrigin::DefOption } else { DefinitionOrigin::Positional };
    let mut directives = Vec::with_capacity(2);
    directives.push(directive.to_owned());
    let next = ModuleDefinition { directives, ..Default::default() };
    merge_definition(current, next, origin, true);
}

#[kani::proof]
#[kani::unwind(3)]
fn definition_origin_controls_merged_section_directives() {
    let (first, last, a, b): (bool, bool, bool, bool) = kani::any();
    let mut merged = None;
    let x = if a { "/section:x,W" } else { "/section:x,R" };
    let y = match (kani::any::<bool>(), b) {
        (false, false) => "/section:x,R",
        (false, true) => "/section:x,W",
        (true, false) => "/section:y,R",
        (true, true) => "/section:y,W",
    };
    add(&mut merged, first, x);
    add(&mut merged, last, y);
    let mut command = Vec::with_capacity(2);
    append_definition_directives(&mut command, merged.as_ref());
    // Appending a definition with no section directives must preserve earlier entries.
    append_definition_directives(&mut command, Some(&ModuleDefinition::default()));
    let count = usize::from(first) + usize::from(last);
    assert!(command.len() == count);
    let check = |index: usize, expected: &str| {
        let actual = command[index].as_bytes();
        assert!(actual.len() == expected.len());
        assert!(actual[9] == expected.as_bytes()[9]);
        assert!(actual[11] == expected.as_bytes()[11]);
    };
    if first {
        check(0, x);
    }
    if last {
        check(count - 1, y);
    }
    kani::cover!(first && !last && !a && b, "explicit read survives positional write");
    kani::cover!(!first && last && a && !b, "explicit read follows positional write");
    kani::cover!(first && last && a != b, "two explicit directives keep order");
    kani::cover!(count == 0, "positional directives ignored");
    std::mem::forget(merged);
    std::mem::forget(command);
}
