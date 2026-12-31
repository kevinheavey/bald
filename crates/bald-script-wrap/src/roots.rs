use bald_script_expr::Assign;
use bald_script_name::Name;
use rustc_hash::FxHashSet;

fn names_of(wrap: &[String]) -> FxHashSet<&[u8]> {
    wrap.iter().map(String::as_bytes).collect()
}

/// LLD wraps option roots for symbol liveness after archive extraction.
pub fn wrap_roots(mut roots: Vec<Name>, wrap: &[String], lld: bool) -> Vec<Name> {
    if lld && !wrap.is_empty() {
        let wrap = names_of(wrap);
        for root in &mut roots {
            if wrap.contains(root.as_bytes()) {
                *root = format!("__wrap_{root}").into();
            } else if let Some(name) = root.strip_prefix(b"__real_")
                && wrap.contains(name)
            {
                *root = name.into();
            }
        }
    }
    roots
}

// Keep one buffer for the whole walk. Clone a PROVIDE name only if its
// expression actually refers to a wrapped symbol.
fn assignment_reads<'a>(
    assign: &'a Assign,
    wrap: &FxHashSet<&[u8]>,
    names: &mut Vec<&'a [u8]>,
    roots: &mut Vec<(Name, Option<Name>)>,
) {
    assign.expr.value_refs(names);
    for name in names.drain(..) {
        if wrap.contains(name) {
            roots.push((name.into(), assign.provide.then(|| assign.name.clone())));
        }
    }
}

/// Original script reads enter LLD's symbol table before wrap redirection.
pub fn original_reads(
    sections: Option<&bald_script_sections::Sections>,
    aliases: &[(String, String)],
    wrap: &[String],
    roots: &mut Vec<(Name, Option<Name>)>,
) {
    if !wrap.is_empty() {
        section_reads(sections, aliases, &names_of(wrap), &mut Vec::new(), roots);
    }
}

fn section_reads<'a>(
    sections: Option<&'a bald_script_sections::Sections>,
    aliases: &[(String, String)],
    wrap: &FxHashSet<&[u8]>,
    names: &mut Vec<&'a [u8]>,
    roots: &mut Vec<(Name, Option<Name>)>,
) {
    let mut refs = Vec::new();
    let mut conditional = Vec::new();
    if let Some(sections) = sections {
        for region in sections.regions() {
            region.origin.value_refs(&mut refs);
            region.length.value_refs(&mut refs);
        }
        for phdr in sections.phdrs() {
            if let Some(expr) = &phdr.at {
                expr.value_refs(&mut refs);
            }
        }
        for command in sections.commands() {
            use bald_script_sections::{Command, SecCommand};
            match command {
                Command::Assign(assign) => assignment_reads(assign, wrap, names, &mut conditional),
                Command::Assert(expr, _) => expr.value_refs(&mut refs),
                Command::Output(output) => {
                    for expr in [&output.addr, &output.align, &output.subalign, &output.at].into_iter().flatten() {
                        expr.value_refs(&mut refs);
                    }
                    for command in &output.body {
                        match command {
                            SecCommand::Assign(assign) => assignment_reads(assign, wrap, names, &mut conditional),
                            SecCommand::Data(data) => data.expr.value_refs(&mut refs),
                            SecCommand::Input(_) | SecCommand::Fill(_) => {}
                        }
                    }
                }
                Command::Discard(_) => {}
            }
        }
    }
    for name in refs.into_iter().chain(aliases.iter().map(|(_, target)| target.as_bytes())) {
        if wrap.contains(name) {
            roots.push((name.into(), None));
        }
    }
    // Data, assertions and aliases precede assignment reads, even if the
    // assignment appeared earlier in the script.
    roots.extend(conditional);
}

pub fn original_implicit(
    script: &bald_input_script::ImplicitScript,
    wrap: &[String],
    roots: &mut Vec<(Name, Option<Name>)>,
) {
    if wrap.is_empty() {
        return;
    }
    let wrap = &names_of(wrap);
    let mut names = Vec::new();
    section_reads(script.sections.as_ref(), &[], wrap, &mut names, roots);
    for assignment in &script.assignments {
        assignment_reads(assignment, wrap, &mut names, roots);
    }
}
