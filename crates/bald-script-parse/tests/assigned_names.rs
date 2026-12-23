use bald_script_sections::{Command, SecCommand, Sections};

/// The names of a script's assignments, against a walk over all of them.
fn check(sections: &Sections) {
    for name in ["a", "b", "c", "d", "e", "f", "g", "__load_start_o", ".", "none"] {
        let name = name.as_bytes();
        let assigned = sections.symbols().iter().any(|(assigned, ..)| *assigned == name);
        assert_eq!(sections.assigns(name), assigned, "{name:?}");
        let reads = |a: &bald_script_expr::Assign| a.name.as_bytes() != name || a.expr.reads_value(name);
        let only = sections.commands().iter().all(|command| match command {
            Command::Assign(a) => reads(a),
            Command::Output(o) => o.body.iter().filter_map(SecCommand::assign).all(reads),
            Command::Discard(_) | Command::Assert(..) => true,
        });
        assert_eq!(sections.assigns_from_itself(name), assigned && only, "{name:?}");
    }
}

#[test]
fn assigned_names_match_a_walk_over_the_assignments() {
    let source = "a = 1; a = a + 1; b = b; PROVIDE(b = b + 2); c = d; PROVIDE(d = DEFINED(d) ? d : 1);\n\
                  SECTIONS { . = 0x1000; .t : { e = .; PROVIDE_HIDDEN(a = 3); f = f; g = DEFINED(g); }\n\
                  OVERLAY : { .o { *(.o) } } __load_start_o = 4; . = . + 1; }";
    let mut sections = bald_script_parse::parse(source).unwrap().sections.unwrap();
    check(&sections);
    // An edit forgets the names of before.
    sections.edit_commands(|commands| commands.remove(0));
    check(&sections);
    sections.edit_commands(|commands| commands.retain(|command| matches!(command, Command::Output(_))));
    check(&sections);
}
