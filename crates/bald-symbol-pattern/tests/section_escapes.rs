use bald_symbol_pattern::Pattern;

#[test]
fn gnu_section_selectors_treat_backslashes_as_literal_bytes() {
    for (pattern, matched, missed) in [
        (r".text.\*", r".text.\q", ".text.*"),
        (r".text.\?", r".text.\q", ".text.?"),
        (r".q?*\[", r".q-\[", ".q-["),
        (r".q\b", r".q\b", ".qb"),
    ] {
        let section = Pattern::parse_section_bytes(pattern.as_bytes(), false).unwrap();
        assert!(section.matches(matched.as_bytes()), "{pattern} {matched}");
        assert!(!section.matches(missed.as_bytes()), "{pattern} {missed}");
        let version = Pattern::parse_bytes(pattern.as_bytes(), false).unwrap();
        assert!(version.matches(missed.as_bytes()), "{pattern} {missed}");
    }
}

/// GNU ld matches the text after a pattern's literal prefix with `fnmatch`,
/// escapes on: a backslash in a bracket class escapes the next byte.
#[test]
fn gnu_section_selectors_escape_inside_fnmatch_text() {
    for (pattern, matched, missed) in [
        (r".s.[a\-c]", ".s.-", ".s.b"),
        (r".s.[a\-c]", ".s.c", r".s.\"),
        (r".s.[\]]", ".s.]", r".s.\"),
        (r".s.[!\]]", ".s.a", ".s.]"),
        (r".s?\", "", r".s.\"),
        (r"*\", r".s.\", ".s."),
        (r".s\.*", r".s\.a", ".s.a"),
    ] {
        let section = Pattern::parse_section_bytes(pattern.as_bytes(), false).unwrap();
        assert!(matched.is_empty() || section.matches(matched.as_bytes()), "{pattern} {matched}");
        assert!(!section.matches(missed.as_bytes()), "{pattern} {missed}");
    }
}
