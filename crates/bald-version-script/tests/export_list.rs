//! A mapped export list in rustc's shape takes a parallel path that skips
//! tokens; it must parse exactly as the token parser does, and every other
//! shape must reach the token parser.
use bald_script_bytes::ScriptText;
use bald_version_script::VersionScript;

fn names(count: usize, legacy: bool) -> Vec<String> {
    (0..count)
        .map(|index| {
            if legacy {
                format!("_ZN4core3ptr{index}drop_in_place$LT$alloc..vec..Vec$LT$u8$GT$$GT$17h{index:016x}E")
            } else {
                format!("_RNvMs{index}_NtCs{index:08}_5crate{}4name", "x".repeat(index % 97))
            }
        })
        .collect()
}

fn body(names: &[String], line_end: &str) -> String {
    names.iter().map(|name| format!("    {name};{line_end}")).collect()
}

/// The token parser's script and the mapped (fast-path) script, as text.
fn both(text: &str, lld: bool) -> (Result<String, String>, Result<String, String>) {
    assert!(text.len() >= 1 << 20, "too small to be mapped");
    let file = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(file.path(), text).unwrap();
    let bytes = ScriptText::read(file.path()).unwrap();
    assert!(bytes.keep().is_some());
    let show = |script: bald_error_core::Result<VersionScript>| {
        script.map(|script| format!("{script:?}")).map_err(|error| error.to_string())
    };
    let tokens = show(VersionScript::parse_bytes_with(text.as_bytes(), lld));
    let mapped = show(VersionScript::check_syntax_owned(bytes, lld).and_then(|checked| checked.into_script(lld)));
    (tokens, mapped)
}

#[test]
fn mapped_export_lists_parse_as_tokens_do() {
    let v0 = names(30_000, false);
    let legacy = names(20_000, true);
    let mut keywords = names(25_000, false);
    keywords.extend(["local", "global", "extern", "a.b", "_$x", "x9"].map(String::from));
    let scripts = [
        format!("{{\n  global:\n{}\n  local:\n    *;\n}};\n", body(&v0, "\n")),
        format!("{{\n  global:\n{}\n  local:\n    *;\n}};\n", body(&legacy, "\n")),
        format!("{{ global:{}local:*;}};", body(&keywords, " ")),
        format!("{{\r\n  global:\r\n{}  local:\r\n    *;\r\n}};\r\n", body(&v0, "\r\n")),
        format!("{{\n  global:\n{}}};\n", body(&v0, "\n")),
        format!("  {{global :{} local : * ; }} ;  ", body(&v0, "\t")),
        format!("{{ global:{}last   ; local: *; }};", body(&v0, "\n")),
        // Empty names between separators must reach the token parser.
        format!("{{ global:{};after; local: *; }};", body(&v0, "\n")),
        format!("{{ global:{}   ;after; local: *; }};", body(&v0, "\n")),
        // Shapes the fast path declines.
        format!("{{\n  global:\n{}    glob_*;\n  local:\n    *;\n}};\n", body(&v0, "\n")),
        format!("{{\n  global:\n    /* note */\n{}  local:\n    *;\n}};\n", body(&v0, "\n")),
        format!("V1 {{\n  global:\n{}  local:\n    *;\n}};\n", body(&v0, "\n")),
        format!("{{\n  global:\n{}    9digit;\n  local:\n    *;\n}};\n", body(&v0, "\n")),
        format!("{{\n  global:\n{}  local:\n    hidden;\n}};\n", body(&v0, "\n")),
        format!("{{\n  global::\n{}  local:\n    *;\n}};\n", body(&v0, "\n")),
        format!("{{\n  global:\n{}  local:\n    *;\n}}\n", body(&v0, "\n")),
        format!("{{\n  global:\n{}    missing\n  local:\n    *;\n}};\n", body(&v0, "\n")),
        format!("{{\n  global:\n{}  local:\n    *;\n}};\n{{ global: more; }};\n", body(&v0, "\n")),
    ];
    for (_index, text) in scripts.iter().enumerate() {
        for lld in [false, true] {
            let (tokens, mapped) = both(text, lld);
            assert_eq!(tokens, mapped, "script {_index}, lld {lld}");
        }
    }
}

#[test]
fn mapped_names_own_their_bytes_until_the_last_clone_drops() {
    let prefix = "{ global:\n";
    let file = tempfile::NamedTempFile::new().unwrap();
    let text = format!("{prefix}first;\n{} local: *; }};", body(&names(20_000, false), "\n"));
    std::fs::write(file.path(), text).unwrap();
    let bytes = ScriptText::read(file.path()).unwrap();
    let ScriptText::Mapped(map) = &bytes else { panic!("expected a mapped export list") };
    let owner = std::sync::Arc::downgrade(map);
    let first = bytes[prefix.len()..].as_ptr();
    let parsed = VersionScript::check_syntax_owned(bytes, true).unwrap().into_script(true).unwrap();
    let retained = parsed.clone();
    drop(parsed);
    let name = retained.exact_global(0, 0).unwrap().0;
    assert_eq!(name.as_ptr(), first);
    assert_eq!(name, b"first");
    drop(retained);
    assert!(owner.upgrade().is_none());
}

#[test]
fn cuts_in_the_same_long_name_leave_the_next_names_in_order() {
    // Every interior cut lands in the long name, so all splits must
    // coalesce immediately after its semicolon.
    let long = "x".repeat(1 << 20);
    let text = format!("{{ global: first; {long}; a; b; last; local: *; }};");
    let file = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(file.path(), text).unwrap();
    let ScriptText::Mapped(map) = ScriptText::read(file.path()).unwrap() else { panic!("expected a mapped list") };
    let script = bald_symbol_pattern::text::Segment::new(map);
    let (globals, _) = bald_version_script_lex::export_list::parse(&script, true).unwrap();
    let names = ["first", &long, "a", "b", "last"];
    assert_eq!(globals.len(), names.len());
    for (pattern, name) in globals.iter().zip(names) {
        let bytes = pattern.exact_name().unwrap();
        assert_eq!(bytes, name.as_bytes());
        assert!(script.bytes().as_ptr_range().contains(&bytes.as_ptr()));
    }
}

#[test]
fn rejecting_a_glob_releases_all_export_runs() {
    let file = tempfile::NamedTempFile::new().unwrap();
    let half = body(&names(10_000, false), "\n");
    for parts in [["glob_*;", &half, &half], [&half, "glob_*;", &half], [&half, &half, "glob_*;"]] {
        let text = format!("{{ global:\n{} local: *; }};", parts.join(" "));
        std::fs::write(file.path(), text).unwrap();
        let ScriptText::Mapped(map) = ScriptText::read(file.path()).unwrap() else { panic!("expected a mapped list") };
        let owner = std::sync::Arc::downgrade(&map);
        let script = bald_symbol_pattern::text::Segment::new(map);
        assert!(bald_version_script_lex::export_list::parse(&script, true).is_none());
        drop(script);
        assert!(owner.upgrade().is_none());
    }
}

#[test]
fn mapped_exports_can_be_parsed_inside_a_blocking_initializer() {
    let names = names(20_000, false);
    let text = format!("{{ global: {} local: *; }};", body(&names, "\n"));
    let file = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(file.path(), text).unwrap();
    let bytes = ScriptText::read(file.path()).unwrap();
    assert!(bytes.keep().is_some());
    let cell = bald_par::Once::new();
    let script =
        cell.get_or_init(|| VersionScript::check_syntax_owned(bytes, true).unwrap().into_script(true).unwrap());
    assert_eq!(script.global_count(0), names.len());
    for (index, name) in names.iter().enumerate() {
        assert_eq!(script.exact_global(0, index).unwrap().0, name.as_bytes());
    }
}
