//! Print the options that the parser reads from a command, for verification/argument_stage.py. The first argument has names,
//! separated by commas, for which the version script and the dynamic list are asked. The rest is the command. Each line is
//! a word and its fields, separated by tabs.
use bald_args_common::EntryPoint;
use bald_args_elf::{Bsymbolic, BuildId, HashStyle, OutputKind, SectionOrder, UndefAction};
use bald_version_script::ExportVersion;
use std::io::Write;
use std::ops::ControlFlow;

fn main() {
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    let words: Vec<String> = std::env::args().skip(1).collect();
    let Some((names, command)) = words.split_first() else { return };
    let diagnostics = bald_args_diagnostics::Diagnostics::default();
    let (program, command) = match command {
        [flag, name, rest @ ..] if flag == "--driver" => (name.as_str(), rest),
        _ => ("ld.bfd", command),
    };
    let program = Some(std::ffi::OsStr::new(program));
    let parsed = bald_test_support_par::par(|par| {
        bald_args::parse_with_diagnostics_and_program(par, &diagnostics, command.iter().map(String::as_str), program)
    });
    let args = match parsed {
        Ok(ControlFlow::Continue(args)) => args,
        Ok(ControlFlow::Break(_)) => return,
        Err(error) => {
            writeln!(out, "refused\t{}", format!("{error:#}").replace(['\n', '\t'], " ")).unwrap();
            return;
        }
    };
    let (common, layout, linking, dynamic) = (&args.common, &args.elf.layout, &args.elf.linking, &args.elf.dynamic);
    let kind = args.elf.output_kind;
    let flags = &linking.z_flags;
    let mut say = |word: &str, fields: &[&str]| writeln!(out, "{word}\t{}", fields.join("\t")).unwrap();
    let kind_name = match kind {
        OutputKind::Executable => "exec",
        OutputKind::Pie => "pie",
        OutputKind::Shared => "shared",
        OutputKind::Relocatable => "relocatable",
    };
    say("kind", &[kind_name]);
    if layout.dynamic_linker_given {
        say("loader", &[&layout.dynamic_linker]);
    }
    if let Some(name) = &common.soname {
        say("soname", &[name]);
    }
    if let EntryPoint::CommandLine(name) = &common.entry {
        say("entry", &[name]);
    }
    say("init", &[common.init.as_deref().unwrap_or("_init")]);
    say("fini", &[linking.fini.as_deref().unwrap_or("_fini")]);
    for name in &dynamic.undefined {
        say("undefined", &[&String::from_utf8_lossy(name.as_bytes())]);
    }
    for name in &dynamic.require_defined {
        say("required", &[name]);
    }
    for path in &common.rpath {
        say("path", &[path]);
    }
    for (tag, values) in [
        (0x6fff_fefc_u64, &dynamic.audit),
        (0x6fff_fefb, &dynamic.depaudit),
        (0x7fff_ffff, &dynamic.filter),
        (0x7fff_fffd, &dynamic.auxiliary),
    ] {
        for value in values {
            say("tag", &[&tag.to_string(), value]);
        }
    }
    let build_id = layout.build_id.as_ref().map(|id| match id {
        BuildId::Hash(hash) => *hash as usize,
        BuildId::Hex(bytes) => bytes.len(),
        BuildId::Uuid(bytes) => bytes.len(),
    });
    if let Some(size) = build_id {
        say("build-id", &[&size.to_string()]);
    }
    for (word, number) in [
        ("page", Some(layout.max_page_size.unwrap_or(4096))),
        ("stack", Some(flags.stack_size.unwrap_or(0))),
        ("flags-1", Some(flags.dt_flags_1)),
        ("base", common.image_base),
    ] {
        if let Some(number) = number {
            say(word, &[&number.to_string()]);
        }
    }
    // A dynamic list alone says which names stay open to other modules.
    let binding = match (dynamic.bsymbolic, dynamic.dynamic_list_symbolic) {
        (_, true) | (Bsymbolic::All, false) => "all",
        (Bsymbolic::Off, false) => "none",
        // If the command names what stays open, the flag for data is off, and all other names are bound.
        (Bsymbolic::Functions, false) if !dynamic.dynamic_data => "all",
        (Bsymbolic::NonWeakFunctions, false) if !dynamic.dynamic_data => "non-weak",
        (Bsymbolic::Functions, false) => "functions",
        (Bsymbolic::NonWeak, false) => "non-weak",
        (Bsymbolic::NonWeakFunctions, false) => "non-weak-functions",
    };
    say("binding", &[binding]);
    let functions_only = matches!(dynamic.bsymbolic, Bsymbolic::Functions | Bsymbolic::NonWeakFunctions);
    // With these bindings, the flag only says that data stays open to other modules, and the list tells whether it is exported.
    let lists_data =
        dynamic.dynamic_list.as_ref().is_some_and(|list| list.matches(b"", true) && !list.matches(b"", false));
    let unresolved = linking.unresolved;
    // With `-w`, GNU ld hides errors, too, and the link goes on.
    let fails = linking.undef_action == UndefAction::Fail
        || linking.undef_action == UndefAction::Warn && common.fatal_warnings && !common.no_warnings;
    let checks_libraries =
        unresolved.checks_shlib_undefined(kind, linking.allow_shlib_undefined, linking.report_shlib_undefined);
    for (word, value) in [
        ("lld", linking.ld_lld),
        ("new-tags", !dynamic.legacy_rpath),
        ("now", layout.now),
        ("relro", layout.relro),
        ("relr", layout.pack_relative_relocs),
        ("gnu-hash", layout.hash_style != HashStyle::Sysv),
        ("sysv-hash", layout.hash_style != HashStyle::Gnu),
        ("frame-header", layout.eh_frame_hdr && !layout.eh_frame_hdr_implied),
        ("gc", layout.gc_sections),
        ("export-all", linking.export_dynamic),
        ("keep-exported", linking.gc_keep_exported),
        ("export-data", if functions_only { lists_data } else { dynamic.dynamic_data }),
        ("marked", linking.ld_lld && dynamic.bsymbolic == Bsymbolic::All),
        ("strict-versions", dynamic.no_undefined_version),
        ("checks-objects", fails && unresolved.checks_object_undefined(kind, linking.no_undefined)),
        ("checks-libraries", fails && checks_libraries),
        ("origin", flags.dt_flags & 1 != 0),
        ("ibt", flags.cet.ibt || flags.cet.force_ibt),
        ("shstk", flags.cet.shstk),
        ("copies", !flags.no_copy_reloc),
        ("weak-null", flags.symbols.dynamic_undefined_weak == Some(false)),
        ("retpoline", flags.cet.retpoline_plt),
        ("multiple", common.allow_multiple_def || common.no_warnings),
        ("unique", linking.gnu_unique),
        ("lone", flags.gnu_flags_1 & 1 != 0),
    ] {
        say(word, &[if value { "1" } else { "0" }]);
    }
    if let Some(executable) = layout.execstack {
        say("stack-code", &[if executable { "1" } else { "0" }]);
    }
    if args.elf.script.script_sections.is_some() {
        say("script", &["1"]);
    }
    for (name, value) in &dynamic.defsyms {
        say("value", &[name, &value.cast_signed().to_string()]);
    }
    for (name, target) in &dynamic.defsym_aliases {
        say("alias", &[name, target]);
    }
    for name in &linking.ignore_unresolved {
        say("ignored", &[name]);
    }
    for name in &dynamic.wrap {
        say("wraps", &[name]);
    }
    for name in &dynamic.exclude_libs {
        say("excludes", &[name]);
    }
    match layout.section_order {
        SectionOrder::SortByName => say("order", &["name"]),
        SectionOrder::SortByAlignment => say("order", &["alignment"]),
        SectionOrder::Input | SectionOrder::Reverse | SectionOrder::Shuffle(_) | SectionOrder::ShuffleMatching(_) => {}
    }
    for name in names.split(',') {
        if let Some(script) = &dynamic.version_script {
            match script.classify(name.as_bytes()) {
                None => say("hides", &[name]),
                Some(ExportVersion::Base) => {}
                Some(ExportVersion::Node(node)) => {
                    if let Some(version) = script.nodes()[node].name().filter(|version| !version.is_empty()) {
                        say("versions", &[name, &String::from_utf8_lossy(version)]);
                    }
                }
            }
        }
        if dynamic.dynamic_list.as_ref().is_some_and(|list| list.matches(name.as_bytes(), false)) {
            say("listed", &[name]);
        }
    }
}
