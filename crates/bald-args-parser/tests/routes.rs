//! `bald_args_plain::words::front` takes the start of a GNU command line past the
//! other handlers. Both routes must read every word alike.
mod spellings;

use bald_args_common::InputKind;
use bald_args_diagnostics::Diagnostics;
use bald_args_parser::parse_options;
use bald_args_plain::words::front;
use bald_args_state::ParseState;
use std::{collections::BTreeSet, ops::ControlFlow};

/// What the words of `bald-args-plain` can change, and what the handlers before it could.
fn seen(state: &ParseState<'_>) -> String {
    let (common, layout, link, dynamic) = (&state.common, &state.elf_layout, &state.elf_link, &state.elf_dynamic);
    let inputs: Vec<_> = state
        .input
        .inputs
        .iter()
        .map(|i| {
            let name = match &i.kind {
                InputKind::Lib(name) => format!("-l{name}"),
                kind @ (InputKind::File(_)
                | InputKind::NativeFile(_)
                | InputKind::ScriptFile(_)
                | InputKind::Framework(_)) => format!("{:?}", kind.file_path()),
            };
            let scope = (i.direct, i.as_needed, i.copy_needed, i.whole_archive, i.link_static, i.binary, i.lazy);
            (name, scope, i.weak, i.group, i.script_applied)
        })
        .collect();
    let input = &state.input;
    let scope = (input.as_needed, input.copy_needed, input.whole_archive, input.link_static, input.group());
    let rest = (input.lld_options, &input.default_dirlist, state.input_stack.len(), &input.lib_dirs);
    let mode = (common.mode.lld(), common.mode.pie(), common.mode.relocatable(), common.mode.resolve(false));
    let shared = (common.mode.shared(), common.args.pe_dll_option, &common.args.output, common.args.output_explicit);
    let kept = (
        common.args.strip_all,
        common.args.strip_debug,
        common.args.discard_locals,
        format!("{:?}", common.args.temporaries),
        &common.args.soname,
        common.args.fatal_warnings,
        common.generic_ppc,
    );
    let sections = (
        layout.args.gc_sections,
        layout.args.eh_frame_hdr,
        layout.eh_frame_hdr_explicit,
        format!("{:?}", layout.args.hash_style),
        &layout.args.dynamic_linker,
        layout.args.dynamic_linker_given,
        layout.static_mode,
        layout.lld_nmagic,
        format!("{:?}", layout.args.magic),
    );
    let z = &link.z;
    let z = (
        (z.now, z.relro, z.relro_explicit, z.execstack, z.no_section_headers, z.pack_relative_relocs),
        (z.keep_text_section_prefix, z.flags.no_combreloc, z.flags.no_copy_reloc, z.flags.notext, z.flags.nognustack),
        (z.flags.dynamic_rela, z.flags.symbols.dynamic_undefined_weak, z.flags.symbols.start_stop_gc),
    );
    let targets = (format!("{:?}", link.args.target_options), &link.ignored_z, link.args.relocatable_constructors);
    let plugins = (&link.args.plugin, &link.args.plugins, &link.args.plugin_opts, &link.args.lld_driver_plugin);
    let ignored: Vec<_> = state.relink_ignored_args.iter().collect();
    let undefined: Vec<_> = dynamic.args.undefined.iter().map(|name| name.to_vec()).collect();
    let macho = &state.macho;
    let macho = (macho.static_executable, macho.bundle, macho.no_pie, macho.pie, macho.demangle, macho.optimize);
    let emulation = (
        state.optimization.args.emulation,
        state.optimization.args.osabi,
        state.optimization.args.merge_sections,
        &state.optimization.emulation_error,
        state.optimization.args.arm.bare_metal,
        state.pe.machine,
        state.pe.lld_link,
    );
    format!(
        "{inputs:?}\n{scope:?} {rest:?}\n{mode:?} {shared:?}\n{kept:?}\n{sections:?} {:?} {:?}\n{z:?}\n{targets:?} {plugins:?} \
         {ignored:?} {undefined:?}\n{macho:?}\n{emulation:?}",
        layout.build_id, common.args.entry
    )
}

fn outcome(words: &[&str]) -> String {
    let diagnostics = Diagnostics::default();
    diagnostics.silence();
    let selected = bald_args_pe_gnu::ParserDriver::select(Some("ld.bfd".as_ref()), &[], false, None);
    let target = bald_args_parse_macho::dylib_versions::Target::Options;
    match parse_options(
        (&diagnostics, &mut Vec::new()),
        (None, Default::default(), selected),
        Default::default(),
        None,
        None,
        None,
        (words, target, None),
    ) {
        Ok(ControlFlow::Continue(state)) => format!("{}\nwarnings: {}", seen(&state), diagnostics.warnings()),
        Ok(ControlFlow::Break(_)) => "information".into(),
        Err(error) => format!("{error:#}"),
    }
}

#[test]
fn both_routes_read_every_word_alike() {
    let mut words = spellings::gnu();
    words.extend(
        [
            "",
            "-",
            "--",
            "a=b.o",
            "-L",
            "-L=x",
            "-Lx=y",
            "-l:a.o",
            "-l=x",
            "-ox=y",
            "-o=x",
            "-O",
            "-O0",
            "-O1",
            "-O2",
            "-O3",
            "-O4",
            "-plugin-opt=-fresolution=",
            "-plugin-opt=-fresolution=/tmp/ccA.res",
        ]
        .map(str::to_owned),
    );
    let mut differ = BTreeSet::new();
    for word in &words {
        let joined = ["=x", "=", "x", "=x=y"].map(|value| format!("{word}{value}"));
        for word in std::iter::once(word).chain(&joined) {
            for next in ["a.o", "now", "text", "unknown", "elf_x86_64", "aarch64linux", "-Bstatic", ""] {
                for line in [
                    &["first.o", word.as_str(), next, "-Bdynamic", "last.o"][..],
                    &["--push-state", word, next, "-r", "--pop-state", "-z", "norelro"],
                    &["first.o", word],
                ] {
                    // `front` does not know -g, which does nothing.
                    let general = [&["-g"], line].concat();
                    if outcome(line) != outcome(&general) {
                        differ.insert(format!("{line:?}"));
                    }
                }
            }
        }
    }
    let shown: Vec<_> = differ.iter().take(40).cloned().collect();
    assert!(differ.is_empty(), "{} lines differ:\n{}", differ.len(), shown.join("\n"));
}

#[test]
fn a_compiler_needs_no_other_handler() {
    let words = [
        ["-z", "relro", "--hash-style=gnu", "--build-id", "--eh-frame-hdr", "-m", "elf_x86_64"],
        ["-pie", "-dynamic-linker", "/lib64/ld-linux-x86-64.so.2", "-o", "a.out", "crt1.o", "-L/usr/lib"],
        ["main.o", "-lgcc", "--as-needed", "-lgcc_s", "--no-as-needed", "-lc", "crtn.o"],
    ]
    .concat();
    assert_eq!(front(&words, &mut ParseState::default()), words.len());
    assert_eq!(front(&["-g", "main.o"], &mut ParseState::default()), 0);
}

/// GCC names a new resolution file in every link, which is no reason to link
/// again. The same word as another option's value is.
#[test]
fn only_the_option_for_a_resolution_file_is_ignored_in_a_relink() {
    const FILE: &str = "-plugin-opt=-fresolution=/tmp/ccA.res";
    let ignored = |words: &[&str]| {
        let mut state = ParseState::default();
        assert_eq!(front(words, &mut state), words.len());
        bald_args_pe_gnu::switch::note_resolution_files(words, &state.elf_link.args, &mut state.relink_ignored_args);
        state.relink_ignored_args.iter().count()
    };
    assert_eq!(ignored(&["-plugin", "p.so", FILE, "main.o"]), 1);
    assert_eq!(ignored(&["-plugin", "p.so", FILE, "-plugin", "q.so", FILE]), 2);
    assert_eq!(ignored(&["-o", FILE, "main.o"]), 0);
    assert_eq!(ignored(&["-plugin", "p.so", FILE, "-o", FILE]), 0);
}
