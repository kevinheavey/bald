use super::{
    CommonState, DiagnosticsState, ElfLayoutState, InputState, PathBuf, Result, SectionOrder, bail,
    parse_compress_rule, parse_u64, read_symbol_list,
};
use bald_args_brackets::Bracket;
use bald_args_elf::ElfOnlyOption;

pub(super) struct State<'state, 'arg> {
    pub input: &'state mut InputState<'arg>,
    pub common: &'state mut CommonState<'arg>,
    pub diagnostics: &'state mut DiagnosticsState,
    pub elf_layout: &'state mut ElfLayoutState,
}

pub(super) fn handle<'arg, I: Iterator<Item = &'arg str>>(
    diagnostics: &bald_args_diagnostics::Diagnostics,
    arg: &str,
    argv: &mut I,
    state: State<'_, 'arg>,
) -> Result<bool> {
    let layout = &mut state.elf_layout.args;
    let reports = &mut state.diagnostics.args;
    let mut next = |flag: &str| bald_args_values::required_value(argv, flag);
    match arg {
        "--no-rosegment" => {
            layout.rosegment = false;
            layout.control.gnu_rosegment = false;
        }
        "--rosegment" => {
            layout.rosegment = true;
            layout.control.gnu_rosegment = !state.common.mode.lld();
        }
        "--ignore-data-address-equality" => layout.ignore_data_address_equality = true,
        "--apply-dynamic-relocs" => layout.content.apply_dynamic_relocs = Some(true),
        "--no-apply-dynamic-relocs" => layout.content.apply_dynamic_relocs = Some(false),
        // lld's self-check that applied addends match their dynamic
        // relocations; bald writes them from one value, so it has nothing to check.
        "--check-dynamic-relocations" | "--no-check-dynamic-relocations" if state.common.mode.lld() => {}
        "--zero-to-bss" => layout.content.zero_to_bss = true,
        "--relocatable-merge-sections" => layout.content.relocatable_merge_sections = true,
        "--discard-section" => {
            let name = next(arg)?.to_string();
            let names = &mut layout.content.discard_sections;
            if !names.contains(&name) {
                names.push(name);
            }
            layout.content.explicit_elf_option = Some(ElfOnlyOption::DiscardSection);
        }
        "--no-discard-section" => {
            let name = next(arg)?;
            layout.content.discard_sections.retain(|n| n != name);
            layout.content.explicit_elf_option = Some(ElfOnlyOption::NoDiscardSection);
        }
        "--warn-symbol-ordering" => layout.warn_symbol_ordering = true,
        "--no-warn-symbol-ordering" => layout.warn_symbol_ordering = false,
        "--section-ordering-file" => {
            let path = next(arg)?;
            section_ordering(state.common, state.elf_layout, path)?;
        }
        s if s.starts_with("--section-ordering-file=") => {
            section_ordering(state.common, state.elf_layout, &s["--section-ordering-file=".len()..])?;
        }
        "--symbol-ordering-file" => {
            layout.symbol_order_file = true;
            layout.symbol_order = read_symbol_list(
                &mut state.common.args.aux_files,
                state.common.args.chroot.as_deref(),
                next(arg)?,
                &mut state.common.aux_hash,
                false,
            )?
        }
        s if s.starts_with("--symbol-ordering-file=") => {
            layout.symbol_order_file = true;
            layout.symbol_order = read_symbol_list(
                &mut state.common.args.aux_files,
                state.common.args.chroot.as_deref(),
                &s["--symbol-ordering-file=".len()..],
                &mut state.common.aux_hash,
                false,
            )?
        }
        // Deliberately disturb the order of input sections within their
        // output section: what a build does to find code that depends on
        // a layout nothing promised.
        "--reverse-sections" => layout.section_order = SectionOrder::Reverse,
        "--shuffle-sections" if state.common.mode.lld() => shuffle(next(arg)?, state.elf_layout, true)?,
        "--shuffle-sections" => layout.section_order = SectionOrder::Shuffle(0),
        s if s.starts_with("--shuffle-sections=") => {
            shuffle(&s["--shuffle-sections=".len()..], state.elf_layout, state.common.mode.lld())?
        }
        // --compress-sections=<glob>=<zlib|zstd|none>: the general form
        // of --compress-debug-sections. Last matching rule wins, as in
        // lld.
        s if s.starts_with("--compress-sections=") => {
            layout.compress_rules.push(parse_compress_rule(diagnostics, &s["--compress-sections=".len()..])?)
        }
        "--compress-sections" => layout.compress_rules.push(parse_compress_rule(diagnostics, next(arg)?)?),
        // These diagnostics write separate reports without changing the output.
        "--time-trace" => {
            state.common.time_trace.set_name("");
        }
        s if s.starts_with("--time-trace=") => {
            state.common.time_trace.set_name(&s["--time-trace=".len()..]);
        }
        "--time-trace-file" => {
            state.common.time_trace.set_name(next(arg)?);
        }
        s if s.starts_with("--time-trace-file=") => {
            state.common.time_trace.set_name(&s["--time-trace-file=".len()..]);
        }
        "--time-trace-granularity" => {
            state.common.args.time_trace_granularity =
                trace_granularity(next(arg)?, state.common.llvm_grammar || state.common.mode.lld())?;
        }
        s if s.starts_with("--time-trace-granularity=") => {
            state.common.args.time_trace_granularity = trace_granularity(
                &s["--time-trace-granularity=".len()..],
                state.common.llvm_grammar || state.common.mode.lld(),
            )?;
        }
        "--print-archive-stats" => reports.print_archive_stats = bald_driver_options::report_path(next(arg)?),
        s if s.starts_with("--print-archive-stats=") => {
            reports.print_archive_stats = bald_driver_options::report_path(&s["--print-archive-stats=".len()..])
        }
        "--print-dependencies" | "-print-dependencies" => reports.print_dependencies = true,
        "--why-extract" => reports.why_extract = bald_driver_options::report_path(next(arg)?),
        s if s.starts_with("--why-extract=") => {
            reports.why_extract = bald_driver_options::report_path(&s["--why-extract=".len()..])
        }
        "--print-symbol-counts" => {
            reports.print_symbol_counts = Some(PathBuf::from(next(arg)?));
            layout.content.explicit_elf_option = Some(ElfOnlyOption::PrintSymbolCounts);
        }
        s if s.starts_with("--print-symbol-counts=") => {
            reports.print_symbol_counts = Some(PathBuf::from(&s["--print-symbol-counts=".len()..]));
            layout.content.explicit_elf_option = Some(ElfOnlyOption::PrintSymbolCounts);
        }
        "--separate-debug-file" => state.diagnostics.separate_debug_file.set_name(""),
        s if s.starts_with("--separate-debug-file=") => {
            state.diagnostics.separate_debug_file.set_name(&s["--separate-debug-file=".len()..]);
        }
        "--repro" | "-repro" => state.common.repro = true,
        // The root was found before parsing began (`bald_chroot::prescan`),
        // so that it covers files named earlier on the line.
        "--chroot" | "-chroot" => {
            next(arg)?;
        }
        // mold's --detach releases the build before writing the separate
        // debug file. bald's .gnu_debuglink CRC is computed from the finished
        // debug image, so the image exists before the main output is final;
        // all a detach could move is its write, whose failure could then no
        // longer be reported. Both spellings describe the same output.
        "--detach" | "-detach" | "--no-detach" | "-no-detach" => {}
        "--reproduce" => state.common.args.reproduce = Some(PathBuf::from(next(arg)?)),
        s if s.starts_with("--reproduce=") => {
            state.common.args.reproduce = Some(PathBuf::from(&s["--reproduce=".len()..]))
        }
        "--gdb-index" => reports.gdb_index = true,
        "--no-gdb-index" => reports.gdb_index = false,
        "--debug-names" => reports.debug_names = true,
        "--no-debug-names" => reports.debug_names = false,
        "--why-live" => reports.why_live.push(next(arg)?.to_string()),
        s if s.starts_with("--why-live=") => reports.why_live.push(s["--why-live=".len()..].to_string()),
        "--detect-odr-violations" => bail!(
            "--detect-odr-violations is not implemented: it compares the debug \
                 info of duplicate definitions, which is a check on the compiler's \
                 output rather than on the link"
        ),
        // --start-lib/--end-lib: the objects between them join the link
        // the way archive members do — only if they resolve something.
        // rustc's lld invocations bracket rlib objects this way.
        "--start-lib" | "--end-lib" => {
            use Bracket::{EndLib, StartLib};
            let bracket = if arg == "--start-lib" { StartLib } else { EndLib };
            state.input.groups.advance(bracket).map_err(anyhow::Error::msg)?;
        }
        // As in GNU ld and lld, both also stop linking against shared
        // libraries from here on (-Bstatic): one unaligned segment is no
        // image for a loader to map.
        "-N" | "--omagic" => {
            bald_args_values::magic_mode::<true, true>(state.elf_layout, state.common.mode.lld());
            state.input.link_static = true;
        }
        "-n" | "--nmagic" => {
            bald_args_values::magic_mode::<false, true>(state.elf_layout, state.common.mode.lld());
            state.input.link_static = true;
        }
        "--no-omagic" => bald_args_values::magic_mode::<true, false>(state.elf_layout, state.common.mode.lld()),
        _ => return Ok(false),
    }
    Ok(true)
}

fn shuffle(value: &str, layout: &mut ElfLayoutState, lld: bool) -> Result<()> {
    let seed = |text: &str| {
        bald_args_spelling::numbers::llvm_signed::<0>(text)
            .map(|n| n as u64)
            .ok_or_else(|| anyhow::anyhow!("--shuffle-sections: bad seed {text}"))
    };
    layout.args.section_order = match value.split_once('=') {
        Some((glob, value)) => {
            if glob.is_empty() {
                bail!("--shuffle-sections: expected nonempty section glob");
            }
            let mut rules = match &layout.args.section_order {
                SectionOrder::ShuffleMatching(rules) => rules.to_vec(),
                SectionOrder::Input
                | SectionOrder::Reverse
                | SectionOrder::Shuffle(_)
                | SectionOrder::SortByName
                | SectionOrder::SortByAlignment => Vec::new(),
            };
            rules.push((glob.into(), seed(value)?));
            SectionOrder::ShuffleMatching(rules.into())
        }
        None if !lld => SectionOrder::Shuffle(seed(value)?),
        None => bail!("--shuffle-sections: expected <section_glob>=<seed>"),
    };
    Ok(())
}

fn trace_granularity(value: &str, llvm: bool) -> Result<u64> {
    if llvm {
        bald_args_spelling::numbers::llvm_signed::<10>(value)
            .map(|v| v as u64)
            .ok_or_else(|| anyhow::anyhow!("--time-trace-granularity: expected a decimal number, got {value}"))
    } else {
        parse_u64(value).map_err(anyhow::Error::msg)
    }
}

fn section_ordering(common: &mut CommonState<'_>, layout: &mut ElfLayoutState, path: &str) -> Result<()> {
    let order = bald_args_script::read_section_ordering(
        &mut common.args.aux_files,
        common.args.chroot.as_deref(),
        path,
        &mut common.aux_hash,
        common.mode.lld(),
    )?;
    layout.args.section_ordering = order.lines;
    layout.args.section_ordering_script = order.script;
    Ok(())
}
