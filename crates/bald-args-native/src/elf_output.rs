//! ELF LLD diagnoses conflicting output requests in checkOptions order.
use bald_args_common::IcfArg;
use bald_args_state::ParseState;

const FILTER: &str = "-F may not be used without -shared";
const AUXILIARY: &str = "-f may not be used without -shared";
const LIMIT: &str = "too many errors emitted, stopping now (use --error-limit=0 to see all errors)";

pub fn report(state: &ParseState<'_>, linking: bool, mut emit: impl FnMut(&'static str)) {
    if linking && !super::has_link_inputs(state) {
        emit("no input files");
        return;
    }
    let mode = state.common.mode;
    let (shared, partial, pie) = (mode.shared(), mode.relocatable(), mode.pie());
    let limit = state.diagnostics.args.error_limit;
    let mut emitted = 0;
    for (active, message) in [
        (shared && pie, "-shared and -pie may not be used together"),
        (!shared && !state.elf_dynamic.args.filter.is_empty(), FILTER),
        (!shared && !state.elf_dynamic.args.auxiliary.is_empty(), AUXILIARY),
        (partial && shared, "-r and -shared may not be used together"),
        (partial && state.diagnostics.args.gdb_index, "-r and --gdb-index may not be used together"),
        (partial && state.common.icf.mode() != IcfArg::None, "-r and --icf may not be used together"),
        (partial && pie, "-r and -pie may not be used together"),
        (partial && (shared || state.elf_link.args.export_dynamic), "-r and --export-dynamic may not be used together"),
    ] {
        if active {
            if limit != 0 && emitted == limit {
                emit(LIMIT);
                break;
            }
            emit(message);
            emitted += 1;
        }
    }
}

pub fn finish_options(state: &mut ParseState<'_>, gnu_pe: bool, linking: bool) -> anyhow::Result<()> {
    state.finish_options().map_err(|why| error(state, gnu_pe, linking, why))
}

pub fn resolve(state: &ParseState<'_>, gnu_pe: bool) -> anyhow::Result<bald_args_elf::OutputKind> {
    state.common.mode.resolve(state.macho.uses_macho_options()).map_err(|why| error(state, gnu_pe, false, why))
}

#[cold]
fn error(state: &ParseState<'_>, gnu_pe: bool, linking: bool, original: &'static str) -> anyhow::Error {
    if !super::is_elf_lld(state, gnu_pe) {
        return anyhow::Error::msg(original);
    }
    let mut text = String::new();
    report(state, linking, |message| {
        if !text.is_empty() {
            text.push('\n');
        }
        text.push_str(message);
    });
    if text.is_empty() { anyhow::Error::msg(original) } else { anyhow::Error::msg(text) }
}

pub fn check_gnu_filtees(s: &ParseState<'_>) -> std::result::Result<(), &'static str> {
    bald_elf_error_policy::check_filtees(
        s.common.mode.shared(),
        &s.elf_dynamic.args.filter,
        &s.elf_dynamic.args.auxiliary,
        None,
    )
}
