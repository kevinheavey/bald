//! ELF LLD diagnoses conflicting output requests in checkOptions order.
use bald_args_common::IcfArg;
use bald_args_state::ParseState;

const FILTER: &str = "-F may not be used without -shared";
const AUXILIARY: &str = "-f may not be used without -shared";
const LIMIT: &str = "too many errors emitted, stopping now (use --error-limit=0 to see all errors)";

/// The settings that LLD's `checkOptions` compares with the output kind.
struct Requests {
    shared: bool,
    partial: bool,
    pie: bool,
    filter: bool,
    auxiliary: bool,
    gdb_index: bool,
    folding: bool,
    export_dynamic: bool,
}

fn requests(state: &ParseState<'_>) -> Requests {
    let mode = state.common.mode;
    Requests {
        shared: mode.shared(),
        partial: mode.relocatable(),
        pie: mode.pie(),
        filter: !state.elf_dynamic.args.filter.is_empty(),
        auxiliary: !state.elf_dynamic.args.auxiliary.is_empty(),
        gdb_index: state.diagnostics.args.gdb_index,
        folding: state.common.icf.mode() != IcfArg::None,
        export_dynamic: state.elf_link.args.export_dynamic,
    }
}

/// Diagnostics on lines of their own, and LLD's notice after `limit` of them. Zero is no limit.
struct Report {
    text: String,
    count: usize,
    limit: usize,
}

impl Report {
    fn add(&mut self, active: bool, line: &str) {
        if !active || self.limit != 0 && self.count > self.limit {
            return;
        }
        if self.count != 0 {
            self.text.push('\n');
        }
        self.count += 1;
        if self.limit != 0 && self.count > self.limit {
            self.text.push_str(LIMIT);
            return;
        }
        self.text.push_str(line);
    }
}

/// LLD reports a missing input before it compares any options.
fn message(missing_input: bool, r: &Requests, limit: usize) -> String {
    if missing_input { String::from("no input files") } else { conflicts(r, limit) }
}

fn conflicts(r: &Requests, limit: usize) -> String {
    let mut report = Report { text: String::new(), count: 0, limit };
    report.add(r.shared && r.pie, "-shared and -pie may not be used together");
    report.add(!r.shared && r.filter, FILTER);
    report.add(!r.shared && r.auxiliary, AUXILIARY);
    report.add(r.partial && r.shared, "-r and -shared may not be used together");
    report.add(r.partial && r.gdb_index, "-r and --gdb-index may not be used together");
    report.add(r.partial && r.folding, "-r and --icf may not be used together");
    report.add(r.partial && r.pie, "-r and -pie may not be used together");
    report.add(r.partial && (r.shared || r.export_dynamic), "-r and --export-dynamic may not be used together");
    report.text
}

pub fn finish_options(state: &mut ParseState<'_>, gnu_pe: bool, linking: bool) -> anyhow::Result<()> {
    state.finish_options().map_err(|why| error(state, gnu_pe, linking, why))
}

pub fn resolve(state: &ParseState<'_>, gnu_pe: bool) -> anyhow::Result<bald_args_elf::OutputKind> {
    state.common.mode.resolve(state.macho.uses_macho_options()).map_err(|why| error(state, gnu_pe, false, why))
}

#[cold]
pub fn error(state: &ParseState<'_>, gnu_pe: bool, linking: bool, original: &'static str) -> anyhow::Error {
    if !super::is_elf_lld(state, gnu_pe) {
        return anyhow::Error::msg(original);
    }
    let missing = linking && !super::has_link_inputs(state);
    let text = message(missing, &requests(state), state.diagnostics.args.error_limit);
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
