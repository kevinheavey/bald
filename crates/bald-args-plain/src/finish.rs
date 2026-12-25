//! What the parser does for GNU ld with the state after the last word.
use bald_args_common::{CommonArgs, IcfArg, Input};
use bald_args_output_mode::OutputMode;
use bald_args_state::{CommonState, ElfDynamicState, ZOptions};
use bald_script_name::Name;
use std::path::PathBuf;

/// Add the entry point to the undefined names, except for `-r` and for a shared
/// library without `-e` or ENTRY. `address` says that `-e` gives a number, and
/// `replaced` that a script without ENTRY replaces the default one, which looks
/// up `start` without adding it.
pub fn require_entry(common: &CommonState<'_>, dynamic: &mut ElfDynamicState, address: bool, replaced: bool) {
    let entry = &common.args.entry;
    if address || common.mode.relocatable() || !entry.requested() && (common.mode.shared() || replaced) {
        return;
    }
    let name = entry.as_bytes();
    if !name.is_empty() && !listed(&dynamic.args.undefined, name) {
        dynamic.args.undefined.push(Name::from(name));
    }
}

fn listed(names: &[Name], name: &[u8]) -> bool {
    let mut at = 0;
    while at < names.len() {
        if names[at].as_bytes() == name {
            return true;
        }
        at += 1;
    }
    false
}

/// The options that all formats share, as the link gets them.
pub fn common_args<'arg>(
    args: CommonArgs<'arg>,
    mode: &OutputMode,
    z: &ZOptions,
    (inputs, lib_dirs): (Vec<Input<'arg>>, Vec<PathBuf>),
    (output_name, time_trace): (PathBuf, Option<PathBuf>),
    icf: IcfArg,
    threads: Option<usize>,
) -> CommonArgs<'arg> {
    CommonArgs {
        inputs,
        lib_dirs,
        output_name,
        strip_all: args.strip_all || z.no_section_headers,
        icf,
        threads,
        time_trace,
        shared: mode.shared(),
        relocatable: mode.relocatable(),
        allow_multiple_def: z.multiple_definitions.allowed(),
        ..args
    }
}
