#![cfg(kani)]

pub mod backtrace;

use anyhow::Result;
use bald_args_diagnostics::Diagnostics;
use bald_args_macho::MachoArgs;
use bald_args_package_metadata::parse_package_metadata;
use bald_args_pe::PeArgs;
use bald_args_script::read_symbol_list;
use bald_args_state::{
    CommonState, DiagnosticsState, ElfDynamicState, ElfLayoutState, ElfLinkState, InputScope, OptimizationState,
    ParseState,
};
use bald_args_targets::TargetOption;
use bald_args_values::push_defsym;
use std::mem::ManuallyDrop;
use std::path::PathBuf;

// Compile the production dispatcher in this test crate to reach its private
// -z handler without changing the linker's visibility or hot path.
#[allow(dead_code, reason = "only the -z handler is under verification")]
mod core {
    include!("../src/core.rs");

    pub(super) fn keyword(
        diag: &bald_args_diagnostics::Diagnostics,
        word: &str,
        state: &mut State<'_, '_>,
    ) -> Result<()> {
        z_option(diag, word, state)
    }
}

const PAIRS: [(&str, &str); 2] = [("lrodata-after-bss", "nolrodata-after-bss"), ("pac-plt", "nopac-plt")];

pub fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
    panic!("a supported keyword formatted a diagnostic")
}

pub fn unexpected_warning(_: &Diagnostics, _: std::fmt::Arguments<'_>) {
    panic!("a supported ELF keyword issued a warning")
}

// A PAC request can occur before, between or after the other restrictions.
fn targets(before: bool, after: bool, pac: Option<u8>) -> ([TargetOption; 3], usize) {
    let first = before.then_some(TargetOption::ForceBti);
    let second = after.then_some(TargetOption::PauthReport);
    let entry = pac.map(|_| TargetOption::PacPlt);
    let ordered = match pac {
        Some(0) => [entry, first, second],
        Some(1) => [first, entry, second],
        _ => [first, second, entry],
    };
    let mut list = [TargetOption::PacPlt; 3];
    let mut count = 0;
    for item in ordered.into_iter().flatten() {
        list[count] = item;
        count += 1;
    }
    (list, count)
}

#[kani::proof]
#[kani::unwind(20)]
#[kani::stub(Diagnostics::warn, unexpected_warning)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, backtrace::unexpected_trace)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
fn layout_keyword_preserves_target_restrictions() {
    check::<true>();
}

#[kani::proof]
#[kani::unwind(12)]
#[kani::stub(Diagnostics::warn, unexpected_warning)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, backtrace::unexpected_trace)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
fn pac_keyword_changes_only_its_own_target_restriction() {
    check::<false>();
}

fn check<const LAYOUT: bool>() {
    let mut parsed = ManuallyDrop::new(ParseState::default());
    let parsed = &mut *parsed;
    parsed.set_lld(true, Vec::new());
    assert!(!parsed.elf_layout.args.control.lrodata_after_bss && !parsed.elf_link.z.flags.cet.pac_plt);
    assert!(parsed.elf_link.args.target_options.is_empty());
    let (layout, pac): (bool, bool) = kani::any();
    parsed.elf_layout.args.control.lrodata_after_bss = layout;
    parsed.elf_link.z.flags.cet.pac_plt = pac;
    // Include the active PAC restriction at any position among two distinct
    // unrelated target restrictions, either of which may be absent.
    let before: bool = kani::any();
    let after: bool = kani::any();
    let position = kani::any_where(|n: &u8| *n < 3);
    let (old, n) = targets(before, after, pac.then_some(position));
    parsed.elf_link.args.target_options = Vec::from(old);
    parsed.elf_link.args.target_options.truncate(n);
    let enabled: bool = kani::any();
    let mut state = core::State {
        input_position: 0,
        input_group: 0,
        input: InputScope::new(&mut parsed.input, &mut parsed.input_stack),
        common: &mut parsed.common,
        diagnostics: &mut parsed.diagnostics,
        elf_dynamic: &mut parsed.elf_dynamic,
        elf_layout: &mut parsed.elf_layout,
        elf_link: &mut parsed.elf_link,
        macho: &mut parsed.macho,
        optimization: &mut parsed.optimization,
        pe: &mut parsed.pe,
    };
    let diag = Diagnostics::default();
    let action = ManuallyDrop::new(match (LAYOUT, enabled) {
        (true, true) => core::keyword(&diag, PAIRS[0].0, &mut state),
        (true, false) => core::keyword(&diag, PAIRS[0].1, &mut state),
        (false, true) => core::keyword(&diag, PAIRS[1].0, &mut state),
        (false, false) => core::keyword(&diag, PAIRS[1].1, &mut state),
    });
    assert!(action.is_ok());
    assert!(parsed.elf_link.ignored_z.is_empty());
    assert_eq!(parsed.elf_layout.args.control.lrodata_after_bss, if LAYOUT { enabled } else { layout });
    assert_eq!(parsed.elf_link.z.flags.cet.pac_plt, if LAYOUT { pac } else { enabled });
    let expected_slot = if LAYOUT { pac.then_some(position) } else { enabled.then_some(2) };
    let (expected, len) = targets(before, after, expected_slot);
    assert!(parsed.elf_link.args.target_options.as_slice() == &expected[..len]);
    if LAYOUT {
        kani::cover!(before && after && pac && layout && !enabled);
        kani::cover!(!pac && !layout && enabled);
    } else {
        kani::cover!(before && after && pac && position == 1 && !enabled);
        kani::cover!(before && after && !pac && enabled);
    }
}
