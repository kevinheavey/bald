use bald_driver_options::Driver;
#[cfg(kani)]
use bald_driver_options::{
    ProgramDriver,
    scan::{Options, controls},
};

#[cfg(kani)]
mod bounds {
    include!("../src/bounds.rs");
}
#[cfg(kani)]
use bounds::{may_be_owned, value_range};

#[cfg(kani)]
#[kani::proof]
fn one_group_preserves_word_ownership_at_any_command_boundary() {
    let (head, end, arity, word): (usize, usize, usize, usize) = kani::any();
    kani::assume(head < end && head <= word && word < end);
    let group = value_range(head, end, arity);
    // Independent pointwise definition: is this raw position one of the
    // following N words? The subtraction is defined even at usize::MAX.
    assert_eq!(group.contains(&word), word > head && word - head <= arity);
    assert!(group.end > head && group.end <= end);
    assert_eq!(word >= group.end, word - head > arity);
}

// controls() stops the raw slice at the last candidate. Removing a suffix
// can change optional lookahead only at its last head, where zero raw
// operands remain. Thus every head up through the candidate stays visible.
#[cfg(kani)]
#[kani::proof]
fn truncating_a_scan_at_the_last_candidate_preserves_earlier_groups() {
    let (head, cut, end, arity, truncated_arity): (usize, usize, usize, usize, usize) = kani::any();
    kani::assume(head < cut && cut <= end);
    kani::assume(head + 1 == cut || truncated_arity == arity);
    let full = value_range(head, end, arity);
    let prefix = value_range(head, cut, truncated_arity);
    assert_eq!(prefix.start, full.start);
    assert_eq!(prefix.end, full.end.min(cut));
    kani::cover!(full.end > cut);
    kani::cover!(prefix.end < cut);
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(6)]
fn sparse_restart_never_skips_an_owner_at_any_command_position() {
    let (floor, head, cut): (usize, usize, usize) = kani::any();
    kani::assume(floor <= head && head < cut && cut < usize::MAX);
    // Each offset has an independent arity. Heads further back than the
    // largest production schema entry cannot own the word at cut.
    let preceding: [u8; 4] = kani::any();
    let maximum = usize::from(kani::any::<u8>() % 5);
    let owners = |pos| usize::from(preceding[cut - pos - 1]).min(maximum);
    let possible = may_be_owned(floor, cut, maximum, owners);
    let arity = if cut - head <= 4 { owners(head) } else { usize::from(kani::any::<u8>()).min(maximum) };
    if !possible {
        assert!(!value_range(head, cut + 1, arity).contains(&cut));
    }
    kani::cover!(possible);
    kani::cover!(!possible && cut - head == 1);
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(16)]
fn macho_section_creation_shields_every_operand() {
    let words = ["-sectcreate", "--", "--", "--", "-Lreal"];
    let mut options = Options::new(&words, Driver::Macho);
    let (flag, values) = options.next().unwrap();
    assert_eq!(flag, "-sectcreate");
    assert_eq!(values.len(), 3);
    // The arbitrary-length value_range proof checks truncation and resume.
    assert_eq!(words.get(1 + values.len()), Some(&"-Lreal"));
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub(bald_driver_options::scan::operand_count, selection_arity)]
#[kani::unwind(7)]
fn owned_terminators_and_owned_options_do_not_control_the_following_word() {
    let literal: bool = kani::any();
    let owner = if literal { "--" } else { "-o" };
    let args = ["-o", owner, "-w", "--", "-w"];
    let mut flags = controls(&args, || Driver::Elf, |s| s == "-w");
    assert_eq!(flags.next(), Some("-w"));
    assert!(flags.next().is_none());
}

// Isolate selector precedence from the lexical tables. These are the full
// arities for the words used below. The corpus test exhausts the production lookup.
#[allow(dead_code, reason = "called through Kani stubbing")]
fn selection_arity(_: Driver, word: &str, _: Option<&str>) -> usize {
    usize::from(matches!(word.as_bytes(), b"-o" | b"-m"))
}

// The corpus test checks this result against the production classifier
// for every head that can reach the joined spelling lookup in these histories.
#[allow(dead_code, reason = "called through Kani stubbing")]
fn no_joined(_: &str) -> Option<&str> {
    None
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub(bald_driver_options::scan::operand_count, selection_arity)]
#[kani::stub(bald_args_spelling::scan::joined_emulation, no_joined)]
#[kani::unwind(7)]
fn visible_conflicting_selectors_choose_in_driver_order() {
    let (lld, default): (bool, bool) = kani::any();
    let args = ["-m", "i386pe", "-m", "elf"];
    let program = if lld { ProgramDriver::Elf } else { ProgramDriver::Native };
    assert_eq!(bald_driver_options::scan::select_pe(program, &args, default), lld);
    kani::cover!(lld);
    kani::cover!(!lld);
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(16)]
fn native_export_claims_a_switch_looking_symbol() {
    let symbol = if kani::any() { "--" } else { "-m" };
    let words = ["--export", symbol, "entry.o"];
    let (_, values) = Options::new(&words, Driver::Native).next().unwrap();
    assert_eq!(values, &words[1..2]);
}

#[cfg(kani)]
fn check_selector_ownership(claimed: bool) {
    use bald_driver_options::scan::selected_pe_override;
    let (first32, last32): (bool, bool) = kani::any();
    let name = |n| if n { "i386pe" } else { "i386pep" };
    let args = ["-m", name(first32), if claimed { "-o" } else { "input.o" }, "-m", name(last32)];
    let selected = selected_pe_override(ProgramDriver::Native, &args, true);
    assert_eq!(selected, Some(name(if claimed { first32 } else { last32 })));
    kani::cover!(first32 != last32);
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub(bald_driver_options::scan::operand_count, selection_arity)]
#[kani::stub(bald_args_spelling::scan::joined_emulation, no_joined)]
#[kani::unwind(8)]
fn only_an_owned_selector_can_change_the_pe_option_table() {
    check_selector_ownership(true);
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub(bald_driver_options::scan::operand_count, selection_arity)]
#[kani::stub(bald_args_spelling::scan::joined_emulation, no_joined)]
#[kani::unwind(8)]
fn a_later_visible_selector_changes_the_pe_option_table() {
    check_selector_ownership(false);
}

#[test]
fn selector_corpus_arities_match_the_production_lookup() {
    use bald_driver_options::scan::operand_count;
    let words = ["-m", "-o", "input.o", "i386pe", "i386pep", "elf"];
    for driver in [Driver::Elf, Driver::Mingw, Driver::GnuPe, Driver::Native] {
        for word in words {
            for next in words.into_iter().map(Some).chain([None]) {
                assert_eq!(
                    operand_count(driver, word, next),
                    selection_arity(driver, word, next),
                    "{driver:?} {word} {next:?}"
                );
            }
            if word != "-m" {
                assert_eq!(bald_args_spelling::scan::joined_emulation(word), no_joined(word));
            }
        }
    }
}

#[cfg(kani)]
#[kani::proof]
fn pe_emulation_switches_grammar_only_for_eligible_programs() {
    let pe: bool = kani::any();
    let origin = match kani::any::<u8>() % 6 {
        0 => ProgramDriver::Native,
        1 => ProgramDriver::Gnu,
        2 => ProgramDriver::Ld,
        3 => ProgramDriver::Elf,
        4 => ProgramDriver::Macho,
        _ => ProgramDriver::Coff,
    };
    let grammar = bald_driver_options::scan::selected_driver(origin, &[], pe);
    let expected = match origin {
        ProgramDriver::Elf => {
            if pe {
                Driver::Mingw
            } else {
                Driver::Elf
            }
        }
        ProgramDriver::Macho => Driver::Macho,
        ProgramDriver::Coff => Driver::Coff,
        _ if pe => Driver::GnuPe,
        ProgramDriver::Native => Driver::Native,
        ProgramDriver::Gnu => Driver::Gnu,
        ProgramDriver::Ld => Driver::Ld,
    };
    assert_eq!(grammar, expected);
}
