#![cfg(kani)]

pub mod backtrace;

use bald_args_state::ZOptions;
use bald_args_values::handle_z_with_warning;

// Pairs dispatched by the common ELF keyword handler. Layout and PAC
// cancellation use additional driver state and have separate coverage.
const PAIRS: [(&str, &str); 11] = [
    ("combreloc", "nocombreloc"),
    ("copyreloc", "nocopyreloc"),
    ("now", "lazy"),
    ("relro", "norelro"),
    ("text", "notext"),
    ("sectionheader", "nosectionheader"),
    ("keep-text-section-prefix", "nokeep-text-section-prefix"),
    ("pack-relative-relocs", "nopack-relative-relocs"),
    ("dynamic-undefined-weak", "nodynamic-undefined-weak"),
    ("rel", "rela"),
    ("start-stop-gc", "nostart-stop-gc"),
];

// None retains the distinction between the target's default and a user's
// explicit choice, even when both resolve to the same value on one target.
fn observe(z: &ZOptions) -> [Option<bool>; PAIRS.len()] {
    [
        Some(!z.flags.no_combreloc),
        Some(!z.flags.no_copy_reloc),
        Some(z.now),
        Some(z.relro),
        z.flags.notext.map(|notext| !notext),
        Some(!z.no_section_headers),
        Some(z.keep_text_section_prefix),
        Some(z.pack_relative_relocs),
        z.flags.symbols.dynamic_undefined_weak,
        z.flags.dynamic_rela.map(|rela| !rela),
        Some(z.flags.symbols.start_stop_gc),
    ]
}

fn option() -> (usize, bool) {
    (kani::any_where(|&index| index < PAIRS.len()), kani::any())
}

#[kani::proof]
#[kani::unwind(16)]
fn lld_z_pair_defaults() {
    let z = ZOptions::default();
    assert_eq!(
        observe(&z),
        [
            Some(true),
            Some(true),
            Some(false),
            Some(true),
            None,
            Some(true),
            Some(false),
            Some(false),
            None,
            None,
            Some(false)
        ]
    );
    assert!(!z.relro_explicit);
}

// Keep the strings concrete in each branch: CBMC can prune paths through
// unrelated numeric and architecture-specific keyword parsers.
fn dispatch(z: &mut ZOptions, index: usize, enable: bool) -> bool {
    let mut recognized = true;
    let mut warn = |_: &str| recognized = false;
    macro_rules! pair {
        ($i:literal) => {
            if enable {
                handle_z_with_warning(PAIRS[$i].0, z, true, &mut warn)
            } else {
                handle_z_with_warning(PAIRS[$i].1, z, true, &mut warn)
            }
        };
    }
    let result = match index {
        0 => pair!(0),
        1 => pair!(1),
        2 => pair!(2),
        3 => pair!(3),
        4 => pair!(4),
        5 => pair!(5),
        6 => pair!(6),
        7 => pair!(7),
        8 => pair!(8),
        9 => pair!(9),
        10 => pair!(10),
        _ => unreachable!(),
    };
    assert!(result.is_ok());
    recognized
}

#[kani::proof]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, backtrace::unexpected_trace)]
#[kani::unwind(32)]
fn lld_z_pair_transition() {
    let mut z = ZOptions::default();
    z.flags.no_combreloc = kani::any();
    z.flags.no_copy_reloc = kani::any();
    z.now = kani::any();
    z.relro = kani::any();
    z.relro_explicit = kani::any();
    z.flags.notext = kani::any();
    z.no_section_headers = kani::any();
    z.keep_text_section_prefix = kani::any();
    z.pack_relative_relocs = kani::any();
    z.flags.symbols.dynamic_undefined_weak = kani::any();
    z.flags.dynamic_rela = kani::any();
    z.flags.symbols.start_stop_gc = kani::any();

    let before = observe(&z);
    let was_explicit = z.relro_explicit;
    let (index, enable) = option();
    assert!(dispatch(&mut z, index, enable));
    let mut expected = before;
    expected[index] = Some(enable);
    assert_eq!(observe(&z), expected);
    assert_eq!(z.relro_explicit, was_explicit || index == 3);
    kani::cover!(index == 9 && before[9].is_none() && z.flags.dynamic_rela == Some(true));
    kani::cover!(
        index == 10 && !enable && before[10] == Some(true) && z.flags.symbols.dynamic_undefined_weak.is_none()
    );
}
