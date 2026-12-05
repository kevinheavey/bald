#![cfg(kani)]

use bald_args_state::ZOptions;
use bald_args_values::handle_z_with_warning;

// Positive spelling, negative spelling, and default from ELF LLD's getZFlag
// calls in Driver.cpp. Each pair has its own last occurrence in the argument list.
const PAIRS: [(&str, &str, bool); 8] = [
    ("combreloc", "nocombreloc", true),
    ("copyreloc", "nocopyreloc", true),
    ("now", "lazy", false),
    ("relro", "norelro", true),
    ("text", "notext", true),
    ("sectionheader", "nosectionheader", true),
    ("keep-text-section-prefix", "nokeep-text-section-prefix", false),
    ("pack-relative-relocs", "nopack-relative-relocs", false),
];

fn observe(z: &ZOptions) -> [bool; 8] {
    [
        !z.flags.no_combreloc,
        !z.flags.no_copy_reloc,
        z.now,
        z.relro,
        !z.flags.notext.unwrap_or(false),
        !z.no_section_headers,
        z.keep_text_section_prefix,
        z.pack_relative_relocs,
    ]
}

fn option() -> (usize, bool) {
    (kani::any_where(|&index| index < PAIRS.len()), kani::any())
}

#[kani::proof]
#[kani::unwind(10)]
fn lld_z_pair_defaults() {
    assert_eq!(observe(&ZOptions::default()), PAIRS.map(|(_, _, default)| default));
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
        _ => unreachable!(),
    };
    assert!(result.is_ok());
    recognized
}

#[kani::proof]
#[kani::unwind(32)]
fn lld_z_pair_transition() {
    let before: [bool; 8] = kani::any();
    let mut z = ZOptions::default();
    z.flags.no_combreloc = !before[0];
    z.flags.no_copy_reloc = !before[1];
    z.now = before[2];
    z.relro = before[3];
    z.relro_explicit = kani::any();
    z.flags.notext = if before[4] && kani::any() { None } else { Some(!before[4]) };
    z.no_section_headers = !before[5];
    z.keep_text_section_prefix = before[6];
    z.pack_relative_relocs = before[7];

    let (index, enable) = option();
    let recognized = dispatch(&mut z, index, enable);
    let mut expected = before;
    expected[index] = enable;
    assert_eq!(observe(&z), expected);
    assert!(recognized);
}
