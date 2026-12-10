use bald_driver_options::{Driver, scan::lld_library_paths};

#[test]
fn owned_output_names_preserve_each_order_of_late_script_directories() {
    for driver in [Driver::Elf, Driver::Native, Driver::Ld] {
        for decoy in ["-Lz", "--"] {
            for (first, second) in [("a", "-Lb"), ("b", "-La")] {
                let words = ["-o", decoy, "-L", first, second];
                assert!(lld_library_paths(&words, driver).eq([first, &second[2..]]), "{driver:?} {words:?}");
            }
        }
    }
}

// The native and GNU ELF parser can skip abbreviation lookup for -Ldir.
// A future uppercase-L GNU name would require revisiting that precedence.
#[test]
fn joined_search_paths_have_no_competing_gnu_long_prefix() {
    for row in include_str!("../../bald-args-spelling/src/gnu-options.txt").lines() {
        if let Some((name, _)) = row.split_once(' ') {
            assert!(!name.starts_with('L'), "{name}");
        }
    }
}
