use bald_args_state::ElfDynamicState;
use bald_layout_dyn_strings::strings::{LoaderStrings, append_loader_strings};
use std::mem::ManuallyDrop;

fn check_name(table: &[u8], offset: u32, expected: &str) {
    let start = offset as usize;
    assert!(start + expected.len() < table.len());
    assert!(table.len() <= 16);
    let i = usize::from(kani::any::<u8>() & 15);
    if i >= start && i < start + expected.len() {
        assert_eq!(table[i], expected.as_bytes()[i - start]);
    }
    if i == start + expected.len() {
        assert_eq!(table[i], 0);
    }
}

// Constructing or formatting an error would violate the bounded table-growth contract.
pub fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
    panic!("unexpected loader-string diagnostic")
}

pub fn unexpected_drop(_: &mut anyhow::Error) {
    panic!("unexpected loader-string error")
}

pub fn check_offsets(lld: bool, latest: &str) {
    let previous = "a";
    let soname = lld.then_some("so");
    let mut state = ManuallyDrop::new(ElfDynamicState::default());
    state.args.filter.reserve(2);
    state.push_filter(previous, lld);
    state.push_filter(latest, lld);
    let auxiliary = [latest.to_owned(), previous.to_owned()];
    let mut table = Vec::with_capacity(16);
    table.extend_from_slice(&[0, b'X', 0]);
    let names = ManuallyDrop::new(append_loader_strings(
        &mut table,
        &[],
        &Default::default(),
        &[],
        LoaderStrings {
            archive_order: None,
            shared: true,
            soname,
            rpath: None,
            audit: None,
            depaudit: None,
            filter: &state.args.filter,
            auxiliary: &auxiliary,
        },
    ));
    let names = names.as_ref().ok().expect("bounded loader strings fit");
    assert_eq!(table[0], 0);
    assert_eq!(table[1], b'X');
    assert_eq!(table[2], 0);
    assert_eq!(names.soname.is_some(), soname.is_some());
    if let Some(offset) = names.soname {
        check_name(&table, offset.get(), "so");
    }
    assert_eq!(names.filters.len(), if lld { 2 } else { 1 });
    if lld {
        check_name(&table, names.filters[0].get(), previous);
    }
    check_name(&table, names.filters[usize::from(lld)].get(), latest);
    assert_eq!(names.auxiliaries.len(), 2);
    check_name(&table, names.auxiliaries[0].get(), latest);
    check_name(&table, names.auxiliaries[1].get(), previous);
}

// Fail if the proof reaches backtrace formatting, keeping the
// standard library's symbol resolver out of the verifier input.
pub fn unexpected_trace(_: &std::backtrace::Backtrace, _: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    panic!("unexpected backtrace formatting")
}
