//! An object of thousands of `$`-grouped sections loses half of them and gets them back. The patch looked for each
//! row of the table in all of the object's sections: at 20,000 it took ten times as long as a full link.
use crate::support::{assemble, link_incremental};
use bald_pe_incr_model::Resolved;
use bald_pe_incr_state::state::State;
use bald_test_support_host_tools::skip_unless;
use bald_test_support_pe::pe::{P, read_at_rva, tools};
use std::fmt::Write as _;

const COUNT: u32 = 3_000;

#[test]
fn half_of_an_objects_grouped_sections_go_and_come_back() {
    skip_unless!(tools());
    let t = P::new();
    for (generation, step) in [1, 2, 1, 3, 2].into_iter().enumerate() {
        let mut source = String::from(".text\n.globl entry\nentry: ret\n");
        for index in (0..COUNT).step_by(step) {
            writeln!(source, ".section .data${index},\"dw\"\n.globl d{index}\nd{index}: .quad {index}").unwrap();
        }
        assemble(&t, "many", &source);
        let log = link_incremental(&t, &["many.obj"]);
        assert!(generation == 0 || log.contains("patch-link:"), "{generation}: {log}");
        let state = std::fs::read(t.path("app.cache.pe-incr")).unwrap();
        let state = State::decode(&state).unwrap();
        for index in (0..COUNT).step_by(step) {
            let Some(Resolved::Defined { rva, .. }) = state.resolve(format!("d{index}").as_bytes()) else {
                panic!("{generation}: d{index} undefined")
            };
            let value = read_at_rva(&t.path("app.exe"), rva, 8);
            assert_eq!(value, u64::from(index).to_le_bytes(), "{generation}: d{index}");
        }
    }
}
