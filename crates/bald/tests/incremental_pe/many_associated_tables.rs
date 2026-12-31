//! An object of thousands of COMDAT functions, each with a table of addresses that goes with it. For each table, the link
//! looked through all of the object's symbols for one that others can name: with 30,000 it took 17 seconds.
use crate::support::{assemble, link_incremental};
use bald_pe_incr_model::Resolved;
use bald_pe_incr_state::state::State;
use bald_test_support_host_tools::skip_unless;
use bald_test_support_pe::pe::{P, read_at_rva, tools};
use std::fmt::Write as _;

const COUNT: u32 = 3_000;

#[test]
fn each_table_has_its_own_address_after_edits() {
    skip_unless!(tools());
    let t = P::new();
    for (generation, step) in [1, 2, 1, 3].into_iter().enumerate() {
        let mut source = String::from(".text\n.globl entry\nentry: ret\n");
        for index in (0..COUNT).step_by(step) {
            // Only some of the tables have a name for others.
            let global = if index % 2 == 0 { format!(".globl t{index}\n") } else { String::new() };
            writeln!(
                source,
                ".section .text,\"xr\",discard,f{index}\n.globl f{index}\nf{index}: movl ${index},%eax\nret\n\
                 .section .rdata,\"dr\",associative,f{index}\n{global}t{index}: .quad private{index}\n\
                 private{index}: .quad {index}"
            )
            .unwrap();
        }
        assemble(&t, "tables", &source);
        link_incremental(&t, &["tables.obj"]);
        let state = std::fs::read(t.path("app.cache.pe-incr")).unwrap();
        let state = State::decode(&state).unwrap();
        for index in (0..COUNT).step_by(step).filter(|index| index % 2 == 0) {
            let Some(Resolved::Defined { rva, .. }) = state.resolve(format!("t{index}").as_bytes()) else {
                panic!("{generation}: t{index} undefined")
            };
            let table = read_at_rva(&t.path("app.exe"), rva, 16);
            let expected = [state.image_base + rva + 8, u64::from(index)].map(u64::to_le_bytes);
            assert_eq!(table, expected.concat(), "{generation}: t{index}");
        }
    }
}
