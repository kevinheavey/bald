//! Exercise combinations beyond the singles and pairs in the library tests.
//! Observe ordering, explicit versions, diagnostics and the full expanded map.
use bald_riscv_isa_implications::{Xlen, apply_lld_implications, check_lld_dependencies};
use std::collections::BTreeMap;

fn main() {
    let names = ["i", "e", "y", "f", "d", "c", "zca", "zcb", "zcf", "zcd", "zcmp", "zcmt"];
    let extra = ["zfinx", "zve32x", "zvl512b", "zvlxb", "v", "zba", "zce", "xcustom_unknown"];
    for xlen in [Xlen::Rv32, Xlen::Rv64] {
        for bits in 0..(1usize << names.len()) {
            let mut exts = BTreeMap::new();
            let selected = extra[(bits.wrapping_mul(373) >> 3) % extra.len()];
            exts.insert(selected.to_owned(), (u64::MAX, 0));
            for (i, name) in names.iter().enumerate() {
                if bits & (1usize << i) != 0 {
                    exts.insert((*name).to_owned(), (17, i as u64));
                }
            }
            let before = check_lld_dependencies(xlen, &exts);
            apply_lld_implications(xlen, &mut exts);
            let after = check_lld_dependencies(xlen, &exts);
            println!("{} {} {:?} {:?} {:?}", xlen.name(), bits, before, exts, after);
        }
    }
}
