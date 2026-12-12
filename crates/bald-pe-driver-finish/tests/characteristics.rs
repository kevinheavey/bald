#![cfg(kani)]

use bald_args_pe::PeArgs;
use lld_options::{dll_characteristics, file_characteristics};
use std::mem::ManuallyDrop;

#[allow(dead_code)]
mod lld_options {
    include!("../src/lld_options.rs");
}

#[kani::proof]
#[kani::unwind(12)]
fn resolved_pe_options_select_only_their_documented_header_bits() {
    let mut pe = ManuallyDrop::new(PeArgs::default());
    pe.driver_uponly = kani::any();
    pe.swaprun_cd = kani::any();
    pe.swaprun_net = kani::any();
    pe.header.app_container = kani::any();
    pe.driver_wdm = kani::any();
    pe.header.allow_bind = kani::any();
    pe.header.allow_isolation = kani::any();
    pe.header.integrity_check = kani::any();
    pe.terminal_server_aware = kani::any();
    pe.no_seh = kani::any();
    pe.lld_link = kani::any();
    let dll = kani::any();
    let ld_lld = kani::any();

    let file = file_characteristics(&pe);
    assert_eq!(file & !0x4c00, 0);
    assert_eq!(file & 0x4000 != 0, pe.driver_uponly);
    assert_eq!(file & 0x0400 != 0, pe.swaprun_cd);
    assert_eq!(file & 0x0800 != 0, pe.swaprun_net);

    let header = dll_characteristics(&pe, dll, ld_lld);
    assert_eq!(header & !0xbe80, 0);
    assert_eq!(header & 0x1000 != 0, pe.header.app_container);
    assert_eq!(header & 0x2000 != 0, pe.driver_wdm);
    assert_eq!(header & 0x0800 == 0, pe.header.allow_bind);
    assert_eq!(header & 0x0200 == 0, pe.header.allow_isolation);
    assert_eq!(header & 0x0080 != 0, pe.header.integrity_check);
    let llvm = pe.lld_link || ld_lld;
    let expected_ts = match pe.terminal_server_aware {
        None => llvm && !dll,
        Some(true) => !llvm || !dll,
        Some(false) => false,
    };
    assert_eq!(header & 0x8000 != 0, expected_ts);
    assert_eq!(header & 0x0400 != 0, !llvm && pe.no_seh);
    kani::cover!(dll && llvm && pe.terminal_server_aware == Some(true));
    kani::cover!(dll && !llvm && expected_ts && pe.no_seh);
}
