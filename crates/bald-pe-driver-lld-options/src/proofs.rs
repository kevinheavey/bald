use bald_args_pe::{FunctionPadding, PeArgs};
use bald_pe_write_types::characteristics::ExtendedFlag;

#[allow(dead_code, reason = "called through kani::stub")]
fn unexpected_drop(_: &mut anyhow::Error) {
    panic!("unexpected error drop");
}

#[kani::proof]
// The runner gives memcmp nine iterations for the eight-byte section
// name. The nested record and object scans only need three each.
#[kani::unwind(3)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_drop)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
fn explicit_padding_is_never_a_machine_default() {
    let machine: u16 = kani::any();
    let bytes: u32 = kani::any();
    let enabled: bool = kani::any();
    let bare: bool = kani::any();
    let hotpatch: bool = kani::any();
    let mut args = std::mem::ManuallyDrop::new(PeArgs::default());
    args.function_pad_min = if !enabled {
        FunctionPadding::Disabled
    } else if bare {
        FunctionPadding::MachineDefault
    } else {
        FunctionPadding::Bytes(bytes)
    };
    args.ex_dll_characteristics.set(ExtendedFlag::HotpatchCompatible, hotpatch);
    let candidate = if !enabled {
        0
    } else if !bare {
        bytes
    } else if machine == 0x14c {
        5
    } else {
        6
    };
    let unsupported = enabled && bare && machine == 0xaa64;
    let accepted = !unsupported && !(hotpatch && candidate < 6);
    // A C13 signature alone or one DEBUG_S_SYMBOLS subsection with
    // a padded S_COMPILE3 record. Section headers are already decoded.
    let native: bool = kani::any();
    args.native_msvc = native;
    let present: bool = kani::any();
    let flags: u32 = kani::any();
    let old: u32 = kani::any();
    let mut data = [0u8; 100];
    data[60] = 4;
    data[64] = 0xf1;
    data[68] = 28;
    data[72] = 26;
    data[74] = 0x3c;
    data[75] = 0x11;
    data[76..80].copy_from_slice(&flags.to_le_bytes());
    let mut obj = std::mem::ManuallyDrop::new(bald_coff::CoffObject::debug_symbols_for_proof(
        machine,
        &data[..if present { 100 } else { 64 }],
    ));
    obj.hotpatch_padding = old;
    assert_eq!(obj.compile_flags(), present.then_some(flags));
    let result = std::mem::ManuallyDrop::new(super::function_padding(std::slice::from_mut(&mut *obj), &args, machine));
    let marked = present && flags & 0x4000 != 0;
    let force = native && machine == 0x8664;
    let change = accepted && candidate != 0 && (marked || force);
    assert_eq!(obj.hotpatch_padding, if change { candidate } else { old });
    kani::cover!(change && !force && candidate == u32::MAX && old != candidate, "hotpatch record receives maximum");
    kani::cover!(change && !present && old != candidate, "native x64 without compile flags");
    kani::cover!(!change && accepted && present && candidate != 0 && old != candidate, "unmarked object unchanged");
    kani::cover!(!change && !accepted && marked && old != 0, "rejected request retains prior padding");
    assert!(result.is_ok() == accepted);
    if let Ok(actual) = *result {
        assert_eq!(actual, candidate);
        kani::cover!(enabled && !bare && bytes == u32::MAX && hotpatch, "full-width count");
        kani::cover!(enabled && !bare && bytes == 0 && machine == 0xaa64, "explicit ARM64 zero");
        kani::cover!(enabled && bare && actual == 5, "x86 default");
        kani::cover!(enabled && bare && hotpatch && actual == 6, "hotpatch-compatible default");
    }
    kani::cover!(unsupported && !hotpatch, "ARM64 rejects bare switch");
    kani::cover!(!enabled && hotpatch, "disabled conflicts with hotpatch");
    kani::cover!(enabled && !bare && hotpatch && bytes == 5, "explicit amount below threshold");
}
