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
    // Check the ARM64, ARM64EC and ARM64X tags independently of is_any_arm64.
    let unsupported = enabled && bare && matches!(machine, 0xaa64 | 0xa641 | 0xa64e);
    let accepted = !unsupported && !(hotpatch && candidate < 6);
    // A C13 signature alone or one DEBUG_S_SYMBOLS subsection with
    // a padded S_COMPILE3 record. Section headers are already decoded.
    let native: bool = kani::any();
    args.native_msvc = native;
    let present: bool = kani::any();
    let flags: u32 = kani::any();
    let old: u32 = kani::any();
    let data = super::record(machine, flags);
    let mut obj = std::mem::ManuallyDrop::new(bald_coff::CoffObject::debug_symbols_for_proof(
        machine,
        &data[..if present { 100 } else { 64 }],
    ));
    obj.hotpatch_padding = old;
    let actual_flags = obj.compile_flags();
    assert_eq!(actual_flags, present.then_some(flags));
    assert_eq!(one_record_flags(&obj), actual_flags);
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
    kani::cover!(unsupported && machine == 0xaa64 && !hotpatch, "ARM64 rejects bare switch");
    kani::cover!(!enabled && hotpatch, "disabled conflicts with hotpatch");
    kani::cover!(enabled && !bare && hotpatch && bytes == 5, "explicit amount below threshold");
}

// The single-object proof above equates this accessor to compile_flags
// over the exact records, machines and prior padding used below.
fn one_record_flags<'a: 'a>(object: &bald_coff::CoffObject<'a>) -> Option<u32> {
    let data = object.data;
    (data.len() == 100).then(|| u32::from_le_bytes([data[76], data[77], data[78], data[79]]))
}

#[kani::proof]
#[kani::unwind(3)]
#[kani::stub(bald_coff::CoffObject::compile_flags, one_record_flags)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_drop)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
fn padding_respects_each_objects_compile_flags() {
    let machine: u16 = kani::any();
    let bytes: u32 = kani::any();
    let hotpatch: bool = kani::any();
    let native: bool = kani::any();
    let mut args = std::mem::ManuallyDrop::new(PeArgs::default());
    args.function_pad_min = FunctionPadding::Bytes(bytes);
    args.native_msvc = native;
    args.ex_dll_characteristics.set(ExtendedFlag::HotpatchCompatible, hotpatch);
    let accepted = !hotpatch || bytes >= 6;
    let present: bool = kani::any();
    let flags: u32 = kani::any();
    let old: u32 = kani::any();
    let other_present: bool = kani::any();
    let other_flags: u32 = kani::any();
    let other_old: u32 = kani::any();
    let first = super::record(machine, flags);
    let second = super::record(machine, other_flags);
    let mut objects = std::mem::ManuallyDrop::new([
        bald_coff::CoffObject::debug_symbols_for_proof(machine, &first[..if present { 100 } else { 64 }]),
        bald_coff::CoffObject::debug_symbols_for_proof(machine, &second[..if other_present { 100 } else { 64 }]),
    ]);
    objects[0].hotpatch_padding = old;
    objects[1].hotpatch_padding = other_old;
    assert_eq!(objects[0].compile_flags(), present.then_some(flags));
    assert_eq!(objects[1].compile_flags(), other_present.then_some(other_flags));
    let result = std::mem::ManuallyDrop::new(super::function_padding(&mut objects[..], &args, machine));
    let marked = present && flags & 0x4000 != 0;
    let force = native && machine == 0x8664;
    let change = accepted && bytes != 0 && (marked || force);
    assert_eq!(objects[0].hotpatch_padding, if change { bytes } else { old });
    let other_marked = other_present && other_flags & 0x4000 != 0;
    let other_change = accepted && bytes != 0 && (other_marked || force);
    assert_eq!(objects[1].hotpatch_padding, if other_change { bytes } else { other_old });
    let distinct = old != bytes && other_old != bytes;
    kani::cover!(distinct && change && !other_change, "only first object marked");
    kani::cover!(distinct && !change && other_change, "only second object marked");
    kani::cover!(distinct && change && other_change && !force, "both objects marked");
    kani::cover!(distinct && other_change && !present && !other_present, "native x64 forces both objects");
    assert!(result.is_ok() == accepted);
    if let Ok(actual) = *result {
        assert_eq!(actual, bytes);
    }
    kani::cover!(distinct && !accepted && marked && other_marked, "rejected pair unchanged");
    kani::cover!(distinct && !force && change && other_change && bytes == u32::MAX, "both receive the maximum");
}
