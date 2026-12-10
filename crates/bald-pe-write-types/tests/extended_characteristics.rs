#![cfg(kani)]

use bald_pe_write_types::characteristics::{ExtendedCharacteristics, ExtendedFlag};

const FLAGS: [ExtendedFlag; 4] = [
    ExtendedFlag::CetCompatStrict,
    ExtendedFlag::CetIpValidationRelaxed,
    ExtendedFlag::CetDynamicApisInProc,
    ExtendedFlag::HotpatchCompatible,
];

fn requested(values: [bool; 4]) -> ExtendedCharacteristics {
    let mut bits = ExtendedCharacteristics::default();
    for (flag, enabled) in FLAGS.into_iter().zip(values) {
        bits.set(flag, enabled);
    }
    bits
}

#[kani::proof]
#[kani::unwind(5)]
fn every_extended_switch_preserves_the_other_pe_debug_bits() {
    let prior: [bool; 4] = kani::any();
    let selected = usize::from(kani::any::<u8>() & 3);
    let enabled: bool = kani::any();
    let cet: bool = kani::any();
    assert_eq!(ExtendedCharacteristics::default(), requested([false; 4]));
    assert_eq!(ExtendedCharacteristics::default().encoded(false), 0);
    let mut bits = requested(prior);
    bits.set(FLAGS[selected], enabled);
    let mut expected = prior;
    expected[selected] = enabled;
    assert_eq!(bits, requested(expected));
    let [strict, relaxed, in_proc, hotpatch] = expected;
    let record = u32::from(cet)
        | (u32::from(strict) << 1)
        | (u32::from(relaxed) << 2)
        | (u32::from(in_proc) << 3)
        | (u32::from(hotpatch) << 7);
    assert_eq!(bits.encoded(cet), record);
    let padding: u32 = kani::any();
    assert_eq!(bits.accepts_function_padding(padding), !hotpatch || padding >= 6);
    kani::cover!(hotpatch && padding == 5);
    kani::cover!(hotpatch && padding == 6);
    kani::cover!(record == 0x8f);
    kani::cover!(selected == 3 && prior[3] && !enabled && record == 0x0f);
}
