#![cfg(kani)]

use bald_args_common::GcReport;

#[kani::proof]
#[kani::unwind(16)]
fn a_gc_report_operand_selects_one_destination_and_preserves_the_named_path() {
    let ch: char = kani::any();
    let mut bytes = [0; 4];
    let operand = match kani::any::<u8>() & 3 {
        0 => "",
        1 => "-",
        2 => "/dev/stdout",
        _ => ch.encode_utf8(&mut bytes),
    };
    let report = GcReport::from_operand(operand);
    let bytes = operand.as_bytes();
    assert_eq!(report.enabled(), !bytes.is_empty());
    assert_eq!(report.uses_default_stream(), bytes == b"-");
    if bytes.is_empty() || bytes == b"-" {
        assert!(report.path().is_none());
    } else {
        let path = report.path().unwrap().as_os_str().as_encoded_bytes();
        assert_eq!(path.len(), bytes.len());
        let index = usize::from(kani::any::<u8>());
        if index < bytes.len() {
            assert_eq!(path[index], bytes[index]);
        }
    }
    kani::cover!(bytes.len() == 4 && report.path().is_some());
}
