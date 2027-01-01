use bald_input_cache_format::recorded::RecordedCommand;
use std::num::NonZeroU64;

#[test]
fn zero_hashes_decode_as_absent() {
    assert_eq!(RecordedCommand::decode(0, 0), RecordedCommand::Unrecorded);
    assert_eq!(RecordedCommand::decode(7, 0).strict(), NonZeroU64::new(7));
    assert_eq!(RecordedCommand::decode(7, 0).rename(), None);
    assert_eq!(RecordedCommand::decode(7, 9).rename(), NonZeroU64::new(9));
    assert_eq!(RecordedCommand::decode(0, 9).strict(), None);
    assert_eq!(RecordedCommand::decode(0, 9).rename(), NonZeroU64::new(9));
}
