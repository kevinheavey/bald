use bald_pe_write_reloc::arm64_branch_addend;
use bald_pe_write_types::{BranchAddend, OutputSectionId, RangeThunk};

#[test]
fn addend_and_writer_are_independent_for_all_branch_forms() {
    for bits in [16, 21, 28] {
        let lsb = if bits == 28 { 0 } else { 5 };
        let sign = 1u32 << (bits - 3 + lsb);
        for instruction in [0, sign, sign - 1, u32::MAX] {
            let expected = arm64_branch_addend(instruction, bits);
            let addend = BranchAddend::new(i32::try_from(expected).unwrap()).unwrap();
            for writes in [false, true] {
                let thunk = RangeThunk::from_addend(OutputSectionId::default(), 0, addend, writes);
                assert_eq!(thunk.addend(), expected);
                assert_eq!(thunk.writes(), writes);
            }
        }
    }
    for bytes in [i32::MIN, i32::MAX & !3] {
        let addend = BranchAddend::new(bytes).unwrap();
        for writes in [false, true] {
            let thunk = RangeThunk::from_addend(OutputSectionId::default(), u64::MAX, addend, writes);
            assert_eq!(thunk.addend(), i64::from(bytes));
            assert_eq!(thunk.writes(), writes);
        }
    }
    for invalid in [i32::MIN + 1, -3, -2, -1, 1, 2, 3, i32::MAX] {
        assert_eq!(BranchAddend::new(invalid), None);
    }
}
