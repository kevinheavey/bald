//! Exercise DWARF unwinding, an external fixed storage implementation
//! and ownership transfer from the expression evaluation stack.
//! Run with ./run compare gimli@0.34.0 fixtures/gimli.rs --release.
use gimli::{
    BaseAddresses, CfaRule, DebugFrame, EndianSlice, LittleEndian, Register, RegisterRule, UnwindContext,
    UnwindContextStorage, UnwindSection,
};

struct Fixed;
impl<T: gimli::ReaderOffset> UnwindContextStorage<T> for Fixed {
    type Rules = [(Register, RegisterRule<T>); 16];
    type Stack = [gimli::UnwindTableRow<T, Self>; 4];
}

fn frames() -> Vec<u8> {
    // DWARF v3 .debug_frame CIE. Use r7 + 8 as the CFA. The return
    // address (r16) lives at CFA - 8. Align the next record to 8.
    let mut raw = Vec::<u8>::new();
    raw.extend_from_slice(&[20, 0, 0, 0, 255, 255, 255, 255, 3, 0, 1, 0x78, 16, 0x0c, 7, 8, 0x90, 1, 0, 0, 0, 0, 0, 0]);
    // The FDE covers [0x1000,0x1018). Twice change the CFA offset,
    // save and restore the rules, and temporarily save r6 at CFA - 16.
    raw.extend_from_slice(&[32, 0, 0, 0, 0, 0, 0, 0]);
    raw.extend_from_slice(&0x1000u64.to_le_bytes());
    raw.extend_from_slice(&24u64.to_le_bytes());
    raw.extend_from_slice(&[0x44, 0x0e, 16, 0x0a, 0x86, 2, 0x44, 0x0b, 0x44, 0x0e, 8, 0]);
    raw
}

fn check<S: UnwindContextStorage<usize>>(ctx: &mut UnwindContext<usize, S>) {
    let raw = frames();
    let mut data = DebugFrame::new(&raw, LittleEndian);
    data.set_address_size(8);
    let bases = BaseAddresses::default();
    let fde = data.fde_for_address(&bases, 0x1001, DebugFrame::cie_from_offset).unwrap();
    let mut table = fde.rows(&data, &bases, ctx).unwrap();
    let mut n = 0;
    while let Some(row) = table.next_row().unwrap() {
        let expected = if n == 1 || n == 2 { 16 } else { 8 };
        assert_eq!(row.start_address(), 0x1000 + n * 4);
        assert_eq!(row.end_address(), if n == 3 { 0x1018 } else { 0x1004 + n * 4 });
        assert_eq!(row.cfa(), &CfaRule::RegisterAndOffset { register: Register(7), offset: expected });
        assert_eq!(row.register(Register(16)), Some(RegisterRule::Offset(-8)));
        assert_eq!(row.register(Register(6)), if n == 1 { Some(RegisterRule::Offset(-16)) } else { None });
        println!("{} {} {}", row.start_address(), row.end_address(), expected);
        n += 1;
    }
    assert_eq!(n, 4);
}

fn malformed(ctx: &mut UnwindContext<usize, Fixed>, opcode: u8, expected: gimli::Error) {
    let mut raw = frames();
    // Four saves overflow Fixed. A restore before a save must fail too.
    raw[48..].fill(opcode);
    let mut data = DebugFrame::new(&raw, LittleEndian);
    data.set_address_size(8);
    let bases = BaseAddresses::default();
    let fde = data.fde_for_address(&bases, 0x1001, DebugFrame::cie_from_offset).unwrap();
    let mut table = fde.rows(&data, &bases, ctx).unwrap();
    assert_eq!(table.next_row().err(), Some(expected));
}

fn check_piece_lists() {
    let encoding = gimli::Encoding { format: gimli::Format::Dwarf32, version: 5, address_size: 8 };
    let mut total = 0usize;
    for count in [1usize, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65] {
        let mut bytes = Vec::<u8>::new();
        for i in 0..count {
            // Push a small literal, add 7 and emit a four-byte value piece.
            bytes.extend_from_slice(&[0x30 + (i % 32) as u8, 0x37, 0x22, 0x9f, 0x93, 4]);
        }
        let expression = gimli::Expression(EndianSlice::new(&bytes, LittleEndian));
        let mut state = expression.evaluation(encoding);
        assert_eq!(state.evaluate().unwrap(), gimli::EvaluationResult::Complete);
        let data = state.as_result().as_ptr();
        let pieces = state.result();
        assert_eq!(data, pieces.as_ptr());
        assert_eq!(pieces.len(), count);
        for (i, piece) in pieces.iter().enumerate() {
            assert_eq!(piece.size_in_bits, Some(32));
            assert_eq!(piece.location, gimli::Location::Value { value: gimli::Value::Generic((i % 32) as u64 + 7) });
            total += 1;
        }
    }
    for bytes in [&[0x22u8][..], &[0x03, 1, 2], &[0x33, 0x93]] {
        let mut state = gimli::Expression(EndianSlice::new(bytes, LittleEndian)).evaluation(encoding);
        assert!(state.evaluate().is_err());
    }
    assert_eq!(total, 375);
    println!("pieces {} errors 3", total);
}

fn main() {
    let mut heap = UnwindContext::<usize>::new();
    check(&mut heap);
    check(&mut heap);
    let mut fixed = UnwindContext::<usize, Fixed>::new_in();
    check(&mut fixed);
    malformed(&mut fixed, 0x0a, gimli::Error::StackFull);
    malformed(&mut fixed, 0x0b, gimli::Error::PopWithEmptyStack);
    check(&mut fixed);
    check_piece_lists();
}
