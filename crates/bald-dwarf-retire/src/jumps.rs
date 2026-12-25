//! Line tables for the jumps that moved functions leave. A debugger told to
//! step into a call steps over a function without lines, so it would step
//! over a call to a jump, too. LLDB steps on through code of line 0, and so
//! into the function.
use crate::Width;
use bald_binary_read::endian::{ByteOrder, Le};

/// The jump to `f` is named as a compiler names a thunk to a function
/// (`_ZThn0_1f`, "non-virtual thunk to f"), though of an offset, 0, that no
/// compiler gives one. GDB steps through a thunk into the function it finds
/// by the rest of the name.
pub const THUNK: &[u8] = b"_ZThn0_";
/// The jump to a function whose name starts with a digit, which would be
/// taken for its length, is `1@plt`, as tools name other stubs.
pub const STUB: &[u8] = b"@plt";

/// The name of the jump to `function`, a name without a leading underscore
/// that only its object format adds.
pub fn name(function: &[u8]) -> Vec<u8> {
    if function.first().is_some_and(u8::is_ascii_digit) {
        return [function, STUB].concat();
    }
    [THUNK, function.len().to_string().as_bytes(), function].concat()
}

/// The code of the abbreviation a jump's unit uses, in the table that
/// emptied units use as well (`EMPTY_ABBREVIATIONS`).
const CODE: u8 = 3;
const FILE: &[u8] = b"<jump>\0";

/// A DWARF 4 compile unit for the `size` bytes at `address`, whose line
/// table is at `lines`.
pub fn unit(address: u64, size: u8, abbreviations: u32, lines: u32, width: Width) -> Vec<u8> {
    let after = 12 + FILE.len();
    let mut unit = vec![0; after + 8 + width.bytes()];
    let length = unit.len() as u32 - 4;
    Le::put_at::<u32>(&mut unit, 0, length);
    unit[4] = 4;
    Le::put_at::<u32>(&mut unit, 6, abbreviations);
    unit[10] = width.bytes() as u8;
    unit[11] = CODE;
    unit[12..after].copy_from_slice(FILE);
    Le::put_at::<u32>(&mut unit, after, lines);
    unit[after + 4..after + 4 + width.bytes()].copy_from_slice(&address.to_le_bytes()[..width.bytes()]);
    Le::put_at::<u32>(&mut unit, after + 4 + width.bytes(), u32::from(size));
    unit
}

/// That unit's line table. It has two rows: LLDB steps out of a function
/// that a single row of line 0 covers.
pub fn lines(address: u64, size: u8, width: Width) -> Vec<u8> {
    // The shortest instruction, operations in one, whether rows are
    // statements, the special opcodes' two numbers, the first of those
    // opcodes, and the operands of the ones before it.
    let mut header = vec![1, 1, 1, 0, 1, 4, 0, 1, 1];
    // No directories, one file (of no directory, time or length), no more.
    header.push(0);
    header.extend_from_slice(FILE);
    header.extend_from_slice(&[0, 0, 0, 0]);
    let mut table = vec![0; 10];
    table[4] = 4;
    Le::put_at::<u32>(&mut table, 6, header.len() as u32);
    table.append(&mut header);
    // Set the address; go from line 1 to 0; a row; on by a byte; a row; on
    // to the end; end the sequence.
    table.extend_from_slice(&[0, 1 + width.bytes() as u8, 2]);
    table.extend_from_slice(&address.to_le_bytes()[..width.bytes()]);
    table.extend_from_slice(&[3, 0x7f, 1, 2, 1, 1, 2, size - 1, 0, 1, 1]);
    let length = table.len() as u32 - 4;
    Le::put_at::<u32>(&mut table, 0, length);
    table
}

#[test]
fn records_hold_their_own_lengths() {
    for (width, end) in [(Width::Four, 27), (Width::Eight, 31)] {
        let table = lines(0x1234, 9, width);
        assert_eq!(table.len(), lines(0, 5, width).len());
        assert_eq!(usize::from(table[0]) + 4, table.len());
        let program = 10 + usize::from(table[6]);
        assert_eq!(table[program..program + 5], [0, 1 + width.bytes() as u8, 2, 0x34, 0x12]);
        let unit = unit(0x1234, 9, 0x40, 0x50, width);
        assert_eq!(usize::from(unit[0]) + 4, unit.len());
        assert_eq!((unit[6], unit[11], unit[19], unit[23], unit[end]), (0x40, CODE, 0x50, 0x34, 9));
    }
}
