//! Line tables for the jumps that moved functions leave. A debugger told to
//! step into a call steps over a function without lines, so it would step
//! over a call to a jump, too. LLDB steps on through code of line 0, and so
//! into the function.
use bald_binary_read::endian::{ByteOrder, Le};
use bald_elf_replace_plan::Plan;

/// The code of the abbreviation a jump's unit uses, in the table that
/// emptied units use as well (`EMPTY_ABBREVIATIONS`).
const CODE: u8 = 3;
const UNIT: usize = 28;
const FILE: &[u8] = b"<jump>\0";

/// Where object `k` leaves jumps.
pub(crate) fn of(plan: &Plan, k: usize) -> Vec<u64> {
    if plan.thunks.is_empty() {
        return Vec::new();
    }
    let pinned: rustc_hash::FxHashSet<u64> = plan.defined[k].values().map(|pinned| pinned.address).collect();
    plan.thunks.iter().map(|&(at, _)| at).filter(|at| pinned.contains(at)).collect()
}

/// A DWARF 4 compile unit for the `size` bytes at `address`, whose line
/// table is at `lines`.
pub(crate) fn unit(address: u64, size: u8, abbreviations: u32, lines: u32) -> [u8; UNIT] {
    let mut unit = [0; UNIT];
    Le::put_at::<u32>(&mut unit, 0, UNIT as u32 - 4);
    unit[4] = 4;
    Le::put_at::<u32>(&mut unit, 6, abbreviations);
    unit[10] = 8;
    unit[11] = CODE;
    Le::put_at::<u32>(&mut unit, 12, lines);
    Le::put_at::<u64>(&mut unit, 16, address);
    Le::put_at::<u32>(&mut unit, 24, u32::from(size));
    unit
}

/// That unit's line table. It has two rows: LLDB steps out of a function
/// that a single row of line 0 covers.
pub(crate) fn lines(address: u64, size: u8) -> Vec<u8> {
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
    table.extend_from_slice(&[0, 9, 2]);
    table.extend_from_slice(&address.to_le_bytes());
    table.extend_from_slice(&[3, 0x7f, 1, 2, 1, 1, 2, size - 1, 0, 1, 1]);
    let length = table.len() as u32 - 4;
    Le::put_at::<u32>(&mut table, 0, length);
    table
}

#[test]
fn records_hold_their_own_lengths() {
    let table = lines(0x1234, 9);
    assert_eq!(table.len(), lines(0, 5).len());
    assert_eq!(usize::from(table[0]) + 4, table.len());
    let program = 10 + usize::from(table[6]);
    assert_eq!(table[program..program + 5], [0, 9, 2, 0x34, 0x12]);
    let unit = unit(0x1234, 9, 0x40, 0x50);
    assert_eq!(usize::from(unit[0]) + 4, unit.len());
    assert_eq!((unit[6], unit[11], unit[12], unit[16], unit[24]), (0x40, CODE, 0x50, 0x34, 9));
}
