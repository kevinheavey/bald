#![forbid(unsafe_code)]
use bald_validate_elf::Rela;
use bald_validate_got::{Error, Table};

fn rela(kind: u32, offset: u64) -> Rela {
    Rela { kind, offset, addend: -4, symbol: 3, section: 1 }
}

#[test]
fn mov_to_lea_or_immediate_preserves_the_register() {
    // mov foo@GOTPCREL(%rip), %r13 with an endbr64 at function entry.
    let original = [0xf3, 0x0f, 0x1e, 0xfa, 0x4c, 0x8b, 0x2d, 0, 0, 0, 0, 0xc3];
    for kind in [9, 42] {
        let r = rela(kind, 7);
        for instruction in [[0x4c, 0x8d, 0x2d, 5, 0, 0, 0], [0x49, 0xc7, 0xc5, 0x10, 0x40, 0, 0]] {
            let mut actual = original;
            actual[4..11].copy_from_slice(&instruction);
            let validate = |actual: &[u8]| Table::default().check(&original, actual, 0x4000, &r, 0x4010);
            assert_eq!(validate(&actual), Ok(4..11));
            // Including extension bit, opcode, destination, every field byte.
            for i in 4..11 {
                let mut changed = actual;
                changed[i] ^= 1;
                assert!(matches!(validate(&changed), Err(Error::Contradiction(_))), "{i}");
            }
        }
    }
}

#[test]
fn indirect_call_and_jump_have_distinct_direct_field_positions() {
    let call = [0xff, 0x15, 0, 0, 0, 0];
    let jump = [0xff, 0x25, 0, 0, 0, 0];
    let direct_call = [0x67, 0xe8, 10, 0, 0, 0];
    let direct_jump = [0xe9, 11, 0, 0, 0, 0x90];
    let check = |input: &[u8], output: &[u8]| Table::default().check(input, output, 0x1000, &rela(41, 2), 0x1010);
    assert_eq!(check(&call, &direct_call), Ok(0..6));
    assert_eq!(check(&jump, &direct_jump), Ok(0..6));
    for (input, output) in
        [(call, direct_jump), (jump, direct_call), (jump, [0xe9, 10, 0, 0, 0, 0x90]), (jump, [0xe9, 11, 0, 0, 0, 0xcc])]
    {
        assert!(matches!(check(&input, &output), Err(Error::Contradiction(_))));
    }
}

#[test]
fn register_immediate_alu_must_preserve_operation_and_operand_width() {
    // Input register %rdi. The ModR/M extension now determines the opcode.
    for (op, code, mode) in [
        (0x03, 0x81, 0xc7),
        (0x0b, 0x81, 0xcf),
        (0x13, 0x81, 0xd7),
        (0x1b, 0x81, 0xdf),
        (0x23, 0x81, 0xe7),
        (0x2b, 0x81, 0xef),
        (0x33, 0x81, 0xf7),
        (0x3b, 0x81, 0xff),
        (0x85, 0xf7, 0xc7),
    ] {
        let original = [0x48, op, 0x3d, 0, 0, 0, 0];
        let mut output = [0x48, code, mode, 0xff, 0xff, 0xff, 0xff];
        let check = |data: &[u8], target| Table::default().check(&original, data, 0, &rela(42, 3), target);
        assert_eq!(check(&output, u64::MAX), Ok(0..7));
        assert!(matches!(check(&output, 0xffff_ffff), Err(Error::Contradiction(_))));
        output[2] ^= 8;
        assert!(matches!(check(&output, u64::MAX), Err(Error::Contradiction(_))));
    }
}

#[test]
fn no_rewrite_from_an_unknown_instruction_or_addend() {
    for (data, kind, addend) in [
        (vec![0x67, 0x48, 0x8b, 5], 42, -4), // address-size override
        (vec![0xb8, 0x48, 0x8b, 5], 42, -4), // opcode appears inside an immediate
        (vec![0x48, 0x8b, 4], 42, -4),       // SIB, not RIP-relative
        (vec![0x48, 0x8b, 5], 41, -4),       // type disagrees with REX
        (vec![0x8b, 5], 42, -4),
        (vec![0x48, 0x8b, 5], 42, -3),
        (vec![0xff, 0x15], 43, -4),
        (vec![], 41, -4),
    ] {
        let r = Rela { addend, ..rela(kind, data.len() as u64) };
        let mut original = data;
        original.extend_from_slice(&[0; 4]);
        assert!(matches!(Table::default().check(&original, &original, 0, &r, 0), Err(Error::Unsupported(_))));
    }
}

#[test]
fn an_ordinary_field_end_cannot_authorize_a_rewrite_inside_an_immediate() {
    let mov = [0x4c, 0x8b, 0x2d, 0, 0, 0, 0];
    let lea = [0x4c, 0x8d, 0x2d, 0, 0, 0, 0];
    let check = |original: &[u8], actual: &[u8], rows: &[Rela]| {
        bald_validate_got::fields::check::<Error>(original, actual, 0, rows, &mut Table::default(), |r| {
            Ok(if r.kind == 10 { 0 } else { r.offset + 4 })
        })
    };
    let rows = [rela(42, 3), rela(42, 10)];
    assert_eq!(check(&mov.repeat(2), &lea.repeat(2), &rows), Ok(2));
    // The second apparent MOV begins four bytes into a MOVABS immediate.
    // The intervening ABS32 is valid as a field, but says nothing about
    // the instruction boundary immediately after it.
    let prefix = [0x48, 0xb8, 0, 0, 0, 0];
    let original = [mov.as_slice(), &prefix, &mov].concat();
    let actual = [lea.as_slice(), &prefix, &lea].concat();
    let rows = [rela(42, 3), Rela { addend: 0, ..rela(10, 9) }, rela(42, 16)];
    assert!(matches!(check(&original, &actual, &rows), Err(Error::Unsupported(_))));
}
