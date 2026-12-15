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

#[test]
fn rex2_relaxations_preserve_register_width_opcode_and_instruction_extent() {
    // movq foo@GOTPCREL(%rip), %r27; addq foo@GOTPCREL(%rip), %r19
    let original = [0xd5, 0x4c, 0x8b, 0x1d, 0, 0, 0, 0, 0xd5, 0x48, 0x03, 0x1d, 0, 0, 0, 0, 0xc3];
    let rows = [rela(43, 4), rela(43, 12)];
    let check = |before: &[u8], after: &[u8], rows: &[Rela]| {
        bald_validate_got::fields::check::<Error>(before, after, 0x1000, rows, &mut Table::default(), |_| Ok(0x1020))
    };
    for mov in [[0xd5, 0x4c, 0x8d, 0x1d, 24, 0, 0, 0], [0xd5, 0x19, 0xc7, 0xc3, 0x20, 0x10, 0, 0]] {
        let mut out = [mov.as_slice(), &[0xd5, 0x18, 0x81, 0xc3, 0x20, 0x10, 0, 0, 0xc3]].concat();
        assert_eq!(check(&original, &out, &rows), Ok(2));
        for i in 0..out.len() {
            out[i] ^= 1;
            assert!(check(&original, &out, &rows).is_err(), "changed byte {i}");
            out[i] ^= 1;
        }
        for bit in [0x80, 0x40, 0x20, 0x10, 0x08, 0x04, 0x02, 0x01] {
            let mut bad = original;
            bad[1] ^= bit;
            assert!(check(&bad, &out, &rows).is_err());
        }
        let embedded = [&[0x48, 0xb8], original.as_slice()].concat();
        assert!(check(&embedded, &[&[0x48, 0xb8], out.as_slice()].concat(), &[rela(43, 6), rela(43, 14)]).is_err());
    }
    // A real slot remains valid with the same input instruction.
    let mut table = Table::client_with_locals(true, &[(0x1008, 0x1020)].into());
    assert_eq!(table.check(&original, &original, 0x1000, &rows[0], 0x1020), Ok(0..8));
    table.finish().unwrap();
}

#[test]
fn rex2_immediates_respect_signed_and_unsigned_limits() {
    for (payload, immediate, min, max) in
        [(0x4c, 0x19, i128::from(i32::MIN), i128::from(i32::MAX)), (0x44, 0x11, 0, i128::from(u32::MAX))]
    {
        let before = [0xd5, payload, 0x8b, 0x1d, 0, 0, 0, 0];
        for target in [min - 1, min, max, max + 1] {
            let mut after = [0xd5, immediate, 0xc7, 0xc3, 0, 0, 0, 0];
            after[4..].copy_from_slice(&(target as u32).to_le_bytes());
            let result = Table::default().check(&before, &after, 0, &rela(43, 4), target as u64);
            assert_eq!(result.is_ok(), (min..=max).contains(&target), "target {target}");
        }
    }
}

#[test]
fn gotpcrel_unrelaxed_operands_require_the_same_instruction_and_slot() {
    for (start, input) in [
        (0, [0xf3, 0x0f, 0x7e, 0x0d, 0, 0, 0, 0]),
        (1, [0x90, 0x0f, 0x16, 5, 0, 0, 0, 0]),
        (2, [0x90, 0x90, 0xff, 0x35, 0, 0, 0, 0]),
        (1, [0x90, 0x48, 0x39, 0x15, 0, 0, 0, 0]),
        (1, [0x90, 0x4c, 0x39, 0x2d, 0, 0, 0, 0]),
        (0, [0x48, 0x0f, 0x45, 0x1d, 0, 0, 0, 0]),
        (0, [0x48, 0x0f, 0x44, 0x15, 0, 0, 0, 0]),
        (0, [0x4c, 0x0f, 0x43, 0x25, 0, 0, 0, 0]),
        (0, [0x48, 0x0f, 0x4d, 0x0d, 0, 0, 0, 0]),
        (0, [0xf2, 0x0f, 0x10, 0x0d, 0, 0, 0, 0]),
    ] {
        let check = |before: &[u8], after: &[u8], kind| {
            Table::client_with_locals(true, &[(0x1008, 0x1020)].into()).check(
                before,
                after,
                0x1000,
                &rela(kind, 4),
                0x1020,
            )
        };
        assert_eq!(check(&input, &input, 9), Ok(start..8));
        for i in start..8 {
            let mut changed = input;
            changed[i] ^= 1;
            assert!(matches!(check(&input, &changed, 9), Err(Error::Contradiction(_))));
        }
        assert!(matches!(check(&input, &input, 41), Err(Error::Unsupported(_))));
    }
    let embedded = [0xb8, 0x0f, 0x16, 5, 0, 0, 0, 0];
    assert!(matches!(Table::default().check(&embedded, &embedded, 0, &rela(9, 4), 0), Err(Error::Unsupported(_))));
}

#[test]
fn pinsrq_keeps_its_lane_and_uses_the_end_of_the_instruction() {
    let input = [0x66, 0x48, 0x0f, 0x3a, 0x22, 5, 5, 0, 0, 0, 1];
    let check = |before: &[u8], after: &[u8], addend| {
        Table::client_with_locals(true, &[(0x1010, 0x1020)].into()).check(
            before,
            after,
            0x1000,
            &Rela { addend, ..rela(9, 6) },
            0x1020,
        )
    };
    assert_eq!(check(&input, &input, -5), Ok(0..11));
    for i in 0..input.len() {
        let mut changed = input;
        changed[i] ^= 1;
        assert!(matches!(check(&input, &changed, -5), Err(Error::Contradiction(_))));
    }
    assert!(matches!(check(&input, &input, -4), Err(Error::Unsupported(_))));
    assert!(matches!(check(&input[..10], &input[..10], -5), Err(Error::Unsupported(_))));
}

#[test]
fn testb_checks_the_low_slot_byte_and_keeps_its_immediate_mask() {
    let input = [0xf6, 0x05, 1, 0, 0, 0, 0x1f];
    let check = |before: &[u8], after: &[u8], kind, addend| {
        Table::client_with_locals(true, &[(0x1008, 0x1020)].into()).check(
            before,
            after,
            0x1000,
            &Rela { addend, ..rela(kind, 2) },
            0x1020,
        )
    };
    assert_eq!(check(&input, &input, 9, -5), Ok(0..7));
    for i in 0..input.len() {
        let mut changed = input;
        changed[i] ^= 1;
        assert!(matches!(check(&input, &changed, 9, -5), Err(Error::Contradiction(_))));
    }
    for i in [0, 1] {
        let mut bad = input;
        bad[i] ^= 1;
        assert!(matches!(check(&bad, &bad, 9, -5), Err(Error::Unsupported(_))));
    }
    assert!(matches!(check(&input, &input, 9, -4), Err(Error::Unsupported(_))));
    assert!(matches!(check(&input, &input, 41, -5), Err(Error::Unsupported(_))));
    assert!(matches!(check(&input[..6], &input[..6], 9, -5), Err(Error::Unsupported(_))));
}
