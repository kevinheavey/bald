use bald_elf_types::{R_X86_64_GOTPCREL, R_X86_64_REX_GOTPCRELX};
use bald_x86_got_relax::{GotUse, classify_gotpcrel_for};
#[test]
fn both_dialects_relax_only_complete_legacy_load_and_call_instructions() {
    for bytes in [&[0x48, 0x8b, 0x05, 0, 0, 0, 0][..], &[0xff, 0x15, 0, 0, 0, 0][..]] {
        let offset = bytes.len() as u64 - 4;
        for lld in [false, true] {
            assert!(classify_gotpcrel_for(R_X86_64_GOTPCREL, bytes, offset, -4, true, lld) != GotUse::Slot);
            assert!(classify_gotpcrel_for(R_X86_64_GOTPCREL, bytes, offset, -3, true, lld) == GotUse::Slot);
            // Outside code the bytes promise no instruction.
            assert!(classify_gotpcrel_for(R_X86_64_GOTPCREL, bytes, offset, -4, false, lld) == GotUse::Slot);
        }
    }
    let bytes = [0x48, 0x8b, 0x05, 0, 0, 0, 0];
    for lld in [false, true] {
        assert!(classify_gotpcrel_for(R_X86_64_REX_GOTPCRELX, &bytes, 3, -4, true, lld) == GotUse::RelaxMovToLea);
    }
}

#[test]
fn only_reachable_absolute_values_get_immediate_encodings() {
    use bald_x86_got_relax::GotWrite;
    let immediate = |kind, pic, symbol| {
        matches!(GotWrite::decide(kind, R_X86_64_REX_GOTPCRELX, pic, true, (symbol, -4, 0)), GotWrite::Immediate(_))
    };
    for kind in [GotUse::RelaxCallToDirect, GotUse::RelaxJumpToDirect, GotUse::Slot] {
        assert!(!immediate(kind, false, 0));
    }
    for kind in [GotUse::RelaxMovToLea, GotUse::RelaxAluToImmediate] {
        for limit in [i64::from(i32::MIN), i64::from(i32::MAX)] {
            assert!(immediate(kind, false, limit));
            assert!(!immediate(kind, true, limit));
            assert!(!immediate(kind, false, limit + limit.signum()));
        }
    }
}

#[test]
fn immediate_rewrites_preserve_rex_width_and_extended_destination() {
    use bald_elf_types::{R_X86_64_CODE_4_GOTPCRELX, R_X86_64_GOTPCRELX};
    use bald_x86_got_relax::GotWrite;
    // GNU/LLD immediate encodings: movl $imm,%r9d; subl $imm,%r11d;
    // testl $imm,%r10d; APX movl $imm,%r25d.
    for (rtype, input, expected) in [
        (R_X86_64_REX_GOTPCRELX, vec![0x44, 0x8b, 0x0d], vec![0x41, 0xc7, 0xc1]),
        (R_X86_64_REX_GOTPCRELX, vec![0x44, 0x2b, 0x1d], vec![0x41, 0x81, 0xeb]),
        (R_X86_64_REX_GOTPCRELX, vec![0x44, 0x85, 0x15], vec![0x41, 0xf7, 0xc2]),
        (R_X86_64_CODE_4_GOTPCRELX, vec![0xd5, 0x44, 0x8b, 0x0d], vec![0xd5, 0x11, 0xc7, 0xc1]),
        // A previous instruction ending with a REX-like byte is untouched.
        (R_X86_64_GOTPCRELX, vec![0x44, 0x2b, 0x1d], vec![0x44, 0x81, 0xeb]),
    ] {
        let mut bytes = input;
        let offset = bytes.len();
        bytes.extend_from_slice(&[0; 4]);
        // The last case's preceding byte is outside the classified instruction;
        // classify it separately, just as the scanner does at its boundary.
        let kind = if rtype == R_X86_64_GOTPCRELX {
            GotUse::RelaxAlu32ToImmediate
        } else {
            classify_gotpcrel_for(rtype, &bytes, offset as u64, -4, true, false)
        };
        assert!(kind != GotUse::Slot);
        let GotWrite::Immediate(plan) = GotWrite::decide(kind, rtype, false, true, (42, -4, 0)) else {
            panic!("expected an immediate encoding");
        };
        assert_eq!(plan.rewrite(&mut bytes, offset), 42);
        assert_eq!(&bytes[..offset], expected);
    }
}

#[test]
fn legacy_gotpcrel_never_takes_an_immediate() {
    use bald_x86_got_relax::GotWrite;
    // `movb $0x4c, %dl; movl sym@GOTPCREL(%rip), %ecx`: the 0x4c is not a
    // REX prefix, but a legacy relocation does not say so.
    let bytes = [0xb2, 0x4c, 0x8b, 0x0d, 0, 0, 0, 0];
    for lld in [false, true] {
        let kind = classify_gotpcrel_for(R_X86_64_GOTPCREL, &bytes, 4, -4, true, lld);
        assert!(kind != GotUse::Slot);
        for absolute in [false, true] {
            assert!(matches!(
                GotWrite::decide(kind, R_X86_64_GOTPCREL, false, absolute, (42, -4, 0)),
                GotWrite::PcRelative
            ));
        }
        // Out of PC reach it keeps the slot rather than take the immediate.
        assert!(matches!(GotWrite::decide(kind, R_X86_64_GOTPCREL, false, true, (42, -4, 1 << 40)), GotWrite::Slot));
    }
}

#[test]
fn non_rex_gotpcrelx_checks_one_complete_field_in_both_dialects() {
    use bald_elf_types::R_X86_64_GOTPCRELX;
    for (op, gnu, lld) in [
        (0x8b, GotUse::RelaxMov32ToLea, GotUse::RelaxMov32ToLea),
        (0x85, GotUse::RelaxAlu32ToImmediate, GotUse::Slot),
        (0x2b, GotUse::RelaxAlu32ToImmediate, GotUse::Slot),
    ] {
        let bytes = [0x4c, op, 0x0d, 0, 0, 0, 0];
        for (dialect, expected) in [(false, gnu), (true, lld)] {
            let classify = |s: &[u8], off| classify_gotpcrel_for(R_X86_64_GOTPCRELX, s, off, -4, true, dialect);
            assert!(classify(&bytes[1..], 2) == expected);
            assert!(classify(&bytes[1..6], 2) == GotUse::Slot);
            assert!(classify(&bytes, 3) == GotUse::Slot);
            assert!(classify(&bytes[1..], u64::MAX) == GotUse::Slot);
        }
    }
}
