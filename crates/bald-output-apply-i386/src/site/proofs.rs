use super::{ApplyInput, GotRewrite, apply};
use bald_elf_i386::{Got32Use, got32_use};
use bald_elf_types::{R_386_GOT32, R_386_GOT32X, R_386_PC32};

fn word(bytes: &[u8], offset: usize) -> u32 {
    u32::from_le_bytes([bytes[offset], bytes[offset + 1], bytes[offset + 2], bytes[offset + 3]])
}

// A valid, complete branch and an assigned slot never need a diagnostic.
#[allow(dead_code, reason = "Kani stub for an unreachable diagnostic")]
fn unexpected_error(_: impl Into<String>) -> anyhow::Error {
    unreachable!()
}
#[allow(dead_code, reason = "Kani stub for an unreachable diagnostic")]
fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
    unreachable!()
}
#[allow(dead_code, reason = "Kani stub for an unreachable diagnostic")]
fn unexpected_drop(_: &mut anyhow::Error) {
    unreachable!()
}
#[allow(dead_code, reason = "Kani stub for an unreachable diagnostic")]
fn unexpected_message<T: ?Sized>(_: &T) -> String {
    unreachable!()
}

// An allocated, non-IFUNC GNU site eligible for local binding. Take the
// movement decision after resolution, the selected slot and the target
// value it will hold as inputs. The addend of a branch to the slot is zero.
#[kani::proof]
#[kani::stub(bald_error::unsupported, unexpected_error)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_drop)]
#[kani::stub(<anyhow::Error as std::string::ToString>::to_string, unexpected_message)]
#[kani::unwind(5)]
fn got32_branches_reach_the_target_after_loading() {
    let (pic, moves, call, suffix, relax): (bool, bool, bool, bool, bool) = kani::any();
    let (page, symbol, slot, got, slide): (u32, u32, u32, u32, u32) = kani::any();
    let bias = if pic { slide } else { 0 };
    let loaded = if moves { symbol.wrapping_add(bias) } else { symbol };
    let base = kani::any::<u8>() & 7;
    kani::assume(base != 4); // SIB addressing has a different encoding.
    let kind = if relax { R_386_GOT32X } else { R_386_GOT32 };
    let mut bytes: [u8; 8] = kani::any();
    bytes[1] = 0xff;
    bytes[2] = (if call { 0x90 } else { 0xa0 }) | base;
    let original = bytes;
    let pad: u8 = kani::any();
    let form = got32_use(&bytes, 3, (pic, moves), kind, 0);
    let need_slot = form == Got32Use::Slot;
    let retained = form.retained((kind, 3, 0), suffix);
    let rewrite = GotRewrite::from_use(form);
    assert_eq!(rewrite.is_none(), need_slot);
    if let Some(op) = rewrite {
        assert!(
            op.write(&mut bytes, 3, symbol.into(), (page.into(), got.into()), (suffix, pad), &|_| unreachable!())
                .is_ok()
        );
        let prefix = call && !suffix;
        let field = if prefix { 3 } else { 2 };
        assert_eq!(retained, (R_386_PC32, field as u64, -4));
        assert_eq!(bytes[field - 1], if call { 0xe8 } else { 0xe9 });
        assert_eq!(bytes[if prefix { 1 } else { 6 }], if call { pad } else { 0x90 });
        let pc = page.wrapping_add(bias).wrapping_add(field as u32 + 4);
        let actual = pc.wrapping_add(word(&bytes, field));
        assert_eq!(actual, loaded);
        kani::cover!(pic && moves && call && suffix && pc < page, "suffix call wraps at load");
        kani::cover!(pic && moves && !call && bias != 0, "jump to a moving target");
        kani::cover!(!pic && !moves && prefix, "fixed executable with prefix padding");
    } else {
        let input = ApplyInput {
            offset: 3,
            rtype: kind,
            symbol: symbol.into(),
            addend: 0,
            place: i64::from(page) + 3,
            thread_pointer: 0,
            tls_base: 0,
            got: got.into(),
            got_slot: Some(slot.into()),
            relax_desc: false,
            lld: false,
        };
        assert!(apply(&mut bytes, input, &|_| unreachable!()).is_ok());
        assert_eq!(retained, (kind, 3, 0));
        assert_eq!(bytes[1], original[1]);
        assert_eq!(bytes[2], original[2]);
        let referenced = got.wrapping_add(bias).wrapping_add(word(&bytes, 3));
        assert_eq!(referenced, slot.wrapping_add(bias));
        kani::cover!(pic && !moves && relax && call && bias != 0 && symbol == 0, "fixed weak call");
        kani::cover!(pic && !moves && relax && !call && bias != 0 && symbol != 0, "fixed absolute jump");
        kani::cover!(!relax && moves && pic, "plain GOT32 retains its slot");
    }
    assert_eq!(need_slot, !relax || pic && !moves);
    assert_eq!(bytes[0], original[0]);
    assert_eq!(bytes[7], original[7]);
}
