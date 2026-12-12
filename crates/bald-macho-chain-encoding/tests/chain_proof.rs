#![cfg(kani)]
use bald_macho_chain_encoding::Stride;
use bald_macho_chain_encoding::{
    Auth, ImportRecordId, PreparedFixupKind, decode_auth, inline_bind_addend_fits, join_link, next_max, pack,
    pack_arm64e, split_link,
};

#[kani::proof]
fn addend_roundtrip() {
    let (arm, signed, raw, idx, addend, next): (bool, bool, u64, u32, i64, u64) = kani::any();
    kani::assume(idx < (1 << 24) && next < if arm { 2048 } else { 4096 });
    let auth = (arm && signed).then_some(decode_auth(raw).0);
    let inline = inline_bind_addend_fits(arm, auth, addend);
    let on_record = if inline { 0 } else { addend };
    let kind = PreparedFixupKind::Bind { record: ImportRecordId::new(idx), addend: if inline { addend } else { 0 } };
    let word = check_rechain(kind, arm, auth, next);
    assert!(word & 0xff_ffff == u64::from(idx));
    let decoded = if arm {
        assert!(word >> 62 == if signed { 3 } else { 1 } && (word >> 51) & 2047 == next && (word >> 24) & 255 == 0);
        if signed {
            assert!((word ^ raw) & (0x7ffff << 32) == 0);
            0
        } else {
            (word << 13) as i64 >> 45
        }
    } else {
        assert!(word >> 63 == 1 && (word >> 51) & 4095 == next && (word >> 32) & 0x7ffff == 0);
        ((word >> 24) & 255) as i64
    };
    assert!(decoded + on_record == addend);
    assert!(
        inline
            == if !arm {
                u8::try_from(addend).is_ok()
            } else if signed {
                addend == 0
            } else {
                (-262144..262144).contains(&addend)
            }
    );
}

// Incremental linking may insert a new pointer (packed with next = 0)
// or keep an existing one whose previous successor was arbitrary.
fn check_rechain(kind: PreparedFixupKind, arm: bool, auth: Option<Auth>, next: u64) -> u64 {
    let encode = |n| {
        (if arm {
            pack_arm64e(kind, auth, Stride::checked(n).unwrap())
        } else {
            pack(kind, Stride::checked(n).unwrap())
        })
        .ok()
        .unwrap()
    };
    let old: u64 = kani::any();
    assert!(next_max(arm) == if arm { 2047 } else { 4095 });
    kani::assume(old <= next_max(arm));
    let (payload, stride) = split_link(encode(old), arm);
    assert!(stride == old && payload == encode(0));
    let word = encode(next);
    assert!(
        (if arm {
            join_link(payload, Stride::<true>::checked(next).unwrap())
        } else {
            join_link(payload, Stride::<false>::checked(next).unwrap())
        }) == word
    );
    word
}

#[kani::proof]
#[kani::stub(std::fmt::format, unexpected_diagnostic)]
fn tagged_and_authenticated_rebases_roundtrip() {
    let (arm, signed, raw, target, next): (bool, bool, u64, u64, u64) = kani::any();
    let auth = (arm && signed).then_some(decode_auth(raw).0);
    let bits = if arm { 43 } else { 36 };
    let low = (1u64 << bits) - 1;
    let tag = 0xffu64 << 56;
    kani::assume(next < if arm { 2048 } else { 4096 });
    kani::assume(if auth.is_some() { target <= u64::from(u32::MAX) } else { target & !(low | tag) == 0 });
    let word = check_rechain(PreparedFixupKind::Rebase { target }, arm, auth, next);
    assert!(word >> 51 == next | (u64::from(auth.is_some()) << 12));
    if auth.is_some() {
        assert!(word & 0xffff_ffff == target);
        assert!((word ^ raw) & (0x7ffff << 32) == 0);
    } else {
        assert!((word & low) | ((word >> bits) << 56) == target);
        if !arm {
            assert!((word >> 44) & 0x7f == 0);
        }
    }
}

// Formatting a rejection of a representable target is a proof failure.
// Keep the formatter itself outside the bit-level proof.
pub fn unexpected_diagnostic(_: std::fmt::Arguments<'_>) -> String {
    panic!("valid rebase rejected")
}
