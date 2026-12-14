#![cfg(kani)]
use bald_validate_elf::Rela;
use bald_validate_history::forward::{JumpError, checked_jump, route};

// Model one lookup in each already checked address map. Include an older
// forwarding entry, missing names, and a different body at the destination.
#[kani::proof]
#[kani::unwind(4)]
fn moved_body_preserves_the_old_identity() {
    let (site, previous, now): (u64, u64, u64) = kani::any();
    let prior: Option<u64> = kani::any();
    let displacement: i32 = kani::any();
    let (old, new): ([u8; 2], [u8; 2]) = kani::any();
    let moved: bool = kani::any();
    let result = checked_jump(
        site,
        false,
        displacement.to_le_bytes(),
        prior,
        |addr| (addr == previous).then_some(&old),
        |addr| (addr == now).then_some((&new, moved)),
    );

    let next = i128::from(site) + 5;
    let target = next + i128::from(displacement);
    let fits = next <= u64::MAX as i128 && (0..=u64::MAX as i128).contains(&target);
    let found = match prior {
        Some(entry) => entry == previous,
        None => site == previous,
    };
    let valid = fits && found && target == i128::from(now) && moved && old[0] == new[0] && old[1] == new[1];
    assert_eq!(matches!(result, Err(JumpError::Overflow)), !fits);
    assert_eq!(result.is_ok(), valid);
    if let Ok(addr) = result {
        assert_eq!(addr, now);
    }
    kani::cover!(valid && prior.is_none() && displacement == i32::MIN, "first move backwards");
    kani::cover!(valid && prior.is_some() && site != previous && previous != now, "successive moves");
    kani::cover!(!fits && target == i128::from(now), "wrapped instruction end");
    kani::cover!(fits && found && target == i128::from(now) && moved && old != new, "wrong body");
}

// Lookups model one decoded displacement and one verified jump. Other
// entries in either map are irrelevant to routing this field.
#[kani::proof]
fn route_requires_both_hops() {
    let (offset, kind, addend): (u64, u32, i64) = kani::any();
    let field = Rela { section: 1, symbol: 1, offset, kind, addend };
    let (decoded, via, site, body, canonical): (u64, u64, u64, u64, u64) = kani::any();
    let actual = route(&field, canonical, |at| (at == decoded).then_some(via), |at| (at == site).then_some(body));
    let permitted = kind == 4 && addend == -4 && offset == decoded && via == site && body == canonical;
    assert_eq!(actual, if permitted { site } else { canonical });
    kani::cover!(permitted && site != canonical, "retained call");
    kani::cover!(
        kind == 4 && addend == -4 && offset == decoded && via == site && body != canonical && via != canonical,
        "stale destination"
    );
}
