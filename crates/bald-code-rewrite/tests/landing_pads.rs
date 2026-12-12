use bald_code_rewrite::{Kind, LandingPads};

#[test]
fn observations_preserve_raw_bytes_and_short_sources_keep_their_bytes() {
    let pad = [0xf3, 0x0f, 0x1e, 0xfa];
    let nop = [0x0f, 0x1f, 0x40, 0];
    let mut image = [pad, pad, [0x90; 4]].concat();
    let rewrite = LandingPads::new(Kind::X64, vec![(0, true), (4, false), (8, true)]);
    rewrite.apply(&mut image).unwrap();
    assert_eq!(image, [nop, pad, [0x90; 4]].concat());
    assert_eq!(rewrite.observed().unwrap(), &[pad, pad, [0x90; 4]]);
    assert!(rewrite.apply(&mut image).is_none());
}

#[test]
fn overlapping_groups_observe_the_same_unmodified_instruction() {
    let parent = LandingPads::new(Kind::X64, vec![(0, true)]);
    let alias = LandingPads::new(Kind::X64, vec![(1, true)]);
    let mut image = [0xf3, 0x0f, 0x1e, 0xfa, 0xc3];
    parent.observe(&image).unwrap();
    alias.observe(&image).unwrap();
    parent.apply_observed(&mut image).unwrap();
    alias.apply_observed(&mut image).unwrap();
    assert_eq!(alias.observed().unwrap(), &[[0x0f, 0x1e, 0xfa, 0xc3]]);
    assert_eq!(image, [0x0f, 0x1f, 0x40, 0, 0xc3]);
}

#[test]
fn same_length_groups_keep_their_own_sites_across_intervening_writes() {
    let mut image = [Kind::X64.pad(), Kind::X64.nop()].concat();
    let left = LandingPads::new(Kind::X64, vec![(0, true)]);
    let right = LandingPads::new(Kind::X64, vec![(4, true)]);
    left.observe(&image).unwrap();
    right.observe(&image).unwrap();
    image[4..].copy_from_slice(&Kind::X64.pad());
    right.apply_observed(&mut image).unwrap();
    left.apply_observed(&mut image).unwrap();
    assert_eq!(image, [Kind::X64.nop(), Kind::X64.pad()].concat());
}
