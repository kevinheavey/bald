#[kani::proof]
#[kani::unwind(8)]
fn block_hash_stops_at_first_nul() {
    let bytes: [u8; 7] = kani::any();
    let n = 4 + usize::from(kani::any::<u8>() & 3);
    let seed: u32 = kani::any();
    // For a full nonzero block, collect the degree-four seed term
    // separately. Evaluate the suffix by Horner's rule.
    let full = !bytes[..4].contains(&0);
    let mut hash = if full { seed.wrapping_mul(33u32.pow(4)) } else { seed };
    let mut suffix = 0;
    if full {
        for &b in &bytes[..4] {
            suffix = suffix * 33 + u32::from(b);
        }
        hash = hash.wrapping_add(suffix);
    }
    for &b in &bytes[if full { 4 } else { 0 }..n] {
        if b == 0 {
            break;
        }
        hash = hash.wrapping_mul(33).wrapping_add(u32::from(b));
    }
    assert_eq!(super::gnu_hash_blocks(seed, &bytes[..n]), hash);
    kani::cover!(bytes[0] != 0 && bytes[1] == 0 && bytes[2] == 1, "borrow across a zero lane");
}
