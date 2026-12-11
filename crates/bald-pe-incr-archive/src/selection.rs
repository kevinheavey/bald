//! Versioned index header: opaque records and duplicate order have distinct proofs.
//! Its second word's version: members' digests sum their names' shares.
const MAGIC: (u64, u64) = (u64::from_le_bytes(*b"BAPEORDS"), 0x54534f4852454450);
const THIN: u64 = 1 << 63;
pub fn prepend_order(members: &mut Vec<(u64, u64)>, order: u128, thin: bool) {
    let tag = (MAGIC.0, MAGIC.1 | if thin { THIN } else { 0 });
    members.splice(0..0, [tag, (order as u64, (order >> 64) as u64)]);
}
pub fn is_thin(index: &[(u64, u64)]) -> Option<bool> {
    let &(lo, hi) = index.first()?;
    (lo == MAGIC.0 && hi & !THIN == MAGIC.1).then_some(hi & THIN != 0)
}
pub fn split(index: &[(u64, u64)]) -> Option<(u128, &[(u64, u64)])> {
    is_thin(index)?;
    let &(lo, hi) = index.get(1)?;
    Some((lo as u128 | ((hi as u128) << 64), index.get(2..)?))
}
