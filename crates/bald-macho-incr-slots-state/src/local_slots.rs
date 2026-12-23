//! Compact ownership, independent of a changed object's local symbol ordering.
pub const WIDTH: usize = 16;
#[derive(Clone, Copy)]
pub struct LocalSlot {
    pub object: u32,
    pub slot: u64,
}
#[derive(Default)]
pub struct LocalSlots(Vec<u8>);
impl LocalSlots {
    pub fn copy_from(bytes: &[u8]) -> Self {
        assert!(bytes.len().is_multiple_of(WIDTH));
        Self(bytes.to_vec())
    }
    pub fn push(&mut self, slot: LocalSlot) {
        let last = self.0.len().saturating_sub(WIDTH);
        if let Some(count) = extended(&self.0[last..], slot) {
            self.0[last + 4..last + 8].copy_from_slice(&count.to_le_bytes());
        } else {
            self.0.extend_from_slice(&slot.object.to_le_bytes());
            self.0.extend_from_slice(&1u32.to_le_bytes());
            self.0.extend_from_slice(&slot.slot.to_le_bytes());
        }
    }
    pub fn encoded(&self) -> &[u8] {
        &self.0
    }
    pub fn len(&self) -> usize {
        self.0.len() / WIDTH
    }
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
    pub fn retain_owners(&mut self, mut keep: impl FnMut(u32) -> bool) {
        let (mut from, mut to) = (0, 0);
        while from < self.0.len() {
            let row: [u8; WIDTH] = self.0[from..from + WIDTH].try_into().unwrap();
            let object = u32::from_le_bytes(row[..4].try_into().unwrap());
            if keep(object) {
                self.0[to..to + WIDTH].copy_from_slice(&row);
                to += WIDTH;
            }
            from += WIDTH;
        }
        self.0.truncate(to);
    }
}
/// The count of the run in `row` with `slot` added, if there is a run, `slot`
/// continues it and the count still fits.
fn extended(row: &[u8], slot: LocalSlot) -> Option<u32> {
    if row.is_empty() {
        return None;
    }
    let owner = u32::from_le_bytes(row[..4].try_into().unwrap());
    let count = u32::from_le_bytes(row[4..8].try_into().unwrap());
    let start = u64::from_le_bytes(row[8..16].try_into().unwrap());
    if owner == slot.object && start.checked_add(u64::from(count) * 8) == Some(slot.slot) {
        count.checked_add(1)
    } else {
        None
    }
}
