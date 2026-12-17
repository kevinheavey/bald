//! Whether linker-made stubs reach the slots they load through, checked once
//! over both areas' extremes: a script can place them apart.
use bald_layout_merge_types::OutputSection;

/// Every byte of `code` reaches every byte of `slots` with a signed 32-bit
/// displacement from the end of an instruction inside `code`.
pub fn disp32(code: &OutputSection, slots: &OutputSection) -> bool {
    let low = i128::from(slots.addr) - i128::from(code.addr) - i128::from(code.size);
    let high = i128::from(slots.addr) + i128::from(slots.size) - i128::from(code.addr);
    low >= i128::from(i32::MIN) && high <= i128::from(i32::MAX)
}

/// An ADRP anywhere in `code` reaches every page of `slots` (±4 GiB).
pub fn adrp(code: &OutputSection, slots: &OutputSection) -> bool {
    let page = |address: u64| i128::from(address >> 12);
    let last = |section: &OutputSection| section.addr + section.size.saturating_sub(1);
    let low = page(slots.addr) - page(last(code));
    let high = page(last(slots)) - page(code.addr);
    low >= -(1 << 20) && high < 1 << 20
}
