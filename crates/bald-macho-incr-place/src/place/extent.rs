/// A custom array ends at its cursor even when its allocation is larger.
#[inline(always)]
fn update_exact_extent(
    extent: &mut bald_macho_core::SectionExtent,
    previous: u64,
    cursor: u64,
    changed: &mut bool,
) -> Result<(), &'static str> {
    *changed |= cursor != previous;
    let size = extent.allocated();
    let tail = size.checked_sub(cursor).ok_or("custom section overflow")?;
    *extent = bald_macho_core::SectionExtent::checked(size, tail).unwrap();
    Ok(())
}
