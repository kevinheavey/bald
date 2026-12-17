/// A custom array ends at its cursor even when its allocation is larger.
///
/// # Errors
/// When a changed object adds to a linker-made section, or the section overflows.
#[inline]
pub fn update_exact_extent(
    extent: &mut bald_macho_core::SectionExtent,
    previous: u64,
    cursor: u64,
    changed: &mut bool,
) -> Result<(), &'static str> {
    // Contents no atom placed (`-sectcreate`) are the linker's: keep them.
    if previous == 0 && extent.visible() != 0 {
        return if cursor == 0 { Ok(()) } else { Err("a changed object adds to a linker-made section") };
    }
    *changed |= cursor != previous;
    *extent = extent.with_used(cursor).ok_or("custom section overflow")?;
    Ok(())
}
