use anyhow::Result;

/// Borrow the complete group before allocating its names or changing linker state.
#[inline]
pub(super) fn required_operands<'a, const N: usize>(
    argv: &mut impl Iterator<Item = &'a str>,
    option: &str,
) -> Result<[&'a str; N]> {
    take_group(argv).ok_or_else(|| bald_args_values::missing_operand(option))
}

#[inline]
pub(super) fn take_group<'a, const N: usize>(argv: &mut impl Iterator<Item = &'a str>) -> Option<[&'a str; N]> {
    let mut values = [""; N];
    for value in &mut values {
        *value = argv.next()?;
    }
    Some(values)
}
