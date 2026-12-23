use anyhow::{Context, Result, bail};
use std::ops::Range;

pub fn add(left: u64, right: u64, what: &str) -> Result<u64> {
    left.checked_add(right).ok_or_else(|| bald_error::implementation::missing_message(format!("{what} overflows u64")))
}

pub fn output_range(output_len: usize, offset: u64, width: usize, what: &str) -> Result<Range<usize>> {
    let start = usize::try_from(offset).map_err(|error| {
        bald_error::implementation::integer_context_message(error, format!("{what} offset exceeds usize"))
    })?;
    let end = start
        .checked_add(width)
        .ok_or_else(|| bald_error::implementation::missing_message(format!("{what} range overflows usize")))?;
    if end > output_len {
        return Err(bald_error::implementation::message(format!(
            "{what} range {start:#x}..{end:#x} exceeds the {output_len:#x}-byte relocatable output"
        )));
    }
    Ok(start..end)
}

pub fn align_up(value: u64, alignment: u64, what: &str) -> Result<u64> {
    let alignment = alignment.max(1);
    if !alignment.is_power_of_two() {
        bail!("{what} alignment {alignment} is not a power of two");
    }
    bald_arithmetic::checked_align_up_pow2(value, alignment).with_context(|| format!("{what} alignment overflows u64"))
}

pub fn byte_size(count: usize, width: u64, what: &str) -> Result<u64> {
    u64::try_from(count)
        .ok()
        .and_then(|count| count.checked_mul(width))
        .with_context(|| format!("{what} size overflows u64"))
}

#[cfg(test)]
mod tests {
    use super::{add, output_range};

    #[test]
    fn output_ranges_reject_offset_and_end_overflow() {
        let offset = output_range(8, u64::MAX, 1, "test").unwrap_err();
        assert!(offset.to_string().contains("usize"), "{offset}");

        let end = output_range(8, 7, 2, "test").unwrap_err();
        assert!(end.to_string().contains("exceeds"), "{end}");
    }

    #[test]
    fn output_boundaries_include_empty_end_ranges() {
        assert_eq!(output_range(8, 0, 8, "contents").unwrap(), 0..8);
        assert_eq!(output_range(8, 8, 0, "contents").unwrap(), 8..8);
        assert!(output_range(8, 9, 0, "contents").is_err());
        assert_eq!(add(u64::MAX, 0, "layout").unwrap(), u64::MAX);
        assert_eq!(add(u64::MAX, 1, "layout").unwrap_err().to_string(), "layout overflows u64");
    }
}
