use super::Fixture;

/// `(start, end)` of every FDE in `file`'s `.eh_frame`, in section order,
/// from `readelf --debug-dump=frames`.
pub fn fde_ranges(f: &Fixture, file: &str) -> Vec<(u64, u64)> {
    f.readelf(&["--debug-dump=frames"], file)
        .lines()
        .filter(|line| line.contains(" FDE "))
        .filter_map(|line| {
            let (start, end) = line.split_once("pc=")?.1.split_once("..")?;
            let hex = |text: &str| u64::from_str_radix(text.trim(), 16).ok();
            Some((hex(start)?, hex(end)?))
        })
        .collect()
}
