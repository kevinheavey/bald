//! The kernel's pressure stall totals: how long every task on the machine
//! that had work waited at once.
use std::time::Duration;

/// How long, in all, every task on the machine that had work waited for
/// I/O or for memory at once: the kernel's `full` pressure stall totals.
/// None where the kernel keeps none.
pub fn stalled_total() -> Option<Duration> {
    if !cfg!(target_os = "linux") {
        return None;
    }
    let full = |path: &str| full_total(&std::fs::read_to_string(path).ok()?);
    Some(Duration::from_micros(full("/proc/pressure/io")?.saturating_add(full("/proc/pressure/memory")?)))
}

/// The `full` line's total microseconds of a pressure stall file.
fn full_total(text: &str) -> Option<u64> {
    let line = text.lines().find(|line| line.starts_with("full "))?;
    line.split(' ').find_map(|field| field.strip_prefix("total="))?.parse().ok()
}

#[cfg(test)]
mod tests {
    #[test]
    fn pressure_totals_are_read_from_the_full_line() {
        let text = "some avg10=1.87 avg60=5.70 avg300=5.63 total=15436901630\n\
                    full avg10=1.83 avg60=5.33 avg300=5.25 total=12841488334\n";
        assert_eq!(super::full_total(text), Some(12_841_488_334));
        assert_eq!(super::full_total("some avg10=0.00 avg60=0.00 avg300=0.00 total=7\n"), None);
        assert_eq!(super::full_total("full avg10=0.00 total=x\n"), None);
    }
}
