//! Where the data of a section is, for `__start_`, `__stop_`, `__rodata_start`
//! and `__rodata_end`.
use hashbrown::HashMap;

/// The first address and the one past the last.
pub(crate) type Range = (u64, u64);

/// The section that bounds count a segment for. All .rodata segments are in
/// one without a name, and thread-locals in none.
fn section(name: &str, tls: bool) -> Option<&str> {
    if name.starts_with(".rodata") {
        Some("")
    } else if name.starts_with('.') || name.is_empty() || tls {
        // Only a C identifier can have bounds.
        None
    } else {
        Some(name)
    }
}

/// The smallest range around the `data` of each section in `named`, or `None`
/// if it has none. A segment comes with its name and whether it is thread-local.
pub(crate) fn ranges<'a>(
    named: impl Iterator<Item = &'a str>,
    data: impl Iterator<Item = (&'a str, bool, (usize, usize))>,
    span: impl Fn((usize, usize)) -> Range,
) -> HashMap<&'a str, Option<Range>> {
    let mut ranges = HashMap::new();
    for name in named {
        ranges.insert(name, None);
    }
    for (name, tls, key) in data {
        let Some(section) = section(name, tls) else { continue };
        let Some(&old) = ranges.get(section) else { continue };
        ranges.insert(section, Some(around(old, span(key))));
    }
    ranges
}

fn around(old: Option<Range>, (start, end): Range) -> Range {
    match old {
        Some((first, last)) => (if first < start { first } else { start }, if last > end { last } else { end }),
        None => (start, end),
    }
}

/// The first or the last address of a section's data, or `empty` without any.
pub(crate) fn bound(range: Option<Range>, first: bool, empty: u64) -> u64 {
    match range {
        Some((start, end)) => {
            if first {
                start
            } else {
                end
            }
        }
        None => empty,
    }
}
