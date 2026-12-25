//! Lists of names in one word.

/// The first name of a list, and what follows its separator. Empty names do not count.
pub fn next_name<'a>(list: &'a str, separators: &[char]) -> Option<(&'a str, &'a str)> {
    let list = list.trim_start_matches(separators);
    if list.is_empty() {
        return None;
    }
    Some(list.split_once(separators).unwrap_or((list, "")))
}

/// Add the archives that `--exclude-libs` lists.
pub fn exclude(list: &str, archives: &mut Vec<String>) {
    let mut rest = list;
    while let Some((name, tail)) = next_name(rest, &[',', ':']) {
        archives.push(name.into());
        rest = tail;
    }
}
