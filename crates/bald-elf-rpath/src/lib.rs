/// GNU ld deduplicates a colon-bounded sequence already in the joined
/// path; LLD preserves each option value in encounter order.
pub fn join(paths: &[String], lld: bool) -> Option<String> {
    if paths.is_empty() {
        return None;
    }
    if let [path] = paths {
        return Some(path.clone());
    }
    if lld {
        return Some(paths.join(":"));
    }
    let mut joined = String::new();
    let mut first = true;
    // What stands between two colons of `joined`. A sequence in it starts with one of these.
    let mut parts = std::collections::HashSet::new();
    for path in paths {
        let (start, rest) = path.split_once(':').map_or((path.as_str(), None), |(start, rest)| (start, Some(rest)));
        let duplicate = parts.contains(start)
            && (rest.is_none()
                || joined.match_indices(path.as_str()).any(|(at, _)| {
                    (at == 0 || joined.as_bytes()[at - 1] == b':')
                        && (at + path.len() == joined.len() || joined.as_bytes()[at + path.len()] == b':')
                }));
        if duplicate {
            continue;
        }
        if !first {
            joined.push(':');
        }
        joined.push_str(path);
        parts.extend(path.split(':'));
        first = false;
    }
    Some(joined)
}

#[test]
fn gnu_duplicates_are_the_sequences_between_colons() {
    let names = ["", "a", "b", "ab", ":", "a:", ":a", "a:b", "b:a", "a:ab", "a:b:a"];
    for case in 0..names.len().pow(4) {
        let paths: Vec<String> = (0..4).map(|i| names[case / names.len().pow(i) % names.len()].to_owned()).collect();
        let mut expected = paths[0].clone();
        for path in &paths[1..] {
            if !format!(":{expected}:").contains(&format!(":{path}:")) {
                expected = format!("{expected}:{path}");
            }
        }
        assert_eq!(join(&paths, false), Some(expected), "{paths:?}");
    }
}
