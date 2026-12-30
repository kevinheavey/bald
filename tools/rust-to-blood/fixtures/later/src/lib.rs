//! Variables assigned later, and tables made from others under the same keys.
use std::collections::HashMap;

#[derive(Debug)]
pub struct Frames<'a> {
    parts: Vec<&'a str>,
    end: usize,
    name: String,
}
pub fn parse(text: &str) -> Result<Frames<'_>, String> {
    if text.is_empty() {
        return Err("nothing".into());
    }
    Ok(Frames { parts: text.split(',').collect(), end: text.len(), name: format!("<{text}>") })
}
pub fn chosen(own: Option<&Frames>, text: &str) -> Result<usize, String> {
    let read;
    let frames = match own {
        Some(own) if own.end == text.len() => own,
        _ => {
            read = parse(text)?;
            &read
        }
    };
    Ok(frames.parts.iter().map(|p| p.len()).sum::<usize>() * 100 + frames.end + frames.name.len())
}
pub fn both(first: bool, text: &str) -> Result<String, String> {
    let made: Frames;
    if first {
        made = parse(text)?;
    } else {
        made = Frames { parts: vec![text], end: 1, name: String::new() };
    }
    Ok(format!("{} {} {:?}", made.end, made.name, made.parts))
}
#[test]
fn later() {
    let own = parse("ab,c").unwrap();
    assert_eq!(chosen(Some(&own), "abcd"), Ok(310));
    assert_eq!(chosen(Some(&own), "a,b,cde"), Ok(516));
    assert_eq!(chosen(None, ""), Err("nothing".to_string()));
    assert_eq!(both(true, "a,b").unwrap(), "3 <a,b> [\"a\", \"b\"]");
    assert_eq!(both(false, "a,b").unwrap(), "1  [\"a,b\"]");
}

pub fn unique(names: &[(&str, u64)]) -> HashMap<Vec<u8>, u64> {
    let mut found: HashMap<Vec<u8>, Option<u64>> = HashMap::new();
    for (name, at) in names {
        found.entry(name.as_bytes().to_vec()).and_modify(|seen| *seen = None).or_insert(Some(*at));
    }
    found.into_iter().filter_map(|(name, at)| Some((name, at?))).collect()
}
pub fn doubled(of: &HashMap<String, u64>) -> HashMap<&str, u64> {
    of.iter().filter(|(_, v)| **v > 1).map(|(k, v)| (k.as_str(), v * 2)).collect()
}
pub fn kept(of: &HashMap<u32, u64>) -> HashMap<u32, String> {
    of.iter().map(|(&k, v)| (k, format!("{k}{v}"))).collect()
}
/// The last one with the same half wins.
pub fn halved(of: &HashMap<u32, u64>) -> HashMap<u32, u64> {
    of.iter().map(|(&k, &v)| (k / 2, v)).collect()
}
#[test]
fn own_keys() {
    let found = unique(&[("a", 1), ("b", 2), ("a", 3), ("c", 4)]);
    let mut found: Vec<_> = found.into_iter().collect();
    found.sort();
    assert_eq!(found, [(b"b".to_vec(), 2), (b"c".to_vec(), 4)]);
    let of = HashMap::from([(1u32, 10u64), (2, 20)]);
    let all = kept(&of);
    assert_eq!((all.len(), all[&1].as_str(), all[&2].as_str()), (2, "110", "220"));
}
#[test]
fn doubles() {
    let of = HashMap::from([("x".to_string(), 1u64), ("y".to_string(), 2)]);
    let all = doubled(&of);
    assert_eq!((all.len(), all["y"]), (1, 4));
}
