//! Shared names and lists, what is only kept alive, and parts of a list found by a function's name.
use std::path::{Path, PathBuf};
use std::sync::Arc;

#[derive(Debug, Clone)]
pub enum Text {
    Owned(Vec<u8>),
    Shared(Arc<Vec<u8>>),
}

impl Text {
    /// What keeps the bytes in place.
    pub fn keep(&self) -> Option<Arc<dyn Send + Sync>> {
        match self {
            Text::Shared(bytes) => Some(bytes.clone()),
            Text::Owned(_) => None,
        }
    }
}

pub struct Names {
    pub held: Vec<Arc<dyn Send + Sync>>,
    pub count: usize,
}

pub fn gather(texts: &[Text]) -> Names {
    let held: Vec<_> = texts.iter().filter_map(Text::keep).collect();
    let copy = held.clone();
    Names { count: copy.len(), held }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Script {
    pub path: Arc<Path>,
    pub bytes: Arc<[u8]>,
}

pub fn script(path: &Path, bytes: &[u8]) -> Script {
    Script { path: Arc::from(path), bytes: bytes.iter().map(|b| b ^ 1).collect() }
}

pub fn owned(path: PathBuf) -> Arc<Path> {
    path.into()
}

pub fn beside(script: &Script, name: &str) -> PathBuf {
    script.path.parent().unwrap_or(&script.path).join(name)
}

pub fn same(a: &Arc<[u8]>, b: &Arc<[u8]>) -> bool {
    a == b
}

pub fn numbers(up_to: u32) -> Arc<[u32]> {
    (0..up_to).filter(|n| n % 3 != 1).collect()
}

pub fn write32(section: &mut [u8], at: usize, value: u32) -> Result<(), String> {
    *section.get_mut(at..).and_then(<[u8]>::first_chunk_mut::<4>).ok_or("outside")? = value.to_le_bytes();
    Ok(())
}

pub fn swap16(section: &mut [u8], at: usize) -> bool {
    let Some(two) = section.get_mut(at..).and_then(<[_]>::first_chunk_mut::<2>) else { return false };
    if two[0] == 9 {
        return false;
    }
    two.reverse();
    two[1] ^= 0x80;
    true
}

pub fn by_closure(section: &mut [u8], at: usize, value: u16) -> Result<(), String> {
    *section.get_mut(at..).and_then(|tail| tail.first_chunk_mut::<2>()).ok_or("outside")? = value.to_be_bytes();
    Ok(())
}

#[derive(Debug, Clone, Copy, PartialEq, Default)]
pub struct Target {
    pub at: Option<u64>,
}

/// The first bad pair ends it.
pub fn total(pairs: &mut dyn Iterator<Item = Result<((u32, i64), Target), String>>) -> Result<i64, String> {
    let mut sum = 0;
    for pair in pairs {
        let ((a, b), target) = pair?;
        sum += i64::from(a) * b + target.at.map_or(0, |at| at as i64);
    }
    Ok(sum)
}

pub fn total_of(pairs: &[((u32, i64), Target)]) -> Result<i64, String> {
    total(&mut pairs.iter().map(|&pair| Ok(pair)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn kept_alive() {
        let texts = [Text::Owned(vec![1]), Text::Shared(Arc::new(vec![2, 3])), Text::Shared(Arc::default())];
        let names = gather(&texts);
        assert_eq!((names.count, names.held.len()), (2, 2));
        assert!(texts[0].keep().is_none());
        assert!(texts[1].keep().is_some());
    }

    #[test]
    fn shared_paths() {
        let one = script(Path::new("/a/b/c.ld"), b"abc");
        assert_eq!(one.bytes[..], *b"`cb");
        assert_eq!(beside(&one, "d.ld"), Path::new("/a/b/d.ld"));
        assert_eq!(one.clone(), one);
        assert_eq!(owned(PathBuf::from("/a//b/c.ld")), one.path);
        assert_eq!(format!("{one:?}"), "Script { path: \"/a/b/c.ld\", bytes: [96, 99, 98] }");
        assert_eq!(one.path.display().to_string(), "/a/b/c.ld");
        assert!(script(Path::new("/a/b.ld"), b"") > one);
        let list = vec![one.path.clone(), owned(PathBuf::from("x"))];
        assert_eq!(list.iter().filter(|p| p.is_absolute()).count(), 1);
    }

    #[test]
    fn shared_lists() {
        let (a, b) = (script(Path::new("a"), b"xy"), script(Path::new("b"), b"xy"));
        assert!(same(&a.bytes, &b.bytes));
        assert!(!same(&a.bytes, &Arc::from(&b"xz"[..])));
        assert_eq!(numbers(7)[..], [0, 2, 3, 5, 6]);
        assert_eq!(numbers(3), numbers(2 + 1));
        assert_eq!(format!("{:?}", numbers(4)), "[0, 2, 3]");
    }

    #[test]
    fn copied_pairs() {
        assert_eq!(total_of(&[((2, -3), Target::default()), ((1, 1), Target { at: Some(9) })]), Ok(4));
    }

    #[test]
    fn found_by_name() {
        let mut bytes = [0, 1, 2, 3, 4, 5, 9, 7];
        assert_eq!(write32(&mut bytes, 1, 0x0a0b_0c0d), Ok(()));
        assert_eq!(bytes, [0, 13, 12, 11, 10, 5, 9, 7]);
        assert_eq!(write32(&mut bytes, 5, 0), Err("outside".into()));
        assert!(write32(&mut bytes, 50, 0).is_err());
        assert!(swap16(&mut bytes, 4));
        assert!(!swap16(&mut bytes, 6));
        assert!(!swap16(&mut bytes, 7));
        assert_eq!(by_closure(&mut bytes, 0, 0x0102), Ok(()));
        assert!(by_closure(&mut bytes, 9, 1).is_err());
        assert_eq!(bytes, [1, 2, 12, 11, 5, 0x8a, 9, 7]);
    }
}
