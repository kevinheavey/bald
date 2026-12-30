//! Files that are mapped, and names that share a map.
use memmap2::{Mmap, MmapOptions};
use std::fs::File;
use std::io::Write;
use std::path::Path;
use std::sync::Arc;

#[derive(Clone)]
pub struct Segment(Arc<Mmap>);

impl Segment {
    pub fn new(mapping: Arc<Mmap>) -> Self {
        Self(mapping)
    }
    pub fn bytes(&self) -> &[u8] {
        &self.0
    }
}

#[derive(Clone)]
enum Repr {
    Owned(Box<[u8]>),
    Shared { segment: Arc<Segment>, start: u32, len: u32 },
}

#[derive(Clone)]
pub struct Text(Repr);

impl Text {
    pub fn shared(segment: &Arc<Segment>, start: usize, len: usize) -> Self {
        let bytes = &segment.bytes()[start..start + len];
        match (u32::try_from(start), u32::try_from(len)) {
            (Ok(start), Ok(len)) if len > 0 => Text(Repr::Shared { segment: segment.clone(), start, len }),
            _ => Text(Repr::Owned(bytes.into())),
        }
    }
    pub fn as_slice(&self) -> &[u8] {
        self
    }
    pub fn as_str(&self) -> Option<&str> {
        std::str::from_utf8(self.as_slice()).ok()
    }
}

impl std::ops::Deref for Text {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        match &self.0 {
            Repr::Owned(bytes) => bytes,
            Repr::Shared { segment, start, len } => &segment.bytes()[*start as usize..][..*len as usize],
        }
    }
}

impl PartialEq for Text {
    fn eq(&self, other: &Self) -> bool {
        **self == **other
    }
}

impl PartialEq<[u8]> for Text {
    fn eq(&self, other: &[u8]) -> bool {
        **self == *other
    }
}

/// Each word is a span of the map.
pub fn words(script: &Segment) -> Vec<Text> {
    let segment = Arc::new(script.clone());
    let mut found = Vec::new();
    let mut start = 0;
    for (at, byte) in script.bytes().iter().enumerate() {
        if matches!(byte, b' ' | b'\n') {
            if at > start {
                found.push(Text::shared(&segment, start, at - start));
            }
            start = at + 1;
        }
    }
    found.push(Text::shared(&segment, script.bytes().len(), 0));
    found
}

pub fn load(path: &Path) -> std::io::Result<Vec<Text>> {
    let map = unsafe { Mmap::map(&File::open(path)?) }?;
    Ok(words(&Segment::new(Arc::new(map))))
}

pub fn longest(texts: &[Text]) -> usize {
    let mut best = 0;
    for text in texts {
        let bytes = text.as_slice();
        if bytes.len() > best {
            best = bytes.len();
        }
    }
    best
}

pub fn doubles(texts: &[Text]) -> usize {
    let mut count = 0;
    for (at, one) in texts.iter().enumerate() {
        count += texts[..at].iter().filter(|other| *other == one).count();
    }
    count
}

pub fn part(file: &File, offset: u64, len: Option<usize>) -> std::io::Result<Vec<u8>> {
    let mut options = MmapOptions::new();
    options.offset(offset);
    if let Some(len) = len {
        options.len(len);
    }
    let map = unsafe { options.map(file) }?;
    Ok(map.iter().rev().copied().collect())
}

pub fn head(file: &File, len: usize) -> std::io::Result<Mmap> {
    unsafe { MmapOptions::new().len(len).map(file) }
}

/// The map would change.
pub fn written(mut file: File) -> std::io::Result<usize> {
    let map = unsafe { Mmap::map(&file) }?;
    file.write_all(b"more")?;
    Ok(map.len())
}

/// All names would have to be there at once.
pub fn gathered(texts: &[Text]) -> usize {
    let all: Vec<&[u8]> = texts.iter().map(|text| text.as_slice()).collect();
    all.concat().len()
}

/// Its last one outlives the turn of the loop that read it.
pub fn last(texts: &[Text]) -> usize {
    let mut last: &[u8] = &[];
    for text in texts {
        last = text.as_slice();
    }
    last.len()
}

/// A map that is used as a whole, too.
pub fn ends(script: &Segment) -> (u8, usize, Vec<u8>) {
    let bytes = script.bytes();
    let first = script.bytes()[0];
    let tail = &bytes[bytes.len() - 2..];
    (first, bytes.len() + tail.len(), bytes[1..3].to_vec())
}

pub fn owners(map: &Arc<Mmap>) -> usize {
    Arc::strong_count(map)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn file(name: &str, bytes: &[u8]) -> (tempfile::TempDir, std::path::PathBuf) {
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join(name);
        std::fs::write(&path, bytes).unwrap();
        (directory, path)
    }

    #[test]
    fn names_share_a_script() {
        let (_directory, path) = file("script", b"alpha beta alpha\n\xff gamma_long_name_past_the_inline_size beta ");
        let texts = load(&path).unwrap();
        std::fs::remove_file(&path).unwrap();
        assert_eq!(texts.len(), 7);
        assert_eq!(longest(&texts), 36);
        assert_eq!(doubles(&texts), 2);
        assert_eq!(texts[0].as_str(), Some("alpha"));
        assert_eq!(texts[3].as_str(), None);
        assert!(texts[1] == *b"beta".as_slice());
        assert!(texts[1] == texts[5]);
        assert!(texts[1] != texts[4]);
        assert!(texts[6].is_empty());
        assert!(matches!(&texts[4].0, Repr::Shared { segment, .. } if ends(segment) == (b'a', 63, b"lp".to_vec())));
        let copy = texts[4].clone();
        drop(texts);
        assert_eq!(&copy[..5], b"gamma");
    }

    #[test]
    fn maps_and_their_errors() {
        let (directory, path) = file("empty", b"");
        let map = unsafe { Mmap::map(&File::open(&path).unwrap()) }.unwrap();
        assert!(map.is_empty());
        assert!(load(&directory.path().join("none")).is_err());
        let error = unsafe { Mmap::map(&File::open(directory.path()).unwrap()) }.err().unwrap();
        assert_eq!(error.raw_os_error(), Some(19));
    }

    #[test]
    fn a_file_that_is_only_written() {
        let (_directory, path) = file("out", b"");
        let error = unsafe { Mmap::map(&File::create(&path).unwrap()) }.err().unwrap();
        assert_eq!(error.kind(), std::io::ErrorKind::PermissionDenied);
    }

    #[test]
    fn parts_of_a_file() {
        let bytes: Vec<u8> = (0..70_000u32).map(|i| (i % 251) as u8).collect();
        let (_directory, path) = file("parts", &bytes);
        let file = File::open(&path).unwrap();
        assert_eq!(part(&file, 69_996, None).unwrap(), [bytes[69_999], bytes[69_998], bytes[69_997], bytes[69_996]]);
        assert_eq!(part(&file, 3, Some(2)).unwrap(), [4, 3]);
        assert_eq!(part(&file, 70_000, None).unwrap(), []);
        let error = part(&file, 70_001, None).unwrap_err();
        assert_eq!(error.to_string(), "memory map offset is larger than length");
        let map = head(&file, 5).unwrap();
        assert_eq!(&map[1..], [1, 2, 3, 4]);
        assert_eq!((map.len(), map[2], map.first()), (5, 2, Some(&0)));
    }

    #[test]
    #[should_panic]
    fn past_the_end() {
        let (_directory, path) = file("short", b"abcde");
        let map = unsafe { Mmap::map(&File::open(&path).unwrap()) }.unwrap();
        let segment = Arc::new(Segment::new(Arc::new(map)));
        Text::shared(&segment, 4, 5);
    }

    #[test]
    fn a_map_as_shared_bytes() {
        let (_directory, path) = file("bytes", b"0123");
        let map = Arc::new(unsafe { Mmap::map(&File::open(&path).unwrap()) }.unwrap());
        let bytes: Arc<dyn AsRef<[u8]> + Send + Sync> = map.clone();
        assert_eq!((bytes.as_ref().as_ref()[1..].to_vec(), map.len()), (b"123".to_vec(), 4));
    }
}
