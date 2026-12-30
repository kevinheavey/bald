//! A type of a file in memory, of which no translated function makes a value.
use std::sync::Arc;

#[derive(Clone)]
pub struct Segment(Arc<memmap2::Mmap>);

#[derive(Clone)]
enum Repr {
    Owned(Box<[u8]>),
    Shared { segment: Arc<Segment>, start: u32, len: u32 },
}

#[derive(Clone)]
pub struct Text(Repr);

impl Text {
    pub fn shared(segment: &Arc<Segment>, start: usize, len: usize) -> Self {
        let bytes = &segment.0[start..start + len];
        match (u32::try_from(start), u32::try_from(len)) {
            (Ok(start), Ok(len)) => Text(Repr::Shared { segment: segment.clone(), start, len }),
            _ => Text(Repr::Owned(bytes.into())),
        }
    }
    fn bytes(&self) -> &[u8] {
        match &self.0 {
            Repr::Owned(bytes) => bytes,
            Repr::Shared { segment, start, len } => &segment.0[*start as usize..][..*len as usize],
        }
    }
}

pub fn opened(file: &std::fs::File) -> std::io::Result<Segment> {
    // SAFETY: nothing else has the file.
    let map = unsafe { memmap2::Mmap::map(file) }?;
    Ok(Segment(Arc::new(map)))
}

pub fn anonymous(len: usize) -> std::io::Result<memmap2::Mmap> {
    memmap2::MmapMut::map_anon(len)?.make_read_only()
}

pub fn whole(segment: &Segment) -> Text {
    Text::shared(&Arc::new(segment.clone()), 0, segment.0.len())
}

#[test]
fn owned() {
    let text = Text(Repr::Owned(b"name".as_slice().into()));
    let copy = text.clone();
    assert_eq!((copy.bytes(), text.bytes().len()), (&b"name"[..], 4));
}

/// A list, or a map that nothing here makes.
pub enum Storage {
    Heap(Vec<u8>),
    Pages(memmap2::MmapMut),
}

impl Storage {
    pub fn bytes(&mut self) -> &mut [u8] {
        match self {
            Storage::Heap(v) => v,
            Storage::Pages(m) => &mut m[..],
        }
    }
}

#[test]
fn changed_in_place() {
    let mut storage = Storage::Heap(vec![1, 2, 3]);
    storage.bytes()[1] = 7;
    assert_eq!(storage.bytes().iter().map(|&b| u32::from(b)).sum::<u32>(), 11);
}
