//! Where the atoms of one input section were placed. A patch usually
//! reads only a handful of sections. Keep the others in the snapshot
//! that was mapped and checked, including when saving the next snapshot.
use std::sync::Arc;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct AtomRecord {
    /// Offset of the atom within its section.
    pub start: u64,
    pub size: u64,
    /// File offset of the atom in the output.
    pub output: u64,
}

pub const WIDTH: usize = 24;
enum Storage {
    Owned(Vec<u8>),
    Mapped(Arc<memmap2::Mmap>, std::ops::Range<usize>),
}

pub struct Atoms(Storage);

impl Default for Atoms {
    fn default() -> Self {
        Self(Storage::Owned(Vec::new()))
    }
}

impl Atoms {
    /// The caller has checked the snapshot and the extent of this run.
    pub fn read(bytes: &[u8], mapping: Option<&Arc<memmap2::Mmap>>) -> Option<Self> {
        if !bytes.len().is_multiple_of(WIDTH) {
            return None;
        }
        let Some(map) = mapping.filter(|_| !bytes.is_empty()) else {
            return Some(Self(Storage::Owned(bytes.to_vec())));
        };
        let start = (bytes.as_ptr() as usize).checked_sub(map.as_ptr() as usize)?;
        let range = start..start.checked_add(bytes.len())?;
        map.get(range.clone())?;
        Some(Self(Storage::Mapped(Arc::clone(map), range)))
    }

    pub fn bytes(&self) -> &[u8] {
        match &self.0 {
            Storage::Owned(bytes) => bytes,
            Storage::Mapped(map, range) => &map[range.clone()],
        }
    }

    pub fn len(&self) -> usize {
        self.bytes().len() / WIDTH
    }

    pub fn is_empty(&self) -> bool {
        self.bytes().is_empty()
    }

    pub fn push(&mut self, atom: AtomRecord) {
        let row = [atom.start, atom.size, atom.output].map(u64::to_le_bytes);
        match &mut self.0 {
            Storage::Owned(bytes) => bytes.extend_from_slice(row.as_flattened()),
            Storage::Mapped(..) => self.0 = Storage::Owned([self.bytes(), row.as_flattened()].concat()),
        }
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = AtomRecord> + '_ {
        self.bytes().as_chunks::<WIDTH>().0.iter().map(|atom| {
            let [start, size, output] = atom.as_chunks::<8>().0 else { unreachable!() };
            AtomRecord {
                start: u64::from_le_bytes(*start),
                size: u64::from_le_bytes(*size),
                output: u64::from_le_bytes(*output),
            }
        })
    }
}
