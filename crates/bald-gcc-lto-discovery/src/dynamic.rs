//! ELF dynamic dependencies and search paths used by linker plugins.
use bald_binary_read::endian::{Endian, Int};
use bald_file_ranges::Ranges;

pub struct Dynamic {
    pub needed: Vec<Vec<u8>>,
    pub runpath: Vec<Vec<u8>>,
    /// `runpath` is `DT_RPATH`, which the loader searches before `LD_LIBRARY_PATH`.
    pub rpath: bool,
}

const PT_LOAD: u32 = 1;
const PT_DYNAMIC: u32 = 2;
const DT_NEEDED: u64 = 1;
const DT_STRTAB: u64 = 5;
const DT_RPATH: u64 = 15;
const DT_RUNPATH: u64 = 29;

struct Reader<'a> {
    data: &'a [u8],
    wide: bool,
    big: bool,
}
impl Reader<'_> {
    fn int<T: Int>(&self, at: usize) -> Option<T> {
        if self.big { Endian::Big } else { Endian::Little }.read(self.data, at)
    }
    fn u16<const AT: usize>(&self) -> Option<u16> {
        self.int(AT)
    }
    fn u32(&self, at: usize) -> Option<u32> {
        self.int(at)
    }
    fn u64(&self, at: usize) -> Option<u64> {
        self.int(at)
    }
    /// A class-sized field: an address, offset or dynamic value.
    fn word(&self, at: usize) -> Option<u64> {
        if self.wide { self.u64(at) } else { self.u32(at).map(u64::from) }
    }
}

/// `None` unless `object` is a well-formed ELF shared object.
pub fn read(object: &(impl Ranges + ?Sized)) -> Option<Dynamic> {
    let head = object.range(0, object.size().min(64))?;
    if head.get(..4)? != b"\x7fELF" {
        return None;
    }
    let wide = match head.get(4)? {
        1 => false,
        2 => true,
        _ => return None,
    };
    let big = match head.get(5)? {
        1 => false,
        2 => true,
        _ => return None,
    };
    let r = Reader { data: &head, wide, big };
    let (phoff, phentsize, phnum) = if wide {
        (r.u64(32)?, r.u16::<54>()?, r.u16::<56>()?)
    } else {
        (u64::from(r.u32(28)?), r.u16::<42>()?, r.u16::<44>()?)
    };
    let (phentsize, phnum) = (usize::from(phentsize), usize::from(phnum));
    if phentsize == 0 {
        return None;
    }
    let table = object.range(usize::try_from(phoff).ok()?, phentsize * phnum)?;
    // (type, offset, vaddr, filesz)
    let header = |row: &[u8]| -> Option<(u32, u64, u64, u64)> {
        let r = Reader { data: row, wide, big };
        if wide {
            Some((r.u32(0)?, r.u64(8)?, r.u64(16)?, r.u64(32)?))
        } else {
            Some((r.u32(0)?, u64::from(r.u32(4)?), u64::from(r.u32(8)?), u64::from(r.u32(16)?)))
        }
    };
    let headers = table.chunks_exact(phentsize).map(header).collect::<Option<Vec<_>>>()?;
    let (_, offset, _, size) = *headers.iter().find(|h| h.0 == PT_DYNAMIC)?;
    let entry = bald_elf_abi::layout::Layout::of(wide).dyn_size;
    let entries = object.range(usize::try_from(offset).ok()?, usize::try_from(size).ok()?)?;
    let (mut strtab, mut needed, mut runpath, mut rpath) = (None, Vec::new(), None, None);
    for row in entries.chunks_exact(entry) {
        let r = Reader { data: row, wide, big };
        let value = r.word(entry / 2)?;
        match r.word(0)? {
            0 => break,
            DT_NEEDED => needed.push(value),
            DT_STRTAB => strtab = Some(value),
            DT_RUNPATH => runpath = Some(value),
            DT_RPATH => rpath = Some(value),
            _ => {}
        }
    }
    // The string table's address, as a file offset through its segment.
    let strtab = strtab?;
    let (_, load_offset, vaddr, filesz) =
        *headers.iter().find(|h| h.0 == PT_LOAD && strtab >= h.2 && strtab - h.2 < h.3)?;
    let table = usize::try_from(load_offset.checked_add(strtab - vaddr)?).ok()?;
    let end = table.checked_add(usize::try_from(filesz - (strtab - vaddr)).ok()?)?.min(object.size());
    let string = |at: u64| string(object, table.checked_add(usize::try_from(at).ok()?)?, end);
    Some(Dynamic {
        needed: needed.into_iter().map(string).collect::<Option<_>>()?,
        runpath: match runpath.or(rpath) {
            Some(at) => string(at)?.split(|&b| b == b':').map(<[u8]>::to_vec).collect(),
            None => Vec::new(),
        },
        rpath: runpath.is_none() && rpath.is_some(),
    })
}

/// The NUL-terminated string at `at`, which ends before `end`.
fn string(object: &(impl Ranges + ?Sized), at: usize, end: usize) -> Option<Vec<u8>> {
    let room = end.checked_sub(at)?;
    let mut length = room.min(256);
    loop {
        let bytes = object.range(at, length)?;
        if let Some(nul) = bytes.iter().position(|&b| b == 0) {
            return Some(bytes[..nul].to_vec());
        }
        if length == room {
            return None;
        }
        length = room.min(length * 2);
    }
}
