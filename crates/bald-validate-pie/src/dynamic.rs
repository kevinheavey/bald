//! Tie the bytes consumed by the loader to the sections inspected by the
//! checker. Only explicitly requested weak data imports are supported.

use crate::generated;
use bald_validate_elf::ReadError::Unsupported;
use bald_validate_elf::{Elf, ReadError, dynamic};
use object::elf;

const DT_RELRSZ: u32 = 35;
const DT_RELR: u32 = 36;
const DT_RELRENT: u32 = 37;

pub(super) fn check<'a>(image: &Elf<'a>, weak: Weak<'_>) -> Result<dynamic::Tables<'a>, ReadError> {
    let mut view = dynamic::read(image, generated)?;
    view.tags.require(elf::DT_FLAGS_1, u64::from(elf::DF_1_PIE))?;
    view.tags.require(elf::DT_DEBUG, 0)?;
    let relatives = weak.check(&view)?;
    if let Some(s) = view.section(b".rela.dyn") {
        // GNU ld retains an empty .rela.dyn with a null DT_RELA when all sites are packed.
        view.tags.require(elf::DT_RELA, if s.size == 0 { 0 } else { s.addr })?;
        view.tags.require(elf::DT_RELASZ, s.size)?;
        view.tags.require(elf::DT_RELAENT, 24)?;
        if view.tags.take(elf::DT_RELACOUNT).is_some_and(|count| count != relatives as u64) {
            return Err("incorrect DT_RELACOUNT".into());
        }
    }
    relr(&mut view)?;
    Ok(view)
}

pub(super) fn relr<'a>(view: &mut dynamic::Tables<'a>) -> Result<&'a [u8], ReadError> {
    if let Some(s) = view.section(b".relr.dyn") {
        view.tags.require(DT_RELR, s.addr)?;
        view.tags.require(DT_RELRSZ, s.size)?;
        view.tags.require(DT_RELRENT, 8)?;
        return Ok(s.data);
    }
    Ok(&[])
}

/// Bind loader hooks to the independently placed sections. Ordinary
/// field checks cover each array entry, including PIE runtime writes.
pub fn check_startup(image: &Elf<'_>, tags: &mut dynamic::Tags) -> Result<(), ReadError> {
    for (name, pointer, size) in [
        (b".init".as_slice(), elf::DT_INIT, None),
        (b".fini", elf::DT_FINI, None),
        (b".preinit_array", elf::DT_PREINIT_ARRAY, Some(elf::DT_PREINIT_ARRAYSZ)),
        (b".init_array", elf::DT_INIT_ARRAY, Some(elf::DT_INIT_ARRAYSZ)),
        (b".fini_array", elf::DT_FINI_ARRAY, Some(elf::DT_FINI_ARRAYSZ)),
    ] {
        let mut sections = image.sections.iter().filter(|s| s.name == name);
        let section = sections.next();
        if sections.next().is_some()
            || section.is_some_and(|s| s.size == 0 || s.flags & 2 == 0)
            || tags.take(pointer) != section.map(|s| s.addr)
            || size.is_some_and(|tag| tags.take(tag) != section.map(|s| s.size))
        {
            return Err(format!("wrong dynamic startup tags for {}", String::from_utf8_lossy(name)).into());
        }
    }
    Ok(())
}

use std::collections::{BTreeMap, BTreeSet};

/// Data-only undefined weak references in a PIE with no interpreter
/// or providers. The field checker verifies the pre-loader word.
#[derive(Default)]
pub(super) struct Weak<'a>(BTreeMap<u64, (&'a [u8], i64)>);

impl<'a> Weak<'a> {
    pub(super) fn len(&self) -> usize {
        self.0.len()
    }

    pub(super) fn insert(
        &mut self,
        obj: &Elf<'a>,
        base: u64,
        r: &bald_validate_elf::Rela,
        import: bool,
    ) -> Result<(), ReadError> {
        let s = obj.symbols.get(r.symbol).ok_or("missing weak reference")?;
        let src = &obj.sections[r.section];
        if (s.section, s.bind, s.vis, s.kind, s.size, s.value)
            != (0, elf::STB_WEAK, elf::STV_DEFAULT, elf::STT_NOTYPE, 0, 0)
            || s.name.is_empty()
            || s.name.contains(&b'@')
            || r.kind != elf::R_X86_64_64
            || src.kind != elf::SHT_PROGBITS
            || src.flags != 3
            || r.offset.checked_add(8).is_none_or(|end| end > src.size)
        {
            return Err(Unsupported("expected a writable weak PIE data pointer".into()));
        }
        if import
            && self.0.insert(base.checked_add(r.offset).ok_or("weak pointer overflow")?, (s.name, r.addend)).is_some()
        {
            return Err("duplicate weak pointer".into());
        }
        Ok(())
    }

    fn check(mut self, view: &dynamic::Tables<'_>) -> Result<usize, ReadError> {
        let mut expected: BTreeSet<_> = self.0.values().map(|&(name, _)| name).collect();
        let mut names = vec![b"".as_slice()];
        for record in view.symbols.data.as_chunks::<24>().0.iter().skip(1) {
            let name = dynamic::string(view.strings.data, u32::from_le_bytes(record[..4].try_into().unwrap()))?;
            if !expected.remove(name) || record[4] != elf::STB_WEAK << 4 || record[5..] != [0; 19] {
                return Err("wrong PIE weak import".into());
            }
            names.push(name);
        }
        if !expected.is_empty() {
            return Err("missing PIE weak import".into());
        }
        let strings: BTreeSet<_> = names.iter().copied().collect();
        if view.strings.data.split(|&b| b == 0).any(|name| !strings.contains(name))
            || names.len() == 1 && view.strings.size != 1
        {
            return Err("unexpected PIE dynamic string".into());
        }
        if let Some(hash) = view.sysv {
            if names.len() == 1 && hash.data.len() != 16 {
                return Err("invalid empty SysV hash".into());
            }
            bald_validate_elf::hash::check_sysv(hash.data, names.len(), |i| names[i])?;
        }
        if let Some(hash) = view.gnu {
            if hash.data.len() != 28 || hash.data[16..] != [0; 12] {
                return Err("invalid empty GNU hash".into());
            }
            bald_validate_elf::hash::check_gnu(hash.data, names.len()..names.len(), |i| names[i])?;
        }
        let rows = view.section(b".rela.dyn").map_or(&[][..], |s| s.data.as_chunks::<24>().0);
        let n = rows.len().checked_sub(self.len()).ok_or("missing weak relocation")?;
        for row in &rows[n..] {
            let info = crate::word(&row[8..]);
            let name = names.get((info >> 32) as usize).ok_or("weak import index")?;
            if info as u32 != elf::R_X86_64_64
                || self.0.remove(&crate::word(row)) != Some((*name, crate::word(&row[16..]) as i64))
            {
                return Err("wrong symbolic weak pointer".into());
            }
        }
        Ok(n)
    }
}
