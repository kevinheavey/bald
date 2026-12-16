//! Split a hosted DSO's loader tables into ordinary dispatch prefixes
//! and dedicated TLS suffixes. The full extents remain authoritative
//! for DT_* bounds and RELRO. Each nonempty suffix needs an input use.
use super::{Plan, Slots, pairs, singles};
use bald_validate_elf::ReadError::Unsupported;
use bald_validate_elf::{Elf, ReadError, Section, dynamic::Tables};
use bald_validate_tls_slots::{self as modules, resolver_stub};
use object::elf;

pub struct Prefix<'a> {
    pub got: Option<Section<'a>>,
    pub header: Option<Section<'a>>,
    pub plt: Option<Section<'a>>,
    pub jumps: Option<Section<'a>>,
    pub data: Option<Section<'a>>,
    pub module_words: std::collections::BTreeSet<u64>,
    pub static_tls: bool,
    /// Absolute pointer rows removed from data after the TLS records.
    pub pointer_tail: usize,
    interleaved: usize,
    pairs: Option<(Section<'a>, Section<'a>)>,
    singles: Option<Slots>,
    early: Option<(usize, &'a [u8; 24])>,
}

fn split<'a>(s: &mut Option<Section<'a>>, n: usize) -> Result<Section<'a>, ReadError> {
    let s = s.as_mut().ok_or("missing dynamic TLS table")?;
    let at = s.data.len().checked_sub(n).ok_or("truncated dynamic TLS table")?;
    let addr = s.addr.checked_add(at as u64).ok_or("TLS table overflow")?;
    let offset = s.offset.checked_add(at as u64).ok_or("TLS offset overflow")?;
    let (prefix, data) = s.data.split_at(at);
    s.size = prefix.len() as u64;
    s.data = prefix;
    Ok(Section { addr, offset, data, size: n as u64, ..*s })
}

fn records<'a>(s: &mut Option<Section<'a>>, kinds: &[u32]) -> Result<Section<'a>, ReadError> {
    let rows = s.ok_or("missing dynamic TLS relocations")?.data.as_chunks::<24>().0;
    let n = rows.iter().rev().take_while(|r| kinds.contains(&u32::from_le_bytes(r[8..12].try_into().unwrap()))).count();
    split(s, n * 24)
}

fn zero(s: Section<'_>) -> Result<(), ReadError> {
    if s.data.iter().any(|&b| b != 0) {
        return Err("nonzero initial dynamic TLS word".into());
    }
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Model {
    Module,
    Descriptor,
    Initial,
}

impl<'a> Prefix<'a> {
    pub fn ordinary(view: &Tables<'a>) -> Self {
        Self {
            got: view.section(b".got"),
            header: view.section(b".got.plt"),
            plt: view.section(b".plt"),
            jumps: view.section(b".rela.plt"),
            data: view.section(b".rela.dyn"),
            module_words: Default::default(),
            static_tls: false,
            pointer_tail: 0,
            interleaved: 0,
            pairs: None,
            singles: None,
            early: None,
        }
    }

    // TLS can precede GLOB_DAT words, alignment padding or an incremental
    // reserve. Use the loader writes (or the resolver operand) to
    // locate the TLS words and let dispatch check the exact partition.
    fn words(&mut self, reserved: bool, addr: u64, size: usize) -> Result<Section<'a>, ReadError> {
        let got = self.got.ok_or("missing hosted TLS GOT")?;
        if !reserved && addr.checked_add(size as u64) == got.addr.checked_add(got.size) {
            return split(&mut self.got, size);
        }
        let delta = addr.checked_sub(got.addr).ok_or("TLS slot below GOT")?;
        let data = got
            .data
            .get(usize::try_from(delta).map_err(|_| "TLS slot overflow")?..)
            .and_then(|s| s.get(..size))
            .ok_or("TLS slot outside GOT")?;
        let size = data.len() as u64;
        let end = addr.checked_add(size).ok_or("TLS slot overflow")?;
        self.module_words.extend((addr..end).step_by(8));
        let offset = got.offset.checked_add(delta).ok_or("TLS file offset overflow")?;
        Ok(Section { addr, data, size, offset, ..got })
    }

    // LLD can sort the local symbol-zero module relocation before
    // GLOB_DAT. It must immediately follow the verified RELATIVE prefix.
    pub fn start(&self, relative: usize) -> Result<usize, ReadError> {
        if let Some((index, _)) = self.early {
            if index != relative {
                return Err("misplaced local TLS module record".into());
            }
            Ok(index + 1)
        } else {
            Ok(relative)
        }
    }
    /// Remove exactly the module records already checked against GOT words.
    pub fn globals<'b>(&self, rows: &'b [[u8; 24]]) -> Result<std::borrow::Cow<'b, [[u8; 24]]>, ReadError> {
        if self.interleaved == 0 {
            return Ok(rows.into());
        }
        let kept: Vec<_> = rows.iter().copied().filter(|r| !modules::module(r)).collect();
        if kept.len() + self.interleaved != rows.len() {
            return Err("missing interleaved module records".into());
        }
        Ok(kept.into())
    }

    pub fn read(
        objects: &[Elf<'_>],
        image: &Elf<'_>,
        view: &mut Tables<'a>,
        shared: bool,
        now: bool,
        (localized, scripted): (bool, bool),
        reserved: bool,
    ) -> Result<Self, ReadError> {
        let mut layout = Self::ordinary(view);
        if !shared {
            return Ok(layout);
        }
        let mut model = None;
        for r in objects.iter().flat_map(|o| &o.relas) {
            let next = match r.kind {
                elf::R_X86_64_TLSGD | elf::R_X86_64_TLSLD => Model::Module,
                elf::R_X86_64_GOTPC32_TLSDESC | 45 | 48 | 51 => Model::Descriptor,
                elf::R_X86_64_GOTTPOFF | 44 | 47 | 50 => Model::Initial,
                _ => continue,
            };
            if model.replace(next).is_some_and(|prior| prior != next) {
                return Err(Unsupported("mixed hosted TLS models".into()));
            }
        }
        let Some(model) = model else { return Ok(layout) };
        let got = layout.got.ok_or("missing hosted TLS GOT")?;
        let relro = image.segments.iter().find(|p| p.kind == elf::PT_GNU_RELRO).ok_or("missing TLS RELRO")?;
        let limit = relro.vaddr.checked_add(relro.memsz).ok_or("TLS RELRO overflow")?;
        if got.addr < relro.vaddr || got.addr.checked_add(got.size).is_none_or(|v| v > limit) {
            return Err("unprotected hosted TLS GOT".into());
        }
        match model {
            Model::Module => {
                let data = layout.data.ok_or("missing dynamic TLS records")?.data.as_chunks::<24>().0;
                if !localized
                    && !reserved
                    && (scripted
                        || data.iter().any(|r| modules::module(r) && super::long(&r[8..]) >> 32 != 0)
                            && data
                                .iter()
                                .rev()
                                .find(|r| super::long(&r[8..]) as u32 != elf::R_X86_64_64)
                                .is_some_and(|r| !modules::module(r)))
                {
                    let extent =
                        image.segments.iter().find(|p| scripted && p.kind == elf::PT_TLS).map_or(0, |p| p.memsz);
                    let slots = modules::read(got, data, extent)?;
                    layout.module_words = slots.words;
                    layout.interleaved = slots.writes;
                    layout.singles = Some(Slots {
                        localized: false,
                        descriptor: false,
                        helper: None,
                        writes: slots.writes,
                        entries: slots.entries,
                    });
                    return Ok(layout);
                }
                // GNU absolute pointers follow the module records. The
                // rebase pass checks them against the full loader table.
                if !localized {
                    layout.pointer_tail = records(&mut layout.data, &[elf::R_X86_64_64])?.data.len() / 24;
                }
                let rows = records(&mut layout.data, &[elf::R_X86_64_DTPMOD64, elf::R_X86_64_DTPOFF64])?;
                // rustc localizes every TLS definition. DTPMOD64 writes
                // one word, the next holds a link-time module offset.
                // The pairs may be interleaved with ordinary GOT words.
                if localized {
                    let mut entries = std::collections::BTreeMap::new();
                    for r in rows.data.as_chunks::<24>().0 {
                        let slot = super::long(r);
                        let pair = slot
                            .checked_sub(got.addr)
                            .and_then(|d| got.data.get(d as usize..))
                            .and_then(|s| s.get(..16))
                            .ok_or("TLS pair outside GOT")?;
                        if !slot.is_multiple_of(8)
                            || super::long(&r[8..]) != u64::from(elf::R_X86_64_DTPMOD64)
                            || super::long(&r[16..]) != 0
                            || super::long(pair) != 0
                            || !layout.module_words.insert(slot)
                            || !layout.module_words.insert(slot + 8)
                            || entries.insert((0, super::long(&pair[8..])), slot).is_some()
                        {
                            return Err("invalid localized TLS module pair".into());
                        }
                    }
                    if entries.is_empty() {
                        return Err("missing localized TLS module".into());
                    }
                    layout.singles = Some(Slots {
                        localized: true,
                        descriptor: false,
                        helper: None,
                        writes: entries.len(),
                        entries,
                    });
                    return Ok(layout);
                }
                layout.early = layout
                    .data
                    .ok_or("missing TLS data")?
                    .data
                    .as_chunks::<24>()
                    .0
                    .iter()
                    .enumerate()
                    .find(|(_, r)| r[8..16] == u64::from(elf::R_X86_64_DTPMOD64).to_le_bytes());
                let count = usize::from(layout.early.is_some())
                    + rows
                        .data
                        .as_chunks::<24>()
                        .0
                        .iter()
                        .filter(|r| r[8..12] == elf::R_X86_64_DTPMOD64.to_le_bytes())
                        .count();
                if count == 0 {
                    return Err("missing dynamic TLS module".into());
                }
                let addr = rows
                    .data
                    .as_chunks::<24>()
                    .0
                    .iter()
                    .chain(layout.early.map(|(_, r)| r))
                    .map(|r| super::long(r))
                    .min()
                    .ok_or("missing TLS GOT pair")?;
                let words = layout.words(reserved, addr, count * 16)?;
                zero(words)?;
                layout.pairs = Some((words, rows));
            }
            Model::Initial => {
                let rows = records(&mut layout.data, &[elf::R_X86_64_TPOFF64])?;
                let start = rows
                    .data
                    .as_chunks::<24>()
                    .0
                    .iter()
                    .map(|r| super::long(r))
                    .min()
                    .ok_or("missing initial TLS slot")?;
                let words = layout.words(reserved, start, rows.data.len() / 3)?;
                zero(words)?;
                layout.singles = Some(singles(rows, elf::R_X86_64_TPOFF64, words.addr, 8)?);
                layout.static_tls = true;
            }
            Model::Descriptor => {
                let rows = records(&mut layout.jumps, &[elf::R_X86_64_TLSDESC])?;
                let descriptors = split(&mut layout.header, rows.data.len() / 24 * 16)?;
                let stub = split(&mut layout.plt, 16)?;
                let addr = view.tags.take(elf::DT_TLSDESC_GOT).ok_or("missing TLSDESC GOT tag")?;
                let word = layout.words(reserved, addr, 8)?;
                zero(word)?;
                zero(descriptors)?;
                let header = layout.header.ok_or("missing descriptor header")?;
                if now && descriptors.addr.checked_add(descriptors.size).is_none_or(|v| v > limit) {
                    return Err("unprotected immediate TLS descriptor".into());
                }
                if !resolver_stub(stub.data, stub.addr, header.addr, word.addr) {
                    return Err("wrong hosted TLSDESC resolver".into());
                }
                view.tags.require(elf::DT_TLSDESC_PLT, stub.addr)?;
                layout.singles = Some(singles(rows, elf::R_X86_64_TLSDESC, descriptors.addr, 16)?);
            }
        }
        Ok(layout)
    }

    pub fn bind(
        self,
        objects: &[Elf<'_>],
        image: &Elf<'_>,
        address: impl Fn(usize, usize) -> Option<u64>,
        (published, first, local_tls): (&[(&[u8], bool)], usize, &super::LocalTls<'_>),
        imported: impl Fn(usize, usize) -> Option<usize>,
        helper: Option<u64>,
    ) -> Result<Plan, ReadError> {
        let slots = if let Some((got, rows)) = self.pairs {
            pairs(got, rows, helper.ok_or("missing hosted TLS helper")?, self.early.map(|(_, r)| r))?
        } else if let Some(mut slots) = self.singles {
            if slots.localized || self.interleaved != 0 {
                slots.helper = Some(helper.ok_or("missing localized TLS helper")?);
            }
            slots
        } else {
            return Ok(Plan::default());
        };
        let base = image.segments.iter().find(|p| p.kind == elf::PT_TLS).map(|p| p.vaddr);
        slots.bind_with_imports(
            objects,
            base,
            address,
            |name| published.iter().position(|&(n, _)| n == name).map(|i| first + i),
            imported,
            local_tls,
        )
    }
}
