use bald_binary_read::FixedRecord;
use bald_binary_read::endian::{ByteOrder, Le};
use bald_elf_types::{SHN_LORESERVE, SHN_UNDEF, SHN_XINDEX, SHT_NOBITS, SHT_SYMTAB, SHT_SYMTAB_SHNDX};
use bald_par::Par;

pub mod copies;
pub mod custom;

/// An ELF64 little-endian file's header fields a patch uses.
#[derive(Clone, Copy, Debug)]
pub struct Header {
    pub kind: u16,
    pub machine: u16,
    pub phoff: u64,
    pub shoff: u64,
    phnum: usize,
    pub shstrndx: usize,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Segment {
    pub kind: u32,
    pub flags: u32,
    pub offset: u64,
    pub vaddr: u64,
    pub filesz: u64,
    pub memsz: u64,
    pub align: u64,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Section {
    pub name: u32,
    pub kind: u32,
    pub flags: u64,
    pub addr: u64,
    pub offset: u64,
    pub size: u64,
    pub link: u32,
    pub info: u32,
    pub align: u64,
    pub entsize: u64,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Symbol {
    pub name: u32,
    pub info: u8,
    pub other: u8,
    /// The section index, `SHN_XINDEX` entries resolved.
    pub shndx: u32,
    pub value: u64,
    pub size: u64,
}

impl Symbol {
    pub fn binding(self) -> u8 {
        self.info >> 4
    }
    pub fn kind(self) -> u8 {
        self.info & 0xf
    }
    pub fn visibility(self) -> u8 {
        self.other & 3
    }
    /// Defined in a section of the file (not undefined, absolute or common).
    pub fn in_section(self) -> bool {
        self.shndx != u32::from(SHN_UNDEF) && self.shndx < u32::from(SHN_LORESERVE)
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Rela {
    pub offset: u64,
    pub sym: u32,
    pub kind: u32,
    pub addend: i64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Dyn {
    pub tag: u64,
    pub value: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ScanRequired;
/// Where a symbol table (`symbols`, named in `names`) has the definition
/// called `name`, by the table's `.gnu.hash` (`hash`): what the loader
/// reads, and no pass over a shared library's hundred thousand exports.
/// Request a scan for a table that does not read, or that has the name twice (as
/// two versions of it): the caller reads the symbols in turn.
pub fn hashed(hash: &[u8], symbols: &[u8], names: &[u8], name: &[u8]) -> Result<Option<usize>, ScanRequired> {
    lookup(hash, symbols, names, name).ok_or(ScanRequired)
}
fn lookup(hash: &[u8], symbols: &[u8], names: &[u8], name: &[u8]) -> Option<Option<usize>> {
    let word = |at: usize| u32_at(hash, at);
    let (buckets, first, filter) = (word(0)? as usize, word(4)? as usize, word(8)? as usize * 8);
    let wanted = bald_elf_hash::gnu_hash(name);
    let mut at = word(16 + filter + (wanted as usize).checked_rem(buckets)? * 4)? as usize;
    let mut found = None;
    while at >= first && at != 0 {
        let chain = word(16 + filter + buckets * 4 + (at - first) * 4)?;
        let symbol = Symbol::read(symbols, at * SYMBOL_SIZE)?;
        if chain | 1 == wanted | 1 && string(names, symbol.name) == Some(name) && found.replace(at).is_some() {
            return None;
        }
        at = if chain & 1 == 0 { at + 1 } else { 0 };
    }
    Some(found)
}

/// How the current output handles x86-64 general- and local-dynamic TLS.
/// Both PIEs and shared libraries may be ET_DYN, so the command decides.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TlsCalls {
    /// An executable relaxes these accesses to local-exec.
    Relax,
    /// A shared library still calls `__tls_get_addr`.
    Keep,
}

pub fn u16_at(data: &[u8], at: usize) -> Option<u16> {
    Some(u16::from_le_bytes(data.get(at..at.checked_add(2)?)?.try_into().ok()?))
}
pub fn u32_at(data: &[u8], at: usize) -> Option<u32> {
    Some(u32::from_le_bytes(data.get(at..at.checked_add(4)?)?.try_into().ok()?))
}
pub fn u64_at(data: &[u8], at: usize) -> Option<u64> {
    Some(u64::from_le_bytes(data.get(at..at.checked_add(8)?)?.try_into().ok()?))
}

/// `data[at..at + len]`, with offsets from file fields.
pub fn span(data: &[u8], at: u64, len: u64) -> Option<&[u8]> {
    let start = usize::try_from(at).ok()?;
    data.get(start..start.checked_add(usize::try_from(len).ok()?)?)
}

/// What a patch does to a file: copies within it (from, to, length), made
/// first from the file as it was, then writes. Later writes win where they
/// overlap.
#[derive(Default)]
pub struct Writes {
    copies: Vec<ImageCopy>,
    pub bytes: Vec<(u64, Vec<u8>)>,
}

#[derive(Clone, Copy)]
pub struct OriginalOffset(pub u64);
#[derive(Clone, Copy)]
pub struct OutputOffset(pub u64);
struct ImageCopy {
    from: OriginalOffset,
    to: OutputOffset,
    length: u64,
}
const PIECE: usize = 2 << 20;

#[inline]
fn piece_offset(at: u64, n: usize) -> u64 {
    at + (n * PIECE) as u64
}

#[inline]
fn write_fits(length: usize, at: u64, size: usize) -> bool {
    let end = usize::try_from(at).ok().and_then(|at| at.checked_add(size));
    !end.is_none_or(|end| end > length)
}

/// Which of the `writes` meet no other one, or `None` if one ends after
/// `length`, the length of the file.
fn alone(writes: &[(u64, Vec<u8>)], length: usize) -> Option<Vec<bool>> {
    let mut by_place: Vec<(u64, usize)> = writes.iter().enumerate().map(|(i, write)| (write.0, i)).collect();
    by_place.sort_unstable_by_key(|write| write.0);
    let mut alone = vec![true; writes.len()];
    // One that starts before the furthest end so far meets the write that
    // reached it. That is the only earlier one that may still have to be
    // marked: any other that ends after this start already met it.
    let (mut reach, mut furthest) = (0, 0);
    for (at, i) in by_place {
        let size = writes[i].1.len();
        // Check the complete range before computing its end.
        if !write_fits(length, at, size) {
            return None;
        }
        if at < reach {
            alone[i] = false;
            alone[furthest] = false;
        }
        let end = at + size as u64;
        if end > reach {
            (reach, furthest) = (end, i);
        }
    }
    Some(alone)
}

/// The `writes` that meet no other, cut into pieces.
fn pieces<'a>(writes: &'a [(u64, Vec<u8>)], alone: &[bool]) -> Vec<(u64, &'a [u8])> {
    let apart = writes.iter().zip(alone).filter(|(_, alone)| **alone).map(|(write, _)| write);
    let cut =
        apart.flat_map(|(at, bytes)| bytes.chunks(PIECE).enumerate().map(|(n, piece)| (piece_offset(*at, n), piece)));
    cut.collect()
}

// Keep the admission check and the raw copy together. This macro
// requires an unsafe call site with an exclusive destination range.
// Kani substitutes only the error payload.
macro_rules! mapped_write {
    ($base:ident, $length:ident, $bytes:ident, $at:ident, $error:expr) => {{
        if !$crate::write_fits($length, $at, $bytes.len()) {
            return Err($error);
        }
        std::ptr::copy_nonoverlapping($bytes.as_ptr(), ($base + $at as usize) as *mut u8, $bytes.len());
        Ok(())
    }};
}

impl Writes {
    pub fn put(&mut self, offset: u64, bytes: Vec<u8>) {
        if !bytes.is_empty() {
            self.bytes.push((offset, bytes));
        }
    }

    pub fn copy(&mut self, from: OriginalOffset, to: OutputOffset, length: u64) {
        // A later identity copy can restore bytes overwritten by an earlier copy.
        if length != 0 && (from.0 != to.0 || !self.copies.is_empty()) {
            self.copies.push(ImageCopy { from, to, length });
        }
    }

    /// Store every write in `file`, the whole output mapped (`store`): the
    /// pieces no other write touches are copied on every core, which
    /// writes through a descriptor are not (the file's lock takes them one
    /// at a time).
    pub fn store_in(&self, par: &Par, file: &mut [u8]) -> std::io::Result<()> {
        let (base, length) = (file.as_mut_ptr() as usize, file.len());
        self.store(par, length, &|bytes, at| {
            // SAFETY: this call borrows the whole file alone. `store`
            // sends overlapping ranges to one thread in their order.
            unsafe {
                mapped_write!(base, length, bytes, at, std::io::Error::other("a write is past the end of the output"))
            }
        })
    }

    /// Store every write with `put` (bytes, offset). A patch of a large
    /// image writes a hundred megabytes, most of it in a few pieces no
    /// other write touches: those go on every core, some megabytes each,
    /// and the ones that overlap after them, in their order.
    fn store(
        &self,
        par: &bald_par::Par,
        length: usize,
        put: &(dyn Fn(&[u8], u64) -> std::io::Result<()> + Sync),
    ) -> std::io::Result<()> {
        use rayon::iter::ParallelIterator as _;
        // Nothing is dispatched before every range was checked. The raw copy
        // checks its own too.
        let Some(alone) = alone(&self.bytes, length) else {
            return Err(std::io::Error::other("a write is past the end of the output"));
        };
        let pieces = pieces(&self.bytes, &alone);
        if pieces.iter().map(|(_, piece)| piece.len()).sum::<usize>() < 2 * PIECE {
            pieces.iter().try_for_each(|(at, piece)| put(piece, *at))?;
        } else {
            par.iter(&pieces).try_for_each(|(at, piece)| put(piece, *at))?;
        }
        let mut met = self.bytes.iter().zip(&alone).filter(|(_, alone)| !**alone);
        met.try_for_each(|((at, bytes), _)| put(bytes, *at))
    }
}

#[test]
fn a_symbol_has_each_field_at_its_wire_offset() {
    let symbol = Symbol {
        name: 0x0403_0201,
        info: 5,
        other: 6,
        shndx: 0x0807,
        value: 0x100f_0e0d_0c0b_0a09,
        size: 0x1817_1615_1413_1211,
    };
    let bytes = symbol.encode();
    assert_eq!(bytes, std::array::from_fn(|i| i as u8 + 1));
    assert_eq!(Symbol::read(&bytes, 0), Some(symbol));
}

#[test]
fn writes_that_meet_are_stored_in_their_order() {
    let mut writes = Writes::default();
    let big = vec![7u8; 5 << 20];
    writes.put(0, big.clone());
    writes.put(6 << 20, vec![1; 64]);
    writes.put((6 << 20) + 32, vec![2; 64]);
    writes.put(100, vec![3; 8]);
    writes.put((6 << 20) + 40, vec![4; 4]);
    writes.put(8 << 20, big);
    let file = bald_par::Mutex::new(vec![0u8; 14 << 20]);
    let put = |bytes: &[u8], at: u64| {
        file.with(|file| file[at as usize..at as usize + bytes.len()].copy_from_slice(bytes));
        Ok(())
    };
    bald_test_support_par::par(|par| writes.store(par, 14 << 20, &put)).unwrap();
    let mut expected = vec![0u8; 14 << 20];
    for (at, bytes) in &writes.bytes {
        expected[*at as usize..*at as usize + bytes.len()].copy_from_slice(bytes);
    }
    assert!(file.into_inner() == expected);
    let mut mapped = vec![0; expected.len()];
    bald_test_support_par::par(|par| writes.store_in(par, &mut mapped)).unwrap();
    assert!(mapped == expected);
}

#[test]
fn invalid_range_is_rejected_before_any_mapped_copy() {
    bald_test_support_par::par(|par| {
        for at in [7, 8, u64::MAX - 1, u64::MAX] {
            let mut writes = Writes::default();
            writes.put(0, vec![1]);
            writes.put(at, vec![2, 3]);
            let mut file = [0; 8];
            assert!(writes.store_in(par, &mut file).is_err());
            assert_eq!(file, [0; 8]);
        }
    });
}

#[test]
fn a_section_is_found_by_its_whole_name() {
    // Sections: none, ".rela.text", ".text" (its tail), the names, and one
    // whose name the table does not end.
    let names = b"\0.rela.text\0.shstrtab\0.tex";
    let mut file = vec![0; 64 + 5 * SECTION_SIZE];
    file[..6].copy_from_slice(b"\x7fELF\x02\x01");
    file[40] = 64;
    file[60] = 5;
    file[62] = 3;
    for (i, name) in [0u8, 1, 6, 12, 22].into_iter().enumerate() {
        file[64 + i * SECTION_SIZE] = name;
    }
    let at = file.len() as u64;
    let header = 64 + 3 * SECTION_SIZE;
    file[header + 4] = 3;
    file[header + 24..header + 32].copy_from_slice(&at.to_le_bytes());
    file[header + 32] = names.len() as u8;
    file.extend(names);
    let elf = Elf::parse(&file).unwrap();
    assert_eq!(elf.section_name(2), Some(&b".text"[..]));
    for (name, index) in [(&b".rela.text"[..], 1), (b".text", 2), (b".shstrtab", 3), (b"", 0)] {
        assert_eq!(elf.find(name), Some(index));
    }
    for absent in [&b".tex"[..], b".rela", b"text", b".text\0.shstrtab", b".text\0"] {
        assert_eq!(elf.find(absent), None);
    }
}

#[test]
fn header_identity_and_section_table_bounds() {
    let mut file = [0; 192];
    file[..6].copy_from_slice(b"\x7fELF\x02\x01");
    for n in 0..64 {
        assert!(Elf::parse(&file[..n]).is_none());
    }
    assert!(Elf::parse(&file[..64]).is_some());
    for i in 0..6 {
        file[i] ^= 1;
        assert!(Elf::parse(&file).is_none());
        file[i] ^= 1;
    }
    file[40] = 64;
    // The extended count needs all of section zero even when it is zero.
    assert!(Elf::parse(&file[..127]).is_none());
    assert!(Elf::parse(&file[..128]).is_some());
    file[96] = 2;
    assert!(Elf::parse(&file[..191]).is_none());
    assert_eq!(Elf::parse(&file).unwrap().sections.len(), 2);
    file[96..104].fill(255);
    assert!(Elf::parse(&file).is_none());
    file[60] = 1;
    assert_eq!(Elf::parse(&file[..128]).unwrap().sections.len(), 1);
}

pub fn string(table: &[u8], at: u32) -> Option<&[u8]> {
    let tail = table.get(usize::try_from(at).ok()?..)?;
    Some(&tail[..memchr::memchr(0, tail)?])
}

/// The default symbol visibility (`st_other & 3`).
pub const STV_DEFAULT: u8 = 0;
pub const STV_HIDDEN: u8 = 2;

pub const SEGMENT_SIZE: usize = 56;
pub const SECTION_SIZE: usize = 64;
pub const SYMBOL_SIZE: usize = 24;
pub const RELA_SIZE: usize = std::mem::size_of::<bald_elf_abi::Rela>();
pub const DYN_SIZE: usize = 16;

impl Segment {
    fn read(data: &[u8], at: usize) -> Option<Self> {
        Some(Self {
            kind: u32_at(data, at)?,
            flags: u32_at(data, at + 4)?,
            offset: u64_at(data, at + 8)?,
            vaddr: u64_at(data, at + 16)?,
            filesz: u64_at(data, at + 32)?,
            memsz: u64_at(data, at + 40)?,
            align: u64_at(data, at + 48)?,
        })
    }
    pub fn encode(self) -> [u8; SEGMENT_SIZE] {
        let mut out = [0; SEGMENT_SIZE];
        Le::put_at::<u32>(&mut out, 0, self.kind);
        Le::put_at::<u32>(&mut out, 4, self.flags);
        Le::put_at::<u64>(&mut out, 8, self.offset);
        Le::put_at::<u64>(&mut out, 16, self.vaddr);
        Le::put_at::<u64>(&mut out, 24, self.vaddr);
        Le::put_at::<u64>(&mut out, 32, self.filesz);
        Le::put_at::<u64>(&mut out, 40, self.memsz);
        Le::put_at::<u64>(&mut out, 48, self.align);
        out
    }
}

impl Section {
    /// Whether any of the `size` bytes at `at` are in it.
    pub fn meets(&self, at: u64, size: u64) -> bool {
        size != 0 && at < self.addr.saturating_add(self.size) && self.addr < at.saturating_add(size)
    }
    pub fn read(data: &[u8], at: usize) -> Option<Self> {
        FixedRecord::at(data, at).map(Self::from_record)
    }
    #[inline]
    fn from_record(row: FixedRecord<'_, SECTION_SIZE>) -> Self {
        Self {
            name: row.u32_le::<0>(),
            kind: row.u32_le::<4>(),
            flags: row.u64_le::<8>(),
            addr: row.u64_le::<16>(),
            offset: row.u64_le::<24>(),
            size: row.u64_le::<32>(),
            link: row.u32_le::<40>(),
            info: row.u32_le::<44>(),
            align: row.u64_le::<48>(),
            entsize: row.u64_le::<56>(),
        }
    }
    pub fn encode(self) -> [u8; SECTION_SIZE] {
        let mut out = [0; SECTION_SIZE];
        Le::put_at::<u32>(&mut out, 0, self.name);
        Le::put_at::<u32>(&mut out, 4, self.kind);
        Le::put_at::<u64>(&mut out, 8, self.flags);
        Le::put_at::<u64>(&mut out, 16, self.addr);
        Le::put_at::<u64>(&mut out, 24, self.offset);
        Le::put_at::<u64>(&mut out, 32, self.size);
        Le::put_at::<u32>(&mut out, 40, self.link);
        Le::put_at::<u32>(&mut out, 44, self.info);
        Le::put_at::<u64>(&mut out, 48, self.align);
        Le::put_at::<u64>(&mut out, 56, self.entsize);
        out
    }
    /// The section's bytes in the file; none for `SHT_NOBITS`.
    pub fn bytes(self, data: &[u8]) -> Option<&[u8]> {
        if self.kind == SHT_NOBITS {
            return Some(&[]);
        }
        span(data, self.offset, self.size)
    }
}

impl Symbol {
    /// The symbol at `at`, its raw 16-bit section index unresolved.
    pub fn read(data: &[u8], at: usize) -> Option<Self> {
        Some(Self {
            name: u32_at(data, at)?,
            info: *data.get(at + 4)?,
            other: *data.get(at + 5)?,
            shndx: u32::from(u16_at(data, at + 6)?),
            value: u64_at(data, at + 8)?,
            size: u64_at(data, at + 16)?,
        })
    }
    /// The entry, with `shndx` written as `SHN_XINDEX` when it does not fit.
    pub fn encode(self) -> [u8; SYMBOL_SIZE] {
        let mut out = [0; SYMBOL_SIZE];
        Le::put_at::<u32>(&mut out, 0, self.name);
        out[4] = self.info;
        out[5] = self.other;
        let shndx = u16::try_from(self.shndx).unwrap_or(SHN_XINDEX);
        Le::put_at::<u16>(&mut out, 6, shndx);
        Le::put_at::<u64>(&mut out, 8, self.value);
        Le::put_at::<u64>(&mut out, 16, self.size);
        out
    }
}

impl From<bald_elf_abi::Rela> for Rela {
    #[inline]
    fn from(row: bald_elf_abi::Rela) -> Self {
        Self { offset: row.r_offset, sym: row.sym(), kind: row.rtype(), addend: row.r_addend }
    }
}

impl Rela {
    #[inline]
    fn from_le(row: bald_elf_abi::Rela) -> Self {
        Self::from(bald_elf_abi::Rela {
            r_offset: u64::from_le(row.r_offset),
            r_info: u64::from_le(row.r_info),
            r_addend: i64::from_le(row.r_addend),
        })
    }

    /// All complete ELF64 RELA rows, including unaligned tables. As for
    /// a section's records, a partial trailing row is ignored.
    pub fn records(par: Option<&Par>, table: &[u8]) -> Option<Vec<Self>> {
        use rayon::iter::ParallelIterator as _;
        let rows = bald_reloc_records::rela_records(table.as_chunks::<RELA_SIZE>().0.as_flattened())?;
        // A position-independent image has millions of dynamic relocations.
        let Some(par) = par.filter(|_| rows.len() >= 1 << 16) else {
            return Some(rows.iter().copied().map(Rela::from_le).collect());
        };
        Some(par.iter(rows).copied().map(Rela::from_le).collect())
    }

    /// Visit every ELF64 RELA row, declining an incomplete final record.
    pub fn visit(table: &[u8], mut visit: impl FnMut(Self) -> Option<()>) -> Option<()> {
        for &row in bald_reloc_records::rela_records(table)? {
            visit(Self::from_le(row))?;
        }
        Some(())
    }

    /// Pair this ELF field with the planner's target for its exact symbol index.
    #[inline]
    pub fn resolve<T: Copy>(&self, targets: &[Option<T>]) -> Option<((u32, u64, i64), T)> {
        Some(((self.kind, self.offset, self.addend), targets.get(self.sym as usize).copied().flatten()?))
    }

    pub fn read(data: &[u8], at: usize) -> Option<Self> {
        bald_binary_read::pod(data, at).map(Self::from_le)
    }
    pub fn encode(self) -> [u8; RELA_SIZE] {
        let mut out = [0; RELA_SIZE];
        Le::put_at::<u64>(&mut out, 0, self.offset);
        let info = (u64::from(self.sym) << 32) | u64::from(self.kind);
        Le::put_at::<u64>(&mut out, 8, info);
        Le::put_at(&mut out, 16, self.addend);
        out
    }
}

/// An ELF64 little-endian object's symbol table, its string table and the
/// index of its first global, read without the rest of its section headers.
/// The first name an object defines globally that `risky` holds (by its
/// `confirm` hash), from its symbol and string tables and first global.
///
/// `meta` is the cache's record of these very symbols: if it lists every
/// global, unversioned, and none it defines is at risk, no name is read.
/// Most of a link's objects define none, and reading every name of a Rust
/// link's archives took a re-placing patch 140 ms of its cores.
pub fn first_risked<'a>(
    (symtab, strtab, first_global): (&[u8], &'a [u8], usize),
    meta: Option<&[bald_input_types::GsymMeta]>,
    confirm: impl Fn(&[u8]) -> u64,
    risky: impl Fn(u64) -> bool,
) -> Result<Option<&'a [u8]>, String> {
    use bald_input_types::GsymMeta;
    let globals = (symtab.len() / SYMBOL_SIZE).saturating_sub(first_global);
    let whole =
        meta.filter(|meta| meta.len() == globals && meta.iter().all(|m| m.flags & GsymMeta::DEFAULT_VERSION == 0));
    let defined = |m: &GsymMeta| m.flags & (1 << 20 | GsymMeta::REPLACE_FULL_LINK) != 0;
    if whole.is_some_and(|meta| !meta.iter().any(|m| defined(m) && risky(m.c))) {
        return Ok(None);
    }
    for at in (first_global * SYMBOL_SIZE..symtab.len()).step_by(SYMBOL_SIZE) {
        let symbol = Symbol::read(symtab, at).ok_or("an archive symbol table is unreadable")?;
        if symbol.binding() == bald_elf_types::STB_LOCAL || symbol.shndx == u32::from(SHN_UNDEF) {
            continue;
        }
        let name = string(strtab, symbol.name).ok_or("an archive symbol name is unreadable")?;
        if risky(confirm(name)) {
            return Ok(Some(name));
        }
    }
    Ok(None)
}

pub fn symbol_tables(data: &[u8]) -> Option<(&[u8], &[u8], usize)> {
    if data.get(..4)? != b"\x7fELF" || data.get(4..6)? != [2, 1] {
        return None;
    }
    let shoff = usize::try_from(u64_at(data, 40)?).ok()?;
    let headers = bald_elf64_view::section_records(data, shoff, u16_at(data, 60)?).ok()?;
    let symtab = headers.iter().find(|row| row.u32_le::<4>() == SHT_SYMTAB).map(Section::from_record)?;
    let strtab = Section::from_record(headers.get(usize::try_from(symtab.link).ok()?)?);
    Some((
        span(data, symtab.offset, symtab.size)?,
        span(data, strtab.offset, strtab.size)?,
        usize::try_from(symtab.info).ok()?,
    ))
}

/// An ELF64 little-endian file: its header, program headers and sections.
pub struct Elf<'a> {
    pub data: &'a [u8],
    pub header: Header,
    pub segments: Vec<Segment>,
    pub sections: Vec<Section>,
    /// `SHT_SYMTAB_SHNDX` contents, for symbols whose index is `SHN_XINDEX`.
    extended: Option<&'a [u8]>,
}

impl<'a> Elf<'a> {
    pub fn parse(data: &'a [u8]) -> Option<Self> {
        if data.get(..4)? != b"\x7fELF" || data.get(4..6)? != [2, 1] {
            return None;
        }
        let phoff = u64_at(data, 32)?;
        let shoff = u64_at(data, 40)?;
        let sections = bald_elf64_view::section_records(
            data,
            usize::try_from(shoff).ok()?,
            if shoff == 0 { 0 } else { u16_at(data, 60)? },
        )
        .ok()?;
        let shstrndx = u16_at(data, 62)?;
        let header = Header {
            kind: u16_at(data, 16)?,
            machine: u16_at(data, 18)?,
            phoff,
            shoff,
            phnum: usize::from(u16_at(data, 56)?),
            shstrndx: if shoff == 0 {
                usize::from(shstrndx)
            } else {
                bald_elf64_view::section_name_index(sections, shstrndx)
            },
        };
        let phoff = usize::try_from(phoff).ok()?;
        let segments = (0..header.phnum)
            .map(|i| Segment::read(data, phoff.checked_add(i.checked_mul(SEGMENT_SIZE)?)?))
            .collect::<Option<Vec<_>>>()?;
        let sections: Vec<_> = sections.iter().map(Section::from_record).collect();
        let extended = sections.iter().find(|s| s.kind == SHT_SYMTAB_SHNDX).and_then(|s| s.bytes(data));
        Some(Self { data, header, segments, sections, extended })
    }

    /// A shared library's `DT_SONAME`, the name what links against it needs.
    pub fn soname(&self) -> Option<&'a [u8]> {
        let table = self.sections.iter().position(|s| s.kind == bald_elf_types::SHT_DYNAMIC)?;
        let (entries, names) = (self.bytes(table)?, self.bytes(self.sections[table].link as usize)?);
        (0..entries.len() / DYN_SIZE)
            .map(|i| i * DYN_SIZE)
            .find(|&at| u64_at(entries, at) == Some(bald_elf_types::DT_SONAME as u64))
            .and_then(|at| string(names, u32::try_from(u64_at(entries, at + 8)?).ok()?))
    }

    pub fn section_name(&self, index: usize) -> Option<&'a [u8]> {
        let names = self.sections.get(self.header.shstrndx)?.bytes(self.data)?;
        string(names, self.sections.get(index)?.name)
    }

    pub fn find(&self, name: &[u8]) -> Option<usize> {
        let names = self.sections.get(self.header.shstrndx)?.bytes(self.data)?;
        if name.contains(&0) {
            return None;
        }
        // Where the name would end tells most sections apart, unmeasured.
        self.sections.iter().position(|section| {
            let ends = |at: usize| Some((at, at.checked_add(name.len())?));
            let place = usize::try_from(section.name).ok().and_then(ends);
            place.is_some_and(|(at, end)| names.get(end) == Some(&0) && names.get(at..end) == Some(name))
        })
    }

    pub fn bytes(&self, index: usize) -> Option<&'a [u8]> {
        self.sections.get(index)?.bytes(self.data)
    }

    /// The symbols of table `index`, extended section indices resolved.
    pub fn symbols(&self, par: &Par, index: usize) -> Option<Vec<Symbol>> {
        use rayon::iter::ParallelIterator as _;
        let table = self.bytes(index)?;
        let count = table.len() / SYMBOL_SIZE;
        let rows = table.as_chunks::<SYMBOL_SIZE>().0;
        let read = |i: usize| {
            let mut symbol = Symbol::read(rows.get(i)?, 0)?;
            if symbol.shndx == u32::from(SHN_XINDEX) {
                symbol.shndx = u32_at(self.extended?, i * 4)?;
            }
            Some(symbol)
        };
        // A debug image has most of a million symbols.
        if count < 1 << 16 {
            let mut symbols = Vec::with_capacity(count);
            for i in 0..count {
                symbols.push(read(i)?);
            }
            return Some(symbols);
        }
        // Each in its place, with no list of parts to join: a failure is
        // noted aside.
        let failed = std::sync::atomic::AtomicBool::new(false);
        let or_note = |i: usize| {
            read(i).unwrap_or_else(|| {
                failed.store(true, std::sync::atomic::Ordering::Relaxed);
                Symbol::default()
            })
        };
        let symbols: Vec<Symbol> = par.into_iter(0..count).map(or_note).collect();
        (!failed.into_inner()).then_some(symbols)
    }

    pub fn symbol_name(&self, index: usize, symbol: Symbol) -> Option<&'a [u8]> {
        let strings = self.bytes(usize::try_from(self.sections.get(index)?.link).ok()?)?;
        string(strings, symbol.name)
    }

    /// Defined dynamic symbols referenced by a relocation outside the
    /// ranges being replaced, once per symbol in relocation order.
    pub fn bound_exports(
        &self,
        par: &Par,
        table: usize,
        relocations: &[Rela],
        gone: &dyn Fn(u64) -> bool,
    ) -> Vec<&'a [u8]> {
        let Some(symbols) = self.symbols(par, table) else { return Vec::new() };
        self.bound_symbols(par, table, &symbols, relocations, gone)
    }

    /// Like [`Self::bound_exports`] with the symbols of `table` already decoded.
    pub fn bound_symbols(
        &self,
        par: &Par,
        table: usize,
        symbols: &[Symbol],
        relocations: &[Rela],
        gone: &dyn Fn(u64) -> bool,
    ) -> Vec<&'a [u8]> {
        use rayon::iter::ParallelIterator as _;
        let Some(strings) = self.sections.get(table).and_then(|section| self.bytes(section.link as usize)) else {
            return Vec::new();
        };
        // Each once, by its place in the table: the bindings are tens of
        // thousands.
        let mut seen = vec![false; symbols.len()];
        let mut first = |sym: u32| seen.get_mut(sym as usize).is_some_and(|seen| !std::mem::replace(seen, true));
        let defined = |sym: u32| symbols.get(sym as usize).filter(|s| sym != 0 && s.shndx != u32::from(SHN_UNDEF));
        let indices = relocations
            .iter()
            .filter(|rela| rela.sym != 0 && !gone(rela.offset) && first(rela.sym))
            .filter_map(|rela| defined(rela.sym))
            .map(|symbol| symbol.name);
        // Preserve the first surviving relocation for each symbol index.
        // On a large DSO, share the long string reads across the pool.
        let name = |&at: &u32| string(strings, at);
        if symbols.len() < 1 << 16 {
            return indices.filter_map(|at| string(strings, at)).collect();
        }
        par.iter(&indices.collect::<Vec<_>>()).filter_map(name).collect()
    }

    /// The records of `SHT_RELA` or `SHT_CREL` section `index`.
    pub fn relas(&self, par: &Par, index: usize) -> Option<Vec<Rela>> {
        let table = self.bytes(index)?;
        if self.sections.get(index)?.kind == bald_elf_types::SHT_CREL {
            return Some(bald_elf_crel::decode(table).ok()?.into_iter().map(Rela::from).collect());
        }
        Rela::records(Some(par), table)
    }

    /// The records of `SHT_RELA` section `index` whose type is `kind`, in
    /// their order, with no other decoded.
    pub fn relas_of(&self, par: &Par, index: usize, kind: u32) -> Vec<Rela> {
        use rayon::iter::ParallelIterator as _;
        let table = self.bytes(index).unwrap_or_default();
        let rows =
            bald_reloc_records::rela_records(table.as_chunks::<RELA_SIZE>().0.as_flattened()).unwrap_or_default();
        let of_kind = |record: &&bald_elf_abi::Rela| u64::from_le(record.r_info) as u32 == kind;
        if rows.len() < 1 << 16 {
            return rows.iter().filter(of_kind).copied().map(Rela::from_le).collect();
        }
        par.iter(rows).filter(of_kind).copied().map(Rela::from_le).collect()
    }

    /// The alignment that every address of a position-independent image keeps:
    /// the loader moves such an image by a multiple of it.
    pub fn load_align(&self) -> u64 {
        let loads = self.segments.iter().filter(|segment| segment.kind == bald_elf_types::PT_LOAD);
        loads.map(|segment| segment.align).max().unwrap_or(1)
    }

    /// The file offset of loaded address `vaddr`, if a `PT_LOAD` maps it
    /// from the file.
    pub fn offset_of(&self, vaddr: u64) -> Option<u64> {
        self.segments
            .iter()
            .find(|s| s.kind == bald_elf_types::PT_LOAD && s.vaddr <= vaddr && vaddr < s.vaddr.saturating_add(s.filesz))
            .map(|s| s.offset + (vaddr - s.vaddr))
    }
}
