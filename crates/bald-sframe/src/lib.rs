//! The merged `.sframe` section (SFrame versions 2 and 3), as GNU ld builds it.
//!
//! Each object has an index of function descriptors (FDEs) and frame rows
//! (FREs). A reader sees one table per section. The merged table sorts live
//! functions by address and retains their rows; `PT_GNU_SFRAME` names it.
//! V2 has 20-byte descriptors. V3 has a 16-byte index with 64-bit field-relative
//! starts and stores the descriptor attributes at the beginning of each row block.

use anyhow::{Context, Result, bail};
use bald_elf_types::{Arch, R_AARCH64_PREL32, R_AARCH64_PREL64, R_X86_64_PC32, R_X86_64_PC64};
use bald_input_types::{FileRef, InputSectionId, SymbolId, SymbolValue};
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_placement::{DROPPED, Placement};
use bald_parallel_write::image::ImageMut;
use bald_reloc_records::iter::Iter as Relas;
use rayon::prelude::*;
const MAGIC: u16 = 0xdee2;
const VERSION_2: u8 = 2;
const VERSION_3: u8 = 3;
const F_FUNC_START_PCREL: u8 = 4;
const MIXED_VERSIONS: &str = "cannot combine SFrame v2 and v3 tables";
const V3_INDEX: usize = 16;
// In v3 the row count, info, info2, and repetition size precede each row block.
const V3_ATTR: usize = 5;
const F_FDE_SORTED: u8 = 1;
const F_FRAME_POINTER: u8 = 2;
const HEADER: usize = 28;
const FDE: usize = 20;
/// An FDE whose FREs repeat every `rep` bytes of its function.
const FDE_PCMASK: u8 = 0x10;
/// An FRE info byte: CFA from the stack pointer, at one 1-byte offset.
const CFA_SP: u8 = 0x03;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
enum Version {
    V2 = VERSION_2,
    V3 = VERSION_3,
}
struct FdeCount(u32);
struct FreCount(u32);
struct FreBytes(u32);
struct Counts(FdeCount, FreCount, FreBytes);
/// The merged table's contents, but for addresses.
#[derive(Clone, Debug)]
pub struct Plan {
    version: Version,
    fdes: Vec<Fde>,
    /// FDEs for code the linker made: the PLT.
    synthetic: Vec<Synthetic>,
    /// The ABI and the fixed CFA and RA offsets, which every input shares.
    abi: [u8; 3],
    /// Every input says its functions keep a frame pointer.
    frame_pointer: bool,
    fre_bytes: u64,
    big_endian: bool,
}
/// One kept FDE of an input table.
#[derive(Clone, Copy, Debug)]
struct Fde {
    section: InputSectionId,
    /// The FDE's offset in its input section.
    at: usize,
    /// Its FREs' offset and length in the input section, and their count.
    fres: usize,
    fre_len: usize,
    num_fres: u32,
    /// The symbol and addend of the relocation giving its function's start.
    sym: u32,
    addend: i64,
}
/// An FDE for linker-made code, `size` bytes at `offset` in `section`.
#[derive(Clone, Copy, Debug)]
struct Synthetic {
    section: OutputSectionId,
    offset: u64,
    size: u32,
    /// The FDE's info byte and repetition size.
    info: u8,
    rep: u8,
    /// Its FREs: start offset, info byte and CFA offset each.
    fres: &'static [u8],
}
impl Plan {
    pub fn size(&self) -> u64 {
        let stride = if self.version == Version::V3 { V3_INDEX } else { FDE };
        (HEADER + (self.fdes.len() + self.synthetic.len()) * stride) as u64 + self.row_bytes()
    }

    fn row_bytes(&self) -> u64 {
        let attributes = if self.version == Version::V3 { self.synthetic.len() * V3_ATTR } else { 0 };
        self.fre_bytes + attributes as u64
    }

    /// Describe the lazy half of a split IBT PLT. Its resolver pushes the
    /// relocation index after ENDBR, while PLT0 pushes the link map.
    pub fn add_x86_64_ibt_lazy(&mut self, section: OutputSectionId, size: u64) {
        const HEADER: &[u8] = &[0, CFA_SP, 16, 6, CFA_SP, 24];
        const ENTRY: &[u8] = &[0, CFA_SP, 8, 9, CFA_SP, 16];
        let Ok(entries) = u32::try_from(size.saturating_sub(16)) else { return };
        for (offset, size, info, rep, fres) in [(0, 16, 0, 0, HEADER), (16, entries, FDE_PCMASK, 16, ENTRY)] {
            if size != 0 {
                self.fre_bytes += fres.len() as u64;
                self.synthetic.push(Synthetic { section, offset, size, info, rep, fres });
            }
        }
    }

    /// Describe an x86-64 `.plt` of `size` bytes, its header `header` bytes
    /// and its entries `entry` bytes, as GNU ld does: one FDE for the
    /// header, entered with the lazy entry's push done, and one whose FREs
    /// repeat for every entry. An IBT PLT's entries push nothing; its header
    /// pushes twice.
    pub fn add_x86_64_plt(&mut self, section: OutputSectionId, size: u64, header: u64, entry: u64, ibt: bool) {
        const PLT0: &[u8] = &[0, CFA_SP, 16, 6, CFA_SP, 24];
        const IBT_PLT0: &[u8] = &[0, CFA_SP, 8, 6, CFA_SP, 16, 12, CFA_SP, 24];
        const PLTN: &[u8] = &[0, CFA_SP, 8, 11, CFA_SP, 16];
        const IBT_PLTN: &[u8] = &[0, CFA_SP, 8];
        let (Ok(header_size), Ok(entries), Ok(rep)) =
            (u32::try_from(header), u32::try_from(size.saturating_sub(header)), u8::try_from(entry))
        else {
            return;
        };
        let (plt0, pltn) = if ibt { (IBT_PLT0, IBT_PLTN) } else { (PLT0, PLTN) };
        for (offset, size, info, rep, fres) in [(0, header_size, 0, 0, plt0), (header, entries, FDE_PCMASK, rep, pltn)]
        {
            if size == 0 {
                continue;
            }
            self.fre_bytes += fres.len() as u64;
            self.synthetic.push(Synthetic { section, offset, size, info, rep, fres });
        }
    }
}
/// The v2 function-start relocation on `arch`; `None` where
/// SFrame is not defined.
#[expect(clippy::wildcard_enum_match_arm)]
pub fn start_relocation(arch: Arch) -> Option<u32> {
    match arch {
        Arch::X86_64 | Arch::X32 => Some(R_X86_64_PC32),
        Arch::Aarch64 | Arch::Aarch64Be => Some(R_AARCH64_PREL32),
        Arch::S390x => Some(5), // R_390_PC32
        _ => None,
    }
}
/// Bounds-checked fields of one input table.
struct Reader<'a> {
    bytes: &'a [u8],
    big_endian: bool,
}
impl Reader<'_> {
    // Keep the bounds check at the field use, including in both table specializations.
    #[inline(always)]
    fn field<const N: usize>(&self, at: usize) -> std::result::Result<[u8; N], String> {
        let bytes = self.bytes.get(at..at + N).ok_or("truncated table")?;
        let mut field: [u8; N] = bytes.try_into().unwrap();
        if self.big_endian {
            field.reverse();
        }
        Ok(field)
    }

    #[inline]
    fn u8(&self, at: usize) -> std::result::Result<u8, String> {
        Ok(self.field::<1>(at)?[0])
    }

    #[inline]
    fn u16(&self, at: usize) -> std::result::Result<u16, String> {
        Ok(u16::from_le_bytes(self.field(at)?))
    }

    #[inline]
    fn u32(&self, at: usize) -> std::result::Result<usize, String> {
        Ok(u32::from_le_bytes(self.field(at)?) as usize)
    }
}
/// One input table: its header facts and the FDEs of live functions.
struct Input {
    version: Version,
    abi: [u8; 3],
    frame_pointer: bool,
    big_endian: bool,
    fdes: Vec<Fde>,
}
/// Plan the merged table of `inputs` (the `.sframe` input sections, in
/// input order), keeping the FDEs whose function's section `placements`
/// keeps. `Ok(Err(reason))` means the inputs cannot be merged.
pub fn plan(
    par: &bald_par::Par,
    files: &[FileRef],
    placements: &[&mut [Placement]],
    inputs: &[InputSectionId],
    relocation: u32,
) -> Result<std::result::Result<Plan, String>> {
    let parsed = {
        par.iter(inputs)
            .map(|&section| -> Result<std::result::Result<Input, String>> {
                let file = &files[section.file().index()];
                let input = parse(file, section, placements[section.file().index()], relocation)?;
                Ok(input.map_err(|reason| format!("{}: {reason}", file.name)))
            })
            .collect::<Result<Vec<_>>>()
    }?;
    Ok(join(files, inputs, parsed))
}
/// One plan for the tables of all `inputs`, which have to agree on the format.
fn join(
    files: &[FileRef],
    inputs: &[InputSectionId],
    parsed: Vec<std::result::Result<Input, String>>,
) -> std::result::Result<Plan, String> {
    let mut rest = parsed.into_iter();
    let Some(first) = rest.next() else { return Err("no input tables".into()) };
    let Input { version, abi, frame_pointer, big_endian, fdes } = first?;
    let fre_bytes = fre_bytes(&fdes);
    let mut plan = Plan { version, fdes, synthetic: Vec::new(), abi, frame_pointer, fre_bytes, big_endian };
    for (k, input) in rest.enumerate() {
        let input = input?;
        if input.version != plan.version {
            // Name the input, as GNU ld does since PR 33849.
            let (file, version) = (&files[inputs[k + 1].file().index()].name, input.version as u8);
            return Err(format!("{file}: {MIXED_VERSIONS} (v{version} here, v{} before)", plan.version as u8));
        }
        if input.abi != plan.abi || input.big_endian != plan.big_endian {
            return Err("inputs disagree on the SFrame ABI".into());
        }
        plan.frame_pointer &= input.frame_pointer;
        plan.fre_bytes += self::fre_bytes(&input.fdes);
        plan.fdes.extend_from_slice(&input.fdes);
    }
    Ok(plan)
}
fn fre_bytes(fdes: &[Fde]) -> u64 {
    let mut total = 0;
    for fde in fdes {
        total += fde.fre_len as u64;
    }
    total
}
fn parse(
    file: &FileRef,
    section: InputSectionId,
    placements: &[Placement],
    relocation: u32,
) -> Result<std::result::Result<Input, String>> {
    let shndx = section.section().index();
    let bytes = file.section_bytes(shndx)?;
    // Descriptors visit their relocation sites in increasing section-offset order.
    let mut scratch = Vec::new();
    let relas = file.relas_for(shndx)?.in_offset_order(&mut scratch).iter();
    let r = Reader { bytes, big_endian: file.big_endian };
    if bytes.is_empty() {
        return Ok(Err("an empty table".into()));
    }
    Ok(if bytes.get(2) == Some(&VERSION_3) {
        match wide_start(relocation) {
            Some(wide) => tables::<V3_INDEX>(file, section, placements, &r, wide, relas),
            None => Err(format!("no v3 equivalent for start relocation type {relocation}")),
        }
    } else {
        tables::<FDE>(file, section, placements, &r, relocation, relas)
    })
}
/// The relocation for a function's start in version 3, whose field has eight bytes instead of four.
fn wide_start(relocation: u32) -> Option<u32> {
    match relocation {
        R_X86_64_PC32 => Some(R_X86_64_PC64),
        R_AARCH64_PREL32 => Some(R_AARCH64_PREL64),
        5 => Some(23), // R_390_PC32 to R_390_PC64
        _ => None,
    }
}
/// The tables of one section. An assembler makes one, and a `-r` output concatenates several,
/// each aligned to 8 bytes.
fn tables<const STRIDE: usize>(
    file: &FileRef,
    section: InputSectionId,
    placements: &[Placement],
    r: &Reader,
    relocation: u32,
    mut relas: Relas<'_>,
) -> std::result::Result<Input, String> {
    let (first, mut end) = table::<STRIDE>(r, 0)?;
    let mut fdes = Vec::new();
    keep(file, section, placements, relocation, &mut relas, first.fdes, &mut fdes)?;
    let mut frame_pointer = first.frame_pointer;
    while let Some(start) = next_table(r.bytes, end)? {
        let (next, stop) = table::<STRIDE>(r, start)?;
        if next.abi != first.abi {
            return Err("tables disagree on the SFrame ABI".into());
        }
        frame_pointer &= next.frame_pointer;
        keep(file, section, placements, relocation, &mut relas, next.fdes, &mut fdes)?;
        end = stop;
    }
    let version = if STRIDE == V3_INDEX { Version::V3 } else { Version::V2 };
    Ok(Input { version, abi: first.abi, frame_pointer, big_endian: r.big_endian, fdes })
}
/// Add the FDEs of live functions to `kept`, each with its function's symbol.
fn keep(
    file: &FileRef,
    section: InputSectionId,
    placements: &[Placement],
    relocation: u32,
    relas: &mut Relas<'_>,
    fdes: Vec<Fde>,
    kept: &mut Vec<Fde>,
) -> std::result::Result<(), String> {
    for fde in fdes {
        let at = fde.at as u64;
        let rela = relas.find(|rela| rela.r_offset >= at).filter(|rela| rela.r_offset == at);
        let Some(rela) = rela else { return Err("an FDE without a start relocation".into()) };
        if rela.rtype() == 0 {
            continue;
        }
        if rela.rtype() != relocation {
            return Err(format!("FDE start relocation type {}", rela.rtype()));
        }
        if is_live(file, placements, rela.sym()) {
            kept.push(Fde { section, sym: rela.sym(), addend: rela.r_addend, ..fde });
        }
    }
    Ok(())
}
fn is_live(file: &FileRef, placements: &[Placement], sym: u32) -> bool {
    let Some(target) = file.sym_real_section(SymbolId::from_u32(sym).index()) else { return false };
    placements.get(target.index()).is_some_and(|placement| placement.out_sec != DROPPED)
}

// Partial links can leave more than one alignment unit of trailing zeroes.
fn next_table(bytes: &[u8], end: usize) -> std::result::Result<Option<usize>, &'static str> {
    let Some(padding) = bytes[end..].iter().position(|&b| b != 0) else { return Ok(None) };
    let start = end + padding;
    if !start.is_multiple_of(8) {
        return Err("bytes between tables");
    }
    Ok(Some(start))
}
/// The header facts and FDEs of one table.
struct Table {
    abi: [u8; 3],
    frame_pointer: bool,
    fdes: Vec<Fde>,
}
/// How many bytes each row of an FDE with this info byte has for its address.
#[inline(always)]
fn address_size(info: u8) -> Option<usize> {
    match info & 0xf {
        0 => Some(1),
        1 => Some(2),
        2 => Some(4),
        _ => None,
    }
}
/// The end of `count` FREs from `end` on. Each has a start address, an info byte and then
/// its offsets, whose count and width the info byte gives.
#[inline(always)]
fn rows_end(rows: &Reader, mut end: usize, count: u32, address_size: usize) -> std::result::Result<usize, String> {
    for _ in 0..count {
        let info = rows.u8(end + address_size)?;
        let width = match (info >> 5) & 3 {
            3 => return Err("FRE offset width 3".into()),
            width => 1 << width,
        };
        end += address_size + 1 + usize::from((info >> 1) & 0xf) * width;
    }
    Ok(end)
}
/// Parse the table at `start`, with the FREs of each FDE. Returns the table and its end.
fn table<const STRIDE: usize>(r: &Reader, start: usize) -> std::result::Result<(Table, usize), String> {
    if r.u16(start)? != MAGIC {
        return Err("not an SFrame table".to_string());
    }
    let version = r.u8(start + 2)?;
    let expected = if STRIDE == V3_INDEX { VERSION_3 } else { VERSION_2 };
    if version != expected {
        if start != 0 && matches!(version, VERSION_2 | VERSION_3) {
            return Err(MIXED_VERSIONS.into());
        }
        return Err(format!("SFrame version {version}"));
    }
    if STRIDE == V3_INDEX && r.u8(start + 3)? & F_FUNC_START_PCREL == 0 {
        return Err("SFrame v3 function starts must be PC-relative".into());
    }
    let body = start + HEADER + usize::from(r.u8(start + 7)?);
    let (fdes_at, fres_at) = (body + r.u32(start + 20)?, body + r.u32(start + 24)?);
    let fres_end = fres_at + r.u32(start + 16)?;
    if fres_end > r.bytes.len() {
        return Err("FREs past the section".into());
    }
    let count = r.u32(start + 8)?;
    let fdes_end =
        count.checked_mul(STRIDE).and_then(|size| fdes_at.checked_add(size)).ok_or("FDE table is too large")?;
    if fdes_end > fres_at {
        return Err("FDEs overlap or extend past the frame-row table".into());
    }
    let rows = Reader { bytes: &r.bytes[..fres_end], big_endian: r.big_endian };
    // The index lies in the section, which bounds the count.
    let mut fdes = Vec::with_capacity(count);
    for i in 0..count {
        let at = fdes_at + i * STRIDE;
        // The whole entry is copied on output, its padding bytes included.
        r.bytes.get(at..at + STRIDE).ok_or("truncated table")?;
        let (fres, num_fres, info, first) = if STRIDE == V3_INDEX {
            let block = fres_at + r.u32(at + 12)?;
            rows.field::<V3_ATTR>(block)?;
            (block, u32::from(rows.u16(block)?), rows.u8(block + 2)?, block + V3_ATTR)
        } else {
            let fres = fres_at + r.u32(at + 8)?;
            (fres, r.u32(at + 12)? as u32, r.u8(at + 16)?, fres)
        };
        let Some(address_size) = address_size(info) else { return Err(format!("FRE type {}", info & 0xf)) };
        let end = rows_end(&rows, first, num_fres, address_size)?;
        if end > fres_end {
            return Err("FREs past the table".into());
        }
        let fde = Fde {
            section: InputSectionId::from_usize_unchecked(0, 0),
            at,
            fres,
            fre_len: end - fres,
            num_fres,
            sym: 0,
            addend: 0,
        };
        fdes.push(fde);
    }
    let table = Table {
        abi: [r.u8(start + 4)?, r.u8(start + 5)?, r.u8(start + 6)?],
        frame_pointer: r.u8(start + 3)? & F_FRAME_POINTER != 0,
        fdes,
    };
    Ok((table, fres_end))
}
/// Write `plan`'s table into `out` at `section`, each FDE's function start
/// resolved through `values` (final symbol values by file and symbol), and
/// the linker-made code's through `outsecs`.
#[expect(clippy::too_many_arguments, reason = "the table's inputs and the Par its sort runs on")]
pub fn write(
    par: &bald_par::Par,
    out: &mut ImageMut<'_>,
    plan: &Plan,
    section: &OutputSection,
    outsecs: &[OutputSection],
    files: &[FileRef],
    values: &[&[SymbolValue]],
    symbol_flags: &[&[u8]],
) -> Result<()> {
    let mut starts = starts(plan, outsecs, values, symbol_flags)?;
    par.sort_unstable(&mut starts);
    empty_first(&mut starts, plan, files)?;
    // The header has 32 bits for the size of the FDEs and for that of the FREs.
    if plan.size() > u64::from(u32::MAX) {
        bail!(".sframe exceeds 4 GiB");
    }
    let base = section.offset.get() as usize;
    let table = &mut out[base..base + plan.size() as usize];
    if plan.version == Version::V3 {
        write_sorted::<V3_INDEX>(table, plan, section.addr, files, &starts)
    } else {
        write_sorted::<FDE>(table, plan, section.addr, files, &starts)
    }
}
/// Where each function of the table starts, with its number: first those of the inputs, then the linker's own.
fn starts(
    plan: &Plan,
    outsecs: &[OutputSection],
    values: &[&[SymbolValue]],
    symbol_flags: &[&[u8]],
) -> Result<Vec<(u64, usize)>> {
    let mut starts = Vec::with_capacity(plan.fdes.len() + plan.synthetic.len());
    for fde in &plan.fdes {
        let (file, sym) = (fde.section.file().index(), fde.sym as usize);
        let value = values[file].get(sym).and_then(|value| value.get(symbol_flags[file][sym]));
        let value = value.context("an SFrame FDE's function has no address")?;
        starts.push((value.wrapping_add_signed(fde.addend), starts.len()));
    }
    for fde in &plan.synthetic {
        starts.push((outsecs[fde.section.index()].addr + fde.offset, starts.len()));
    }
    Ok(starts)
}
/// Order the functions that start at the same address by their size. A reader takes the last row that starts at an address or
/// before it, so an empty function at the end of a section must not come behind the first function of the next section.
fn empty_first(starts: &mut [(u64, usize)], plan: &Plan, files: &[FileRef]) -> Result<()> {
    let size = |index: usize| -> Result<u32> {
        let Some(fde) = plan.fdes.get(index) else { return Ok(plan.synthetic[index - plan.fdes.len()].size) };
        let bytes = files[fde.section.file().index()].section_bytes(fde.section.section().index())?;
        let at = if plan.version == Version::V3 { size_field::<V3_INDEX>(fde.at) } else { size_field::<FDE>(fde.at) };
        let size = bytes[at..at + 4].try_into()?;
        Ok(if plan.big_endian { u32::from_be_bytes(size) } else { u32::from_le_bytes(size) })
    };
    for same in starts.chunk_by_mut(|a, b| a.0 == b.0).filter(|same| same.len() > 1) {
        let mut sized = same.iter().map(|&(_, index)| Ok((size(index)?, index))).collect::<Result<Vec<_>>>()?;
        sized.sort_unstable();
        for (start, (_, index)) in same.iter_mut().zip(sized) {
            start.1 = index;
        }
    }
    Ok(())
}
/// Fill the table at address `base` with its rows, whose functions and numbers `starts` has in order.
fn write_sorted<const STRIDE: usize>(
    table: &mut [u8],
    plan: &Plan,
    base: u64,
    files: &[FileRef],
    starts: &[(u64, usize)],
) -> Result<()> {
    let be = plan.big_endian;
    let synthetic_fres = plan.synthetic.iter().map(|fde| fde.fres.len() as u32 / 3);
    let num_fres = plan.fdes.iter().map(|fde| fde.num_fres).sum::<u32>() + synthetic_fres.sum::<u32>();
    let fdes = plan.fdes.len() + plan.synthetic.len();
    let fre_start = HEADER + fdes * STRIDE;
    let counts = Counts(FdeCount(fdes as u32), FreCount(num_fres), FreBytes(plan.row_bytes() as u32));
    header::<STRIDE>(table, be, plan.abi, plan.frame_pointer, counts);
    // The v2 header says so already.
    table[3] |= F_FDE_SORTED;
    let mut fre_at = 0usize;
    for (k, &(start, index)) in starts.iter().enumerate() {
        let at = HEADER + k * STRIDE;
        write_start::<STRIDE>(table, at, start, base, be)?;
        let rows = (fre_start + fre_at, fre_at as u32);
        fre_at += match plan.fdes.get(index) {
            Some(fde) => {
                let input = files[fde.section.file().index()].section_bytes(fde.section.section().index())?;
                write_input::<STRIDE>(table, at, rows, fde, input, be)
            }
            None => write_synthetic::<STRIDE>(table, at, rows, &plan.synthetic[index - plan.fdes.len()], be),
        };
    }
    Ok(())
}
#[inline]
fn bytes2(value: u16, be: bool) -> [u8; 2] {
    if be { value.to_be_bytes() } else { value.to_le_bytes() }
}
#[inline]
fn bytes4(value: u32, be: bool) -> [u8; 4] {
    if be { value.to_be_bytes() } else { value.to_le_bytes() }
}
#[inline]
fn bytes8(value: u64, be: bool) -> [u8; 8] {
    if be { value.to_be_bytes() } else { value.to_le_bytes() }
}
/// Where the FDE at `at` has the size of its function. The offset of its FREs follows.
#[inline]
const fn size_field<const STRIDE: usize>(at: usize) -> usize {
    if STRIDE == V3_INDEX { at + 8 } else { at + 4 }
}
/// The start of the function at `start`, in the FDE at `at` of the table at `base`.
#[inline]
fn write_start<const STRIDE: usize>(table: &mut [u8], at: usize, start: u64, base: u64, be: bool) -> Result<()> {
    let distance = start.wrapping_sub(base);
    if STRIDE == V3_INDEX {
        table[at..at + 8].copy_from_slice(&bytes8(distance.wrapping_sub(at as u64), be));
        return Ok(());
    }
    let Ok(relative) = i32::try_from(distance as i64) else {
        bail!("function at {start:#x} is out of reach of .sframe at {base:#x}");
    };
    table[at..at + 4].copy_from_slice(&bytes4(relative as u32, be));
    Ok(())
}
/// The rest of the FDE at `at` for linker-made code, and its FREs. `rows` is where they go in the table, and among all
/// FREs. Returns how many bytes they take.
#[inline]
fn write_synthetic<const STRIDE: usize>(
    table: &mut [u8],
    at: usize,
    (to, offset): (usize, u32),
    fde: &Synthetic,
    be: bool,
) -> usize {
    let size_at = size_field::<STRIDE>(at);
    let num_fres = fde.fres.len() as u32 / 3;
    table[size_at..size_at + 4].copy_from_slice(&bytes4(fde.size, be));
    table[size_at + 4..size_at + 8].copy_from_slice(&bytes4(offset, be));
    if STRIDE == V3_INDEX {
        table[to..to + 2].copy_from_slice(&bytes2(num_fres as u16, be));
        table[to + 2..to + V3_ATTR].copy_from_slice(&[fde.info, 0, fde.rep]);
        table[to + V3_ATTR..to + V3_ATTR + fde.fres.len()].copy_from_slice(fde.fres);
        return V3_ATTR + fde.fres.len();
    }
    table[at + 12..at + 16].copy_from_slice(&bytes4(num_fres, be));
    table[at + 16..at + FDE].copy_from_slice(&[fde.info, fde.rep, 0, 0]);
    table[to..to + fde.fres.len()].copy_from_slice(fde.fres);
    fde.fres.len()
}
/// The same for an FDE of the table `input`.
#[inline]
fn write_input<const STRIDE: usize>(
    table: &mut [u8],
    at: usize,
    (to, offset): (usize, u32),
    fde: &Fde,
    input: &[u8],
    be: bool,
) -> usize {
    let (size_at, input_size) = (size_field::<STRIDE>(at), size_field::<STRIDE>(fde.at));
    table[size_at..size_at + 4].copy_from_slice(&input[input_size..input_size + 4]);
    table[size_at + 4..size_at + 8].copy_from_slice(&bytes4(offset, be));
    if STRIDE == FDE {
        table[at + 12..at + FDE].copy_from_slice(&input[fde.at + 12..fde.at + FDE]);
    }
    table[to..to + fde.fre_len].copy_from_slice(&input[fde.fres..fde.fres + fde.fre_len]);
    fde.fre_len
}

/// Write a table header without an auxiliary header: FDEs at the start of
/// the body, then FREs; `counts` are the FDEs, the FREs and the FRE bytes.
fn header<const STRIDE: usize>(table: &mut [u8], be: bool, abi: [u8; 3], frame_pointer: bool, counts: Counts) {
    let u32_bytes = |v: u32| if be { v.to_be_bytes() } else { v.to_le_bytes() };
    let magic = if be { MAGIC.to_be_bytes() } else { MAGIC.to_le_bytes() };
    table[..2].copy_from_slice(&magic);
    let (version, flags) = if STRIDE == V3_INDEX {
        (VERSION_3, F_FUNC_START_PCREL)
    } else {
        (VERSION_2, F_FDE_SORTED | if frame_pointer { F_FRAME_POINTER } else { 0 })
    };
    table[2] = version;
    table[3] = flags;
    table[4..7].copy_from_slice(&abi);
    table[7] = 0; // no auxiliary header
    let Counts(FdeCount(fdes), FreCount(num_fres), FreBytes(fre_bytes)) = counts;
    for (at, value) in [(8, fdes), (12, num_fres), (16, fre_bytes), (20, 0), (24, fdes * STRIDE as u32)] {
        table[at..at + 4].copy_from_slice(&u32_bytes(value));
    }
}

/// GNU ld's `-r`: the tables of `bytes`, a relocatable output's `.sframe`
/// (its inputs' tables concatenated), merged into one in place, its FDEs in
/// input order and the rest of the section zeros, as GNU ld writes it; a
/// reader parses one table per section. `relocations` are the section's
/// relocation offsets, each in an FDE's start field, and move with their
/// FDE. `false`, with nothing changed, when the section is not tables
/// (a script put something else in it) or a relocation is elsewhere.
pub fn merge_relocatable(bytes: &mut [u8], big_endian: bool, relocations: &mut [u64]) -> bool {
    merge_relocatable_checked(bytes, big_endian, relocations).unwrap_or(false)
}

/// A mixed-version partial link cannot be consumed as one SFrame table.
pub fn merge_relocatable_checked(bytes: &mut [u8], big_endian: bool, relocations: &mut [u64]) -> Result<bool> {
    if bytes.get(2) == Some(&VERSION_3) {
        merge_tables::<V3_INDEX>(bytes, big_endian, relocations)
    } else {
        merge_tables::<FDE>(bytes, big_endian, relocations)
    }
}

fn merge_tables<const STRIDE: usize>(bytes: &mut [u8], big_endian: bool, relocations: &mut [u64]) -> Result<bool> {
    if relocations.len() > 16 && relocations.is_sorted() {
        merge_impl::<STRIDE, true>(bytes, big_endian, relocations)
    } else {
        merge_impl::<STRIDE, false>(bytes, big_endian, relocations)
    }
}

// Keep cursor setup out of the small/unordered implementation's generated code.
#[inline(never)]
fn merge_impl<const STRIDE: usize, const ORDERED: bool>(
    bytes: &mut [u8],
    big_endian: bool,
    relocations: &mut [u64],
) -> Result<bool> {
    let r = Reader { bytes, big_endian };
    let mut merged: Option<Table> = None;
    let mut single_table = true;
    let mut start = 0;
    while start < bytes.len() {
        let (table, end) = match table::<STRIDE>(&r, start) {
            Ok(parsed) => parsed,
            Err(reason) if reason == MIXED_VERSIONS => bail!("{reason}"),
            Err(_) => return Ok(false),
        };
        if let Some(merged) = &mut merged {
            single_table = false;
            let join = merged.fdes.last().zip(table.fdes.first());
            if table.abi != merged.abi || join.is_some_and(|(a, b)| a.at + STRIDE > b.at) {
                return Ok(false);
            }
            merged.frame_pointer &= table.frame_pointer;
            merged.fdes.extend(table.fdes);
        } else {
            // Reuse the first table's allocation.
            merged = Some(table);
        }
        match next_table(bytes, end) {
            Ok(Some(next)) => start = next,
            Ok(None) => break,
            Err(_) => return Ok(false),
        }
    }
    let Some(Table { abi, frame_pointer, fdes }) = merged else {
        return Ok(false);
    };
    // Each parsed table is contiguous. Joins above preserve section order.
    let ordered = SectionOrder::<STRIDE>(&fdes);
    let new_offsets = if single_table {
        // Interior bytes move by the same delta, even with an auxiliary header.
        let moved = |&offset: &u64| {
            let first = fdes.first()?.at as u64;
            let end = fdes.last()?.at as u64 + STRIDE as u64;
            (first..end).contains(&offset).then(|| HEADER as u64 + (offset - first))
        };
        relocations.iter().map(moved).collect()
    } else if ORDERED {
        ordered_offsets(ordered, relocations)
    } else {
        relocations.iter().map(|&offset| ordered.moved(ordered.predecessor(offset)?, offset)).collect()
    };
    let Some(new_offsets) = new_offsets else {
        return Ok(false);
    };
    let fre_bytes: usize = fdes.iter().map(|fde| fde.fre_len).sum();
    let num_fres = fdes.iter().map(|fde| fde.num_fres).sum::<u32>();
    let fre_start = HEADER + fdes.len() * STRIDE;
    if fre_start + fre_bytes > bytes.len() || u32::try_from(fre_start + fre_bytes).is_err() {
        return Ok(false);
    }
    let mut merged = vec![0; bytes.len()];
    let counts = Counts(FdeCount(fdes.len() as u32), FreCount(num_fres), FreBytes(fre_bytes as u32));
    header::<STRIDE>(&mut merged, big_endian, abi, frame_pointer, counts);
    // FDEs in input order are not sorted by PC once a final link places the
    // text sections (GNU ld PR 32789).
    merged[3] &= !F_FDE_SORTED;
    let mut fre_at = 0;
    for (k, fde) in fdes.iter().enumerate() {
        let at = HEADER + k * STRIDE;
        merged[at..at + STRIDE].copy_from_slice(&bytes[fde.at..fde.at + STRIDE]);
        let offset = fre_at as u32;
        let offset = if big_endian { offset.to_be_bytes() } else { offset.to_le_bytes() };
        let offset_at = at + if STRIDE == V3_INDEX { 12 } else { 8 };
        merged[offset_at..offset_at + 4].copy_from_slice(&offset);
        let to = fre_start + fre_at;
        merged[to..to + fde.fre_len].copy_from_slice(&bytes[fde.fres..fde.fres + fde.fre_len]);
        fre_at += fde.fre_len;
    }
    bytes.copy_from_slice(&merged);
    relocations.copy_from_slice(&new_offsets);
    Ok(true)
}
struct SectionOrder<'a, const STRIDE: usize>(&'a [Fde]);
impl<const STRIDE: usize> SectionOrder<'_, STRIDE> {
    fn predecessor(&self, offset: u64) -> Option<usize> {
        self.0.partition_point(|fde| fde.at as u64 <= offset).checked_sub(1)
    }
    fn moved(&self, k: usize, offset: u64) -> Option<u64> {
        let within = offset - self.0[k].at as u64;
        (within < STRIDE as u64).then_some((HEADER + k * STRIDE) as u64 + within)
    }
}
// Repeated and adjacent fields avoid bisection, sparse jumps use the same directory.
#[inline(never)]
fn ordered_offsets<const N: usize>(order: SectionOrder<'_, N>, relocations: &[u64]) -> Option<Vec<u64>> {
    let fdes = order.0;
    let mut next = 0;
    let contains = |fde: &Fde, offset: u64| offset >= fde.at as u64 && offset - (fde.at as u64) < N as u64;
    relocations
        .iter()
        .map(|&offset| {
            let k = if fdes.get(next).is_some_and(|fde| contains(fde, offset)) {
                next
            } else if next != 0 && contains(&fdes[next - 1], offset) {
                next - 1
            } else {
                order.predecessor(offset)?
            };
            next = k + 1;
            order.moved(k, offset)
        })
        .collect()
}
#[cfg(test)]
mod tests {
    use super::{FDE, HEADER, MAGIC, Reader, VERSION_2, table};
    use bald_binary_read::endian::{ByteOrder, Le};
    #[test]
    fn a_function_entry_cut_short_is_an_error() {
        let mut bytes = vec![0u8; HEADER + FDE];
        Le::put_at::<u16>(&mut bytes, 0, MAGIC);
        bytes[2] = VERSION_2;
        bytes[8] = 1; // one FDE, no FREs, both at the start of the body
        bytes[24] = FDE as u8; // the empty FRE table follows the descriptor
        let parse = |bytes: &[u8]| {
            let r = Reader { bytes, big_endian: false };
            table::<FDE>(&r, 0).map(|(table, _)| table.fdes.len())
        };
        assert_eq!(parse(&bytes), Ok(1));
        // Everything the parse reads is there, but not the entry's padding.
        assert!(parse(&bytes[..HEADER + 17]).is_err());
    }
}
