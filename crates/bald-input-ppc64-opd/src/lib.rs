//! Prepare a big-endian ppc64 ELFv1 object for the ELFv2-shaped link.
//!
//! In ELFv1 a function's symbol names its *descriptor* — three words in
//! `.opd`: the code address, the TOC pointer and an environment word — and
//! the compiler emits one per function, each described by an
//! `R_PPC64_ADDR64` against the code and an `R_PPC64_TOC`. Keeping the
//! descriptors as ordinary data gives every function pointer, `.dynsym`
//! entry, `e_entry` and `DT_INIT` its descriptor without further work, and
//! a call reads the code address out of the descriptor's relocation.
//!
//! Two things are rewritten, once, on the transcoded image, before the
//! parser sees it:
//!
//! * An `.opd` holding several descriptors is split into one input section
//!   per descriptor (sharing the bytes, each with its slice of `.rela.opd`).
//!   Otherwise a reference to any function of the object would keep every
//!   function of it alive through their shared `.opd`, and garbage
//!   collection would find nothing to collect. This is the job mold does by
//!   discarding `.opd` and synthesizing descriptors, done with sections so
//!   GC, ICF and `-r` need no special case: a descriptor lives while
//!   something names the function, and keeps its code alive. References to
//!   `.opd`'s section symbol are moved to a local function symbol at that
//!   descriptor, or to a section symbol added for it. A global function
//!   symbol would not do: another definition may replace it, and in a
//!   shared library a thunk's `b` to it would go through a PLT stub, which
//!   overwrites the TOC pointer its caller saved.
//! * `R_PPC64_TOC` names no symbol ("this module's TOC pointer"). It is
//!   pointed at `.TOC.`, which bald defines, so the descriptor's second word
//!   is an absolute reference like any other — relocated, and given a
//!   `RELATIVE` record in a position-independent output, by the same code.

use anyhow::{Context, Result};
use bald_elf_abi::{Ehdr, Rela, Shdr, Sym};
use bald_elf_crel::CrelTable;
use bald_elf_ppc64_abi::{EF_PPC64_ABI, R_PPC64_ADDR64, R_PPC64_TOC};
use bald_elf_types::{
    ET_REL, SHF_GROUP, SHF_LINK_ORDER, SHN_LORESERVE, SHN_UNDEF, SHN_XINDEX, SHT_CREL, SHT_GROUP, SHT_LLVM_ADDRSIG,
    SHT_LLVM_CALL_GRAPH_PROFILE, SHT_PROGBITS, SHT_REL, SHT_RELA, SHT_STRTAB, SHT_SYMTAB, SHT_SYMTAB_SHNDX, STB_GLOBAL,
    STT_NOTYPE, STT_SECTION,
};
use bytemuck::Pod;

fn read<T: Pod>(data: &[u8], at: usize) -> Option<T> {
    data.get(at..at.checked_add(size_of::<T>())?).map(bytemuck::pod_read_unaligned)
}

fn table<T: Pod>(data: &[u8], header: &Shdr, name: &str) -> Result<Vec<T>> {
    let (offset, size) = (header.sh_offset as usize, header.sh_size as usize);
    let bytes = data
        .get(offset..offset.saturating_add(size))
        .with_context(|| format!("{name}: a section is outside the file"))?;
    Ok(bytes.chunks_exact(size_of::<T>()).map(bytemuck::pod_read_unaligned).collect())
}

fn store<T: Pod>(data: &mut [u8], at: usize, items: &[T]) {
    for (i, item) in items.iter().enumerate() {
        let at = at + i * size_of::<T>();
        data[at..at + size_of::<T>()].copy_from_slice(bytemuck::bytes_of(item));
    }
}

/// A mutable image whose rewrite may extend the initialized prefix.
/// Expose each new range only when appending to it. The arena can then
/// reclaim the unused portion of the growth bound without faulting it in.
pub trait Image {
    fn prefix(&mut self, len: usize) -> Option<&mut [u8]>;
}
impl Image for [u8] {
    fn prefix(&mut self, len: usize) -> Option<&mut [u8]> {
        self.get_mut(..len)
    }
}
impl Image for bald_input_storage::ArenaBuffer<'_, '_> {
    fn prefix(&mut self, len: usize) -> Option<&mut [u8]> {
        self.prefix(len)
    }
}

/// Append `bytes` 8-byte aligned after the image's first `len` bytes, in
/// the room `growth_bound` reserved; returns where they start.
fn append(image: &mut (impl Image + ?Sized), len: &mut usize, bytes: &[u8]) -> Result<usize> {
    let at = len.next_multiple_of(8);
    let end = at + bytes.len();
    let out = image.prefix(end).context("ppc64 .opd rewrite outgrew its reserved room")?;
    out[*len..at].fill(0);
    out[at..end].copy_from_slice(bytes);
    *len = end;
    Ok(at)
}

/// Move a section's bytes, plus `suffix`, to the end of the image.
fn extend_section(image: &mut (impl Image + ?Sized), len: &mut usize, header: &mut Shdr, suffix: &[u8]) -> Result<()> {
    let (offset, size) = (header.sh_offset as usize, header.sh_size as usize);
    let mut bytes = image
        .prefix(*len)
        .context("truncated PPC64 image")?
        .get(offset..offset.checked_add(size).context("ppc64 .opd rewrite: a section is outside the file")?)
        .context("ppc64 .opd rewrite: a section is outside the file")?
        .to_vec();
    bytes.extend_from_slice(suffix);
    header.sh_offset = append(image, len, &bytes)? as u64;
    header.sh_size = bytes.len() as u64;
    Ok(())
}

/// How many bytes `prepare` may append to this object, from its (already
/// little-endian) section headers and the raw file, whose strings read the
/// same in either byte order. The transcoded image is allocated this much
/// larger so the rewrite happens in place; the unused room is handed back.
pub fn growth_bound(headers: &[Shdr], shstrndx: usize, data: &[u8]) -> usize {
    let names = headers
        .get(shstrndx)
        .and_then(|h| {
            let at = usize::try_from(h.sh_offset).ok()?;
            data.get(at..at.checked_add(usize::try_from(h.sh_size).ok()?)?)
        })
        .unwrap_or_default();
    // Sizes are untrusted until the parser checks them; none can usefully
    // exceed the file.
    let size = |h: &Shdr| usize::try_from(h.sh_size).map_or(data.len(), |s| s.min(data.len()));
    let (mut tables, mut descriptors) = (0usize, 0usize);
    for h in headers {
        match h.sh_type {
            // Rewritten copies of the symbol table, its strings and its
            // extended indices, each one entry longer and 8-aligned.
            SHT_SYMTAB | SHT_STRTAB | SHT_SYMTAB_SHNDX => tables += 3 * size(h) + 8 + 24,
            SHT_PROGBITS if c_str(names, h.sh_name as usize) == b".opd" => {
                // A compact array may need a new, aligned copy with a final environment word.
                tables += size(h) + 16;
                descriptors += size(h) / 8;
                // A section symbol each.
                tables += size(h) / 8 * size_of::<Sym>();
            }
            // A compact relocation table may be expanded.
            SHT_CREL => tables += crel(data, h).map_or(0, |t| t.count() * size_of::<Rela>() + 8),
            _ => {}
        }
    }
    // The header table moves to the end with two headers per descriptor;
    // `split` refuses to go past the reserved section indices.
    let count = (headers.len() + 2 * descriptors).min(headers.len() + usize::from(SHN_LORESERVE));
    tables + count * size_of::<Shdr>() + 8
}

fn c_str(data: &[u8], at: usize) -> &[u8] {
    let tail = data.get(at..).unwrap_or_default();
    &tail[..tail.iter().position(|&b| b == 0).unwrap_or(tail.len())]
}

/// A relocation table where it lies in the image (a trailing partial record
/// is ignored, as the parser's own reading does).
fn in_place<'a>(data: &'a [u8], header: &Shdr, name: &str) -> Result<&'a [Rela]> {
    let (offset, size) = (header.sh_offset as usize, header.sh_size as usize);
    let size = size - size % size_of::<Rela>();
    let bytes = data
        .get(offset..offset.saturating_add(size))
        .with_context(|| format!("{name}: a section is outside the file"))?;
    Ok(bytemuck::cast_slice(bytes))
}

fn crel<'a>(data: &'a [u8], header: &Shdr) -> Option<CrelTable<'a>> {
    let at = usize::try_from(header.sh_offset).ok()?;
    CrelTable::parse(data.get(at..at.checked_add(usize::try_from(header.sh_size).ok()?)?)?).ok()
}

/// Replace compact relocation tables by the RELA ones the rewrite edits: all
/// of them for an object with descriptors, else those with a symbol-less
/// `R_PPC64_TOC`. The parser diagnoses a malformed table, which stays.
fn expand_crel(
    image: &mut (impl Image + ?Sized),
    headers: &mut [Shdr],
    len: &mut usize,
    name: &str,
    descriptors: bool,
) -> Result<bool> {
    let mut expanded = false;
    for header in headers.iter_mut().filter(|h| h.sh_type == SHT_CREL) {
        let out = image.prefix(*len).context("truncated PPC64 image")?;
        let Some(table) = crel(out, header) else { continue };
        let Ok(rows) = table.decode() else { continue };
        if !descriptors && !rows.iter().any(|r| r.rtype() == R_PPC64_TOC) {
            continue;
        }
        anyhow::ensure!(
            rows.is_empty() || table.explicit().is_some(),
            "{name}: CREL relocations without addends are not supported for ppc64 .opd or TOC references"
        );
        let bytes: &[u8] = bytemuck::cast_slice(&rows);
        header.sh_offset = append(image, len, bytes)? as u64;
        header.sh_size = bytes.len() as u64;
        header.sh_type = SHT_RELA;
        header.sh_addralign = 8;
        header.sh_entsize = size_of::<Rela>() as u64;
        expanded = true;
    }
    Ok(expanded)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TocRewrite {
    Unchanged,
    Reused,
    Added,
}

struct Object {
    headers: Vec<Shdr>,
    added: Vec<Shdr>,
    syms: Vec<Sym>,
    /// The relocation tables the rewrite may change, by section index,
    /// parsed once.
    relas: Vec<(usize, Vec<Rela>)>,
    /// The other relocation tables' sections, read in the image.
    others: Vec<usize>,
    /// Section symbols to add for split descriptors. Until
    /// `add_section_symbols`, relocations name them from `ADDED_SYMBOL`.
    section_symbols: Vec<Sym>,
}

const ADDED_SYMBOL: u32 = 1 << 31;

fn with_symbol(rela: &Rela, sym: u32) -> u64 {
    (u64::from(sym) << 32) | u64::from(rela.rtype())
}

/// Rewrite a transcoded (little-endian) ELFv1 relocatable object in place;
/// see the crate documentation. Anything else is left alone. The image is
/// `out[..len]`, followed by at least `growth_bound` bytes of room; returns
/// the rewritten image's length.
pub fn prepare_for(out: &mut [u8], len: usize, name: &str, code_aliases: bool, lld: bool) -> Result<usize> {
    prepare_image(out, len, name, code_aliases, lld)
}

pub fn prepare_image(
    image: &mut (impl Image + ?Sized),
    mut len: usize,
    name: &str,
    final_link: bool,
    lld: bool,
) -> Result<usize> {
    let out = image.prefix(len).context("truncated PPC64 image")?;
    let mut ehdr: Ehdr = read(out, 0).context("truncated ELF header")?;
    if ehdr.e_type != ET_REL || ehdr.e_machine != bald_elf_types::EM_PPC64 {
        return Ok(len);
    }
    let shoff = ehdr.e_shoff as usize;
    let first: Shdr = read(out, shoff).with_context(|| format!("{name}: no section headers"))?;
    let shnum = match ehdr.e_shnum {
        0 => first.sh_size as usize,
        n => n as usize,
    };
    let mut headers: Vec<Shdr> = (0..shnum)
        .map(|i| read(out, shoff + i * 64))
        .collect::<Option<_>>()
        .with_context(|| format!("{name}: section header table is outside the file"))?;
    let shstrndx = match ehdr.e_shstrndx {
        SHN_XINDEX => first.sh_link as usize,
        n => n as usize,
    };
    let Some(symtab) = headers.iter().position(|h| h.sh_type == SHT_SYMTAB) else {
        return Ok(len);
    };
    let syms: Vec<Sym> = table(out, &headers[symtab], name)?;
    let original_symbols = syms.len();
    // `.TOC.` is named in, and appended to, the symbol table's strings.
    headers
        .get(headers[symtab].sh_link as usize)
        .and_then(|h| {
            let offset = usize::try_from(h.sh_offset).ok()?;
            out[..len].get(offset..offset.checked_add(usize::try_from(h.sh_size).ok()?)?)
        })
        .with_context(|| format!("{name}: bad symbol-table string-table link"))?;
    let names = headers[shstrndx.min(headers.len() - 1)].sh_offset as usize;
    // GNU infers ELFv1 from .opd. LLD keeps an ABI-zero object's .opd as
    // ordinary data and links it as ELFv2, so every call lands in a
    // descriptor; LLD mode marks the object ELFv1, which it then refuses
    // as LLD refuses declared ELFv1. A relocatable output stays as LLD has it.
    if ehdr.e_flags & EF_PPC64_ABI == 0
        && (!lld || final_link)
        && headers.iter().any(|h| h.sh_size != 0 && c_str(out, names.saturating_add(h.sh_name as usize)) == b".opd")
    {
        ehdr.e_flags |= 1;
        out[..size_of::<Ehdr>()].copy_from_slice(bytemuck::bytes_of(&ehdr));
    }
    let descriptors = !lld;
    let opds: Vec<usize> = (1..headers.len())
        .filter(|&i| {
            let h = &headers[i];
            descriptors
                && ehdr.e_flags & EF_PPC64_ABI != 2
                && h.sh_type == SHT_PROGBITS
                && h.sh_flags & SHF_GROUP == 0
                && c_str(out, names.saturating_add(h.sh_name as usize)) == b".opd"
        })
        .collect();
    let expanded = expand_crel(image, &mut headers, &mut len, name, !opds.is_empty())?;
    let out = image.prefix(len).context("truncated PPC64 image")?;
    // Only a table the rewrite may change is parsed (and written back): one
    // that `.opd`'s descriptors own, or that names an `.opd` by its section
    // symbol, or has a symbol-less `R_PPC64_TOC`. Every other one — nearly
    // all of an object's relocations — is only read, where it lies.
    let opd_section_symbol: Vec<bool> =
        syms.iter().map(|s| s.st_info & 0xf == STT_SECTION && opds.contains(&usize::from(s.st_shndx))).collect();
    let (mut relas, mut others) = (Vec::new(), Vec::new());
    for (i, h) in headers.iter().enumerate() {
        if h.sh_type != SHT_RELA {
            continue;
        }
        let list = in_place(out, h, name)?;
        let changes = opds.contains(&(h.sh_info as usize))
            || list.iter().any(|r| {
                (r.rtype() == R_PPC64_TOC) || opd_section_symbol.get(r.sym() as usize).copied().unwrap_or(false)
            });
        if changes {
            relas.push((i, list.to_vec()));
        } else {
            others.push(i);
        }
    }
    let mut object = Object { syms, relas, others, added: Vec::new(), section_symbols: Vec::new(), headers };
    // Extended symbol section indices would need their own table rewritten;
    // such an object keeps its `.opd` whole, which is only coarser.
    let xindex = object.headers.iter().any(|h| h.sh_type == SHT_SYMTAB_SHNDX);
    let aliases = final_link && object.dot_entries(image, symtab, &opds, &mut len)?;
    let padded = final_link && object.pad_compact_opds(image, &opds, &mut len)?;
    let out = image.prefix(len).context("truncated PPC64 image")?;
    let mut split = false;
    if !xindex {
        for &opd in &opds {
            split |= object.split(out, opd, symtab, name)?;
        }
    }
    let sectioned = object.add_section_symbols(out, symtab, name)?;
    let toc = object.point_toc_at_symbol(out, symtab);
    if !split && !padded && toc == TocRewrite::Unchanged && !aliases && !expanded {
        return Ok(len);
    }
    for (section, list) in &object.relas {
        // Split tables keep their bytes where they were; their headers
        // slice them.
        store(out, object.headers[*section].sh_offset as usize, list);
    }
    if toc == TocRewrite::Added || aliases || sectioned {
        let strtab = object.headers[symtab].sh_link as usize;
        if toc == TocRewrite::Added {
            extend_section(image, &mut len, &mut object.headers[strtab], b".TOC.\0")?;
        }
        let bytes: &[u8] = bytemuck::cast_slice(&object.syms);
        let at = append(image, &mut len, bytes)?;
        object.headers[symtab].sh_offset = at as u64;
        object.headers[symtab].sh_size = bytes.len() as u64;
        // An extended-index table has a word per symbol: one more.
        if let Some(shndx) =
            object.headers.iter().position(|h| h.sh_type == SHT_SYMTAB_SHNDX && h.sh_link as usize == symtab)
        {
            let extra = vec![0; 4 * (object.syms.len() - original_symbols)];
            extend_section(image, &mut len, &mut object.headers[shndx], &extra)?;
        }
    } else {
        store(out, object.headers[symtab].sh_offset as usize, &object.syms);
    }
    let mut headers = object.headers;
    headers.extend(object.added);
    if ehdr.e_shnum == 0 {
        headers[0].sh_size = headers.len() as u64;
    }
    let at = append(image, &mut len, bytemuck::cast_slice(&headers))?;
    ehdr.e_shoff = at as u64;
    if ehdr.e_shnum != 0 {
        ehdr.e_shnum = headers.len() as u16;
    }
    image.prefix(size_of::<Ehdr>()).context("truncated ELF header")?.copy_from_slice(bytemuck::bytes_of(&ehdr));
    Ok(len)
}

impl Object {
    /// Compact descriptors overlap their unused environment word with the
    /// next code address. Indirect calls still load that word into r11. In a
    /// final link the last load must be readable even at a segment boundary.
    /// Extend before splitting so interior descriptor offsets stay unchanged.
    fn pad_compact_opds(&mut self, image: &mut (impl Image + ?Sized), opds: &[usize], len: &mut usize) -> Result<bool> {
        let mut padded = false;
        for (index, &opd) in opds.iter().enumerate() {
            let header = &self.headers[opd];
            let size = header.sh_size;
            // Normalization can revisit an already split array. Adjacent
            // slices still share the same backing bytes and overlap word.
            if opds
                .get(index + 1)
                .is_some_and(|&next| header.sh_offset.checked_add(size) == Some(self.headers[next].sh_offset))
            {
                continue;
            }
            if size < 16 || !size.is_multiple_of(8) {
                continue;
            }
            let compact = self.relas.iter().any(|(section, relas)| {
                self.headers[*section].sh_info as usize == opd
                    && relas.iter().any(|r| r.r_offset == size - 16 && r.rtype() == R_PPC64_ADDR64)
                    && relas.iter().any(|r| r.r_offset == size - 8 && r.rtype() == R_PPC64_TOC)
            });
            if compact {
                extend_section(image, len, &mut self.headers[opd], &[0; 8])?;
                padded = true;
            }
        }
        Ok(padded)
    }

    /// Old ELFv1 callers name the descriptor's code entry with a leading dot.
    /// Preserve the descriptor binding for cross-object calls, but keep these
    /// implementation aliases hidden: only the descriptor is a public ABI symbol.
    /// Explicit code entries retain their original visibility.
    fn dot_entries(
        &mut self,
        image: &mut (impl Image + ?Sized),
        symtab: usize,
        opds: &[usize],
        len: &mut usize,
    ) -> Result<bool> {
        if opds.is_empty() {
            return Ok(false);
        }
        let out = image.prefix(*len).context("truncated PPC64 image")?;
        let strings = self.headers[symtab].sh_link as usize;
        let base = self.headers[strings].sh_offset as usize;
        let existing: std::collections::HashSet<&[u8]> = self
            .syms
            .iter()
            .filter(|s| s.st_shndx != SHN_UNDEF)
            .map(|s| c_str(out, base.saturating_add(s.st_name as usize)))
            .collect();
        let headers = &self.headers;
        let entries: std::collections::HashMap<_, _> = self
            .relas
            .iter()
            .flat_map(|(i, rs)| {
                rs.iter().filter(|r| r.rtype() == R_PPC64_ADDR64).map(move |r| ((headers[*i].sh_info, r.r_offset), r))
            })
            .collect();
        let mut suffix = Vec::new();
        let mut aliases = Vec::new();
        for symbol in &self.syms {
            if symbol.st_info >> 4 == 0 || !opds.contains(&usize::from(symbol.st_shndx)) {
                continue;
            }
            let name = c_str(out, base.saturating_add(symbol.st_name as usize));
            if name.is_empty() || name[0] == b'.' {
                continue;
            }
            let mut dot = vec![b'.'];
            dot.extend_from_slice(name);
            if existing.contains(dot.as_slice()) {
                continue;
            }
            let entry = entries.get(&(u32::from(symbol.st_shndx), symbol.st_value)).copied();
            let Some(entry) = entry else {
                continue;
            };
            let Some(code) = self.syms.get(entry.sym() as usize) else {
                continue;
            };
            if code.st_shndx == SHN_UNDEF {
                continue;
            }
            let mut alias = *code;
            alias.st_name = (self.headers[strings].sh_size as usize + suffix.len()) as u32;
            alias.st_value = code.st_value.wrapping_add(entry.r_addend as u64);
            alias.st_info = (symbol.st_info & 0xf0) | bald_elf_types::STT_FUNC;
            alias.st_size = 0;
            alias.st_other = (symbol.st_other & !3) | 2; // STV_HIDDEN: never export a synthetic code entry.
            aliases.push(alias);
            suffix.extend_from_slice(&dot);
            suffix.push(0);
        }
        if aliases.is_empty() {
            return Ok(false);
        }
        extend_section(image, len, &mut self.headers[strings], &suffix)?;
        self.syms.extend(aliases);
        Ok(true)
    }

    fn descriptor_group(&self, list: &[Rela], start: u64) -> Option<u32> {
        let rela = list.iter().find(|rela| rela.r_offset == start && rela.rtype() == R_PPC64_ADDR64)?;
        let section = u32::from(self.syms.get(rela.sym() as usize)?.st_shndx);
        (self.headers.get(section as usize)?.sh_flags & SHF_GROUP != 0).then_some(section)
    }

    fn is_section_symbol_of(&self, sym: usize, section: usize) -> bool {
        self.syms.get(sym).is_some_and(|s| s.st_info & 0xf == STT_SECTION && usize::from(s.st_shndx) == section)
    }

    /// Split `.opd` section `opd` into one section per descriptor, when its
    /// relocations and symbols say unambiguously where each starts.
    fn split(&mut self, out: &[u8], opd: usize, symtab: usize, name: &str) -> Result<bool> {
        let mut owners = self
            .relas
            .iter()
            .enumerate()
            .filter(|(_, (section, _))| self.headers[*section].sh_info as usize == opd)
            .map(|(i, _)| i);
        let (Some(own), None) = (owners.next(), owners.next()) else {
            return Ok(false);
        };
        let size = self.headers[opd].sh_size;
        let rela_section = self.relas[own].0;
        self.relas[own].1.sort_by_key(|r| r.r_offset);
        let list = &self.relas[own].1;
        // A descriptor starts at each code-address relocation.
        let mut starts: Vec<u64> = list.iter().filter(|r| r.rtype() == R_PPC64_ADDR64).map(|r| r.r_offset).collect();
        starts.dedup();
        if starts.len() == 1
            && starts[0] == 0
            && let Some(code) = self.descriptor_group(list, 0)
        {
            self.headers[opd].sh_flags |= SHF_LINK_ORDER;
            self.headers[opd].sh_link = code;
            return Ok(true);
        }
        if starts.len() < 2 || starts[0] != 0 || starts.iter().any(|&s| s % 8 != 0 || s >= size) {
            return Ok(false);
        }
        let entry_of = |offset: u64| starts.partition_point(|&s| s <= offset) - 1;
        let end_of = |entry: usize| starts.get(entry + 1).copied().unwrap_or(size);
        // Every symbol in `.opd` must name a descriptor; the first one at
        // each start, if local, stands for it when a section-symbol reference
        // moves.
        let mut named: Vec<Option<u32>> = vec![None; starts.len()];
        for (i, sym) in self.syms.iter().enumerate() {
            if usize::from(sym.st_shndx) != opd || sym.st_info & 0xf == STT_SECTION {
                continue;
            }
            if starts.binary_search(&{ sym.st_value }).is_err() {
                return Ok(false);
            }
            named[entry_of(sym.st_value)].get_or_insert(i as u32);
        }
        let first_global = self.headers[symtab].sh_info;
        // `add_section_symbols` renumbers no other kind of symbol reference.
        let renumbers = first_global as usize <= self.syms.len()
            && !(self.headers.iter())
                .any(|h| matches!(h.sh_type, SHT_REL | SHT_CREL | SHT_LLVM_ADDRSIG | SHT_LLVM_CALL_GRAPH_PROFILE));
        let others = self.others.iter().map(|&i| in_place(out, &self.headers[i], name)).collect::<Result<Vec<_>>>()?;
        let lists = self.relas.iter().filter(|(section, _)| *section != rela_section).map(|(_, list)| &list[..]);
        for list in lists.chain(others) {
            for rela in list {
                let sym = rela.sym() as usize;
                let Some(symbol) = self.syms.get(sym) else {
                    continue;
                };
                if usize::from(symbol.st_shndx) != opd {
                    continue;
                }
                if self.is_section_symbol_of(sym, opd) {
                    // A PC-relative field's addend also holds the distance
                    // from its anchor (`f-1b@ha`), so it does not say which
                    // descriptor it names: keep `.opd` whole, and the
                    // reference to it, rather than guess. A branch's addend
                    // is its target (GCC calls a static function as `.opd+N`).
                    if pc_relative(rela.rtype()) && !branch(rela.rtype()) {
                        return Ok(false);
                    }
                    let at = rela.r_addend;
                    if at < 0 || at as u64 >= size {
                        return Ok(false);
                    }
                    let entry = entry_of(at as u64);
                    let Some(named) = named[entry].or((entry == 0).then_some(0)) else {
                        return Ok(false);
                    };
                    if named >= first_global && !renumbers {
                        return Ok(false);
                    }
                } else {
                    // A reference past its descriptor would cross sections.
                    let at = symbol.st_value.wrapping_add(rela.r_addend as u64);
                    if at < symbol.st_value || at >= end_of(entry_of(symbol.st_value)) {
                        return Ok(false);
                    }
                }
            }
        }
        let base = self.headers.len() + self.added.len();
        if base + 2 * starts.len() >= usize::from(SHN_LORESERVE) {
            return Ok(false);
        }
        // Descriptor `e` (from 1) becomes section `base + 2(e - 1)`, its
        // relocations the section after it.
        let index = |entry: usize| base + 2 * (entry - 1);
        let bound = |offset: u64| list.partition_point(|r| r.r_offset < offset);
        let slices: Vec<(usize, usize)> = (0..starts.len()).map(|e| (bound(starts[e]), bound(end_of(e)))).collect();
        for e in 1..starts.len() {
            let mut section = self.headers[opd];
            if let Some(code) = self.descriptor_group(&list[slices[e].0..slices[e].1], starts[e]) {
                section.sh_flags |= SHF_LINK_ORDER;
                section.sh_link = code;
            }
            section.sh_offset += starts[e];
            section.sh_size = end_of(e) - starts[e];
            let mut relocations = self.headers[rela_section];
            relocations.sh_offset += 24 * slices[e].0 as u64;
            relocations.sh_size = 24 * (slices[e].1 - slices[e].0) as u64;
            relocations.sh_info = index(e) as u32;
            self.added.push(section);
            self.added.push(relocations);
        }
        let first_group = self.descriptor_group(&list[..slices[0].1], 0);
        let list = &mut self.relas[own].1;
        for (e, &(lo, hi)) in slices.iter().enumerate().skip(1) {
            for rela in &mut list[lo..hi] {
                rela.r_offset -= starts[e];
            }
        }
        self.headers[opd].sh_size = starts[1];
        if let Some(code) = first_group {
            self.headers[opd].sh_flags |= SHF_LINK_ORDER;
            self.headers[opd].sh_link = code;
        }
        self.headers[rela_section].sh_size = 24 * slices[0].1 as u64;
        for sym in &mut self.syms {
            if usize::from(sym.st_shndx) != opd || sym.st_info & 0xf == STT_SECTION {
                continue;
            }
            let e = entry_of(sym.st_value);
            if e > 0 {
                sym.st_shndx = index(e) as u16;
                sym.st_value -= starts[e];
            }
        }
        let mut local: Vec<Option<u32>> = named.iter().map(|sym| sym.filter(|&sym| sym < first_global)).collect();
        let added = &mut self.section_symbols;
        let mut symbol_for = |entry: usize| {
            *local[entry].get_or_insert_with(|| {
                added.push(Sym {
                    st_name: 0,
                    st_info: STT_SECTION,
                    st_other: 0,
                    st_shndx: index(entry) as u16,
                    st_value: 0,
                    st_size: 0,
                });
                ADDED_SYMBOL + (added.len() - 1) as u32
            })
        };
        let section_symbols: Vec<bool> = (self.syms.iter())
            .map(|sym| sym.st_info & 0xf == STT_SECTION && usize::from(sym.st_shndx) == opd)
            .collect();
        for (section, list) in &mut self.relas {
            if *section == rela_section {
                continue;
            }
            for rela in list {
                if !section_symbols.get(rela.sym() as usize).copied().unwrap_or(false) {
                    continue;
                }
                let e = entry_of(rela.r_addend as u64);
                if e > 0 {
                    rela.r_info = with_symbol(rela, symbol_for(e));
                    rela.r_addend -= starts[e] as i64;
                }
            }
        }
        Ok(true)
    }

    /// Put the section symbols `split` asked for after the local symbols, and
    /// renumber what names a later one.
    fn add_section_symbols(&mut self, out: &mut [u8], symtab: usize, name: &str) -> Result<bool> {
        if self.section_symbols.is_empty() {
            return Ok(false);
        }
        let first = self.headers[symtab].sh_info;
        let count = self.section_symbols.len() as u32;
        let moved = |sym: u32| match sym {
            ADDED_SYMBOL.. => first + (sym - ADDED_SYMBOL),
            _ if sym >= first => sym + count,
            _ => sym,
        };
        for &section in &self.others {
            let mut list = in_place(out, &self.headers[section], name)?.to_vec();
            for rela in &mut list {
                rela.r_info = with_symbol(rela, moved(rela.sym()));
            }
            store(out, self.headers[section].sh_offset as usize, &list);
        }
        for rela in self.relas.iter_mut().flat_map(|(_, list)| list) {
            rela.r_info = with_symbol(rela, moved(rela.sym()));
        }
        for header in &mut self.headers {
            if header.sh_type == SHT_GROUP && header.sh_link as usize == symtab {
                header.sh_info = moved(header.sh_info);
            }
        }
        self.headers[symtab].sh_info += count;
        self.syms.splice(first as usize..first as usize, self.section_symbols.drain(..));
        Ok(true)
    }

    /// Point every symbol-less `R_PPC64_TOC` at `.TOC.`, adding an undefined
    /// global of that name (the symbol table's last) if the object has none.
    fn point_toc_at_symbol(&mut self, data: &[u8], symtab: usize) -> TocRewrite {
        let uses = |list: &Vec<Rela>| list.iter().any(|r| r.rtype() == R_PPC64_TOC);
        if !self.relas.iter().any(|(_, list)| uses(list)) {
            return TocRewrite::Unchanged;
        }
        let strtab = &self.headers[self.headers[symtab].sh_link as usize];
        let first_global = self.headers[symtab].sh_info as usize;
        let existing = self
            .syms
            .iter()
            .enumerate()
            .skip(first_global)
            .find(|(_, s)| c_str(data, (strtab.sh_offset as usize).saturating_add(s.st_name as usize)) == b".TOC.");
        let (index, rewrite) = match existing {
            Some((index, _)) => (index, TocRewrite::Reused),
            None => {
                self.syms.push(Sym {
                    st_name: strtab.sh_size as u32,
                    st_info: (STB_GLOBAL << 4) | STT_NOTYPE,
                    st_other: 0,
                    st_shndx: SHN_UNDEF,
                    st_value: 0,
                    st_size: 0,
                });
                (self.syms.len() - 1, TocRewrite::Added)
            }
        };
        for (_, list) in &mut self.relas {
            for rela in list {
                if rela.rtype() == R_PPC64_TOC {
                    rela.r_info = ((index as u64) << 32) | u64::from(R_PPC64_TOC);
                }
            }
        }
        rewrite
    }
}

/// A PC-relative relocation type: REL24, REL14 (and its hinted forms),
/// REL32, REL64, the REL24 NOTOC forms, PCREL34/28, and the REL16 family.
fn pc_relative(rtype: u32) -> bool {
    matches!(rtype, 10..=13 | 26 | 44 | 116 | 124 | 132 | 145 | 240..=246 | 249..=252)
}

/// A branch: REL24, REL14 and its hinted forms, REL24_NOTOC and REL24_P9NOTOC.
fn branch(rtype: u32) -> bool {
    matches!(rtype, 10..=13 | 116 | 124)
}

/// Native-endian PPC64 inputs also need TOC references normalized before
/// summaries and parsing agree on their symbol tables. Other targets take
/// only this fixed-header check; PPC64 scans its relocation tables in place.
pub fn needs_toc_normalization(data: &[u8]) -> bool {
    use bald_elf_types::{ELF_MAGIC, ELFCLASS64, ELFDATA2LSB, EM_PPC64};
    if data.len() < 64 || data[..4] != ELF_MAGIC || data[4] != ELFCLASS64 || data[5] != ELFDATA2LSB {
        return false;
    }
    let Some(ehdr) = read::<Ehdr>(data, 0) else {
        return false;
    };
    if ehdr.e_machine != EM_PPC64 || ehdr.e_type != ET_REL {
        return false;
    }
    let Some(first) = read::<Shdr>(data, ehdr.e_shoff as usize) else {
        return false;
    };
    let count = if ehdr.e_shnum == 0 { first.sh_size as usize } else { ehdr.e_shnum as usize };
    if count > data.len() / 64 {
        return false;
    }
    for index in 0..count {
        let Some(header) = read::<Shdr>(data, (ehdr.e_shoff as usize).saturating_add(index * 64)) else {
            return false;
        };
        if header.sh_type == SHT_CREL
            && crel(data, &header)
                .and_then(|table| table.decode().ok())
                .is_some_and(|rows| rows.iter().any(|r| r.rtype() == R_PPC64_TOC))
        {
            return true;
        }
        if header.sh_type == SHT_RELA {
            let at = header.sh_offset as usize;
            if let Some(bytes) = data.get(at..at.saturating_add(header.sh_size as usize))
                && bytes
                    .as_chunks::<{ size_of::<Rela>() }>()
                    .0
                    .iter()
                    .any(|bytes| bytemuck::pod_read_unaligned::<Rela>(bytes).rtype() == R_PPC64_TOC)
            {
                return true;
            }
        }
    }
    false
}

/// Normalize the native-endian input selected by `needs_toc_normalization`.
pub fn normalize_native<'link>(
    storage: &'link bald_input_storage::LinkStorage,
    name: &str,
    data: &[u8],
) -> Result<&'link [u8]> {
    let ehdr: Ehdr = read(data, 0).context("truncated PPC64 ELF header")?;
    let first: Shdr = read(data, ehdr.e_shoff as usize).context("missing PPC64 section header")?;
    let count = if ehdr.e_shnum == 0 { first.sh_size as usize } else { ehdr.e_shnum as usize };
    let headers: Vec<Shdr> = (0..count)
        .map(|i| read(data, (ehdr.e_shoff as usize).saturating_add(i * 64)))
        .collect::<Option<_>>()
        .context("truncated PPC64 section headers")?;
    let names = if ehdr.e_shstrndx == SHN_XINDEX { first.sh_link as usize } else { ehdr.e_shstrndx as usize };
    anyhow::ensure!(names < headers.len(), "{name}: invalid PPC64 section string table");
    for header in &headers {
        if matches!(header.sh_type, SHT_RELA | SHT_SYMTAB | SHT_STRTAB | SHT_SYMTAB_SHNDX) {
            let at = usize::try_from(header.sh_offset)?;
            let size = usize::try_from(header.sh_size)?;
            anyhow::ensure!(
                at.checked_add(size).is_some_and(|end| end <= data.len()),
                "{name}: PPC64 table outside the file"
            );
            if matches!(header.sh_type, SHT_RELA | SHT_SYMTAB) {
                anyhow::ensure!(at.is_multiple_of(8) && size.is_multiple_of(24), "{name}: misaligned PPC64 table");
            }
            anyhow::ensure!((header.sh_link as usize) < headers.len(), "{name}: invalid PPC64 table link");
        }
    }
    let room = growth_bound(&headers, names, data);
    let mut out = vec![0; data.len().checked_add(room).context("PPC64 normalization size overflow")?];
    out[..data.len()].copy_from_slice(data);
    let len = prepare_for(&mut out, data.len(), name, !storage.relocatable_output(), storage.lld_input_validation())?;
    out.truncate(len);
    Ok(storage.retain(out).as_slice())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rela(offset: u64, sym: u64, rtype: u32, addend: i64) -> Rela {
        Rela { r_offset: offset, r_info: (sym << 32) | u64::from(rtype), r_addend: addend }
    }

    fn sym(name: u32, info: u8, shndx: u16, value: u64) -> Sym {
        Sym { st_name: name, st_info: info, st_other: 0, st_shndx: shndx, st_value: value, st_size: 0 }
    }

    fn header(name: u32, sh_type: u32, flags: u64, at: (usize, usize), link: u32, info: u32) -> Shdr {
        Shdr {
            sh_name: name,
            sh_type,
            sh_flags: flags,
            sh_addr: 0,
            sh_offset: at.0 as u64,
            sh_size: at.1 as u64,
            sh_link: link,
            sh_info: info,
            sh_addralign: 8,
            sh_entsize: 0,
        }
    }

    #[test]
    fn toc_rewrite_distinguishes_absent_added_and_reused() {
        let data = b"\0.TOC.\0";
        let mut obj = Object {
            headers: vec![header(0, SHT_SYMTAB, 0, (0, 0), 1, 1), header(0, SHT_STRTAB, 0, (0, 1), 0, 0)],
            syms: vec![sym(0, 0, 0, 0)],
            added: vec![],
            relas: vec![],
            others: vec![],
            section_symbols: vec![],
        };
        assert_eq!(obj.point_toc_at_symbol(data, 0), TocRewrite::Unchanged);
        obj.relas.push((0, vec![rela(0, 0, R_PPC64_TOC, 0)]));
        assert_eq!(obj.point_toc_at_symbol(data, 0), TocRewrite::Added);
        assert_eq!(obj.relas[0].1[0].sym(), 1);
        obj.headers[1].sh_size = data.len() as u64;
        obj.relas[0].1[0] = rela(0, 0, R_PPC64_TOC, 0);
        assert_eq!(obj.point_toc_at_symbol(data, 0), TocRewrite::Reused);
        assert_eq!(obj.relas[0].1[0].sym(), 1);
        assert_eq!(obj.syms.len(), 2);
    }

    #[test]
    fn an_out_of_file_section_is_an_error_when_moved() {
        let mut out = [0u8; 64];
        let mut len = 32;
        let mut header = header(0, SHT_SYMTAB_SHNDX, 0, (0, 0), 0, 0);
        header.sh_offset = 0xffff_ffff_0000_0000;
        assert!(extend_section(&mut out[..], &mut len, &mut header, &[0; 4]).is_err());
        header.sh_offset = u64::MAX;
        header.sh_size = 2;
        assert!(extend_section(&mut out[..], &mut len, &mut header, &[0; 4]).is_err());
    }
}
