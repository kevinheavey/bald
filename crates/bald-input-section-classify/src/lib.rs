//! Classify an object's sections using their recorded name lengths. Large
//! objects are processed in parallel chunks, with placement hints and
//! object-wide flags combined in section order.

use anyhow::Result;
use bald_elf_abi::Shdr;
use bald_elf_types::{SHF_ALLOC, SHF_LINK_ORDER, SHF_MERGE, SHT_CREL, SHT_GROUP, SHT_LLVM_ADDRSIG, SHT_NULL};
use bald_elf_types::{SHT_RELA, SHT_STRTAB, SHT_SYMTAB};
use bald_error::implementation::message as msg;
use bald_input_name::c_str;
use bald_input_policy::SectionHinter;
use bald_input_relocations::RelaTables;
use bald_input_relocations::lazy::LazyRelocations;
use bald_input_storage::LinkStorage;
use bald_input_types::SectionNameLength;
use bald_section_class::SectionClass;
use bald_section_class::features::NameFlags;
use rayon::iter::{IndexedParallelIterator, ParallelIterator};

/// Objects with at least this many sections are classified in chunks.
const PARALLEL_SECTIONS: usize = 8192;

fn threads() -> usize {
    rayon::current_num_threads()
}

fn chunk_len(sections: usize) -> Option<usize> {
    let threads = threads();
    (sections >= PARALLEL_SECTIONS && threads > 1).then(|| sections.div_ceil(threads * 4).max(1024))
}

/// Section types whose names are read only on demand, so their length is
/// not measured.
pub fn section_name_is_lazy(sh_type: u32) -> bool {
    matches!(sh_type, SHT_NULL | SHT_SYMTAB | SHT_STRTAB | SHT_RELA | SHT_CREL | SHT_GROUP | SHT_LLVM_ADDRSIG)
}

/// The exact table used by the parser's header walk. The measured lengths
/// are only available with those headers and that string table.
#[derive(Clone, Copy, Default)]
pub struct MeasuredNames<'a> {
    sections: &'a [Shdr],
    shstrtab: &'a [u8],
    lengths: &'a [SectionNameLength],
}

impl<'a> MeasuredNames<'a> {
    pub fn lengths(self) -> &'a [SectionNameLength] {
        self.lengths
    }
}

pub struct NameScan<'a> {
    sections: &'a [Shdr],
    shstrtab: &'a [u8],
    lengths: &'a mut [SectionNameLength],
    next: usize,
}

impl<'a> NameScan<'a> {
    pub fn new(sections: &'a [Shdr], shstrtab: &'a [u8], lengths: &'a mut [SectionNameLength]) -> Result<Self> {
        anyhow::ensure!(sections.len() == lengths.len(), "section name table has the wrong length");
        Ok(Self { sections, shstrtab, lengths, next: 0 })
    }

    /// Measure alongside the parser's existing validation and feature scan.
    #[inline(always)]
    pub fn measure_next(&mut self) -> Result<()> {
        let (Some(shdr), Some(slot)) = (self.sections.get(self.next), self.lengths.get_mut(self.next)) else {
            anyhow::bail!("too many section name measurements");
        };
        *slot = if section_name_is_lazy(shdr.sh_type) {
            SectionNameLength::LAZY
        } else {
            let length = c_str(self.shstrtab, shdr.sh_name).len();
            anyhow::ensure!(length < u32::MAX as usize, "section name is too long");
            SectionNameLength::from_validated_length(length)
        };
        self.next += 1;
        Ok(())
    }

    pub fn finish(self) -> Result<MeasuredNames<'a>> {
        anyhow::ensure!(self.next == self.sections.len(), "incomplete section name scan");
        Ok(MeasuredNames { sections: self.sections, shstrtab: self.shstrtab, lengths: self.lengths })
    }
}

/// What classification needs to know about the object.
#[derive(Clone, Copy)]
struct Inputs<'a> {
    name: &'a str,
    names: MeasuredNames<'a>,
    e_machine: u16,
    lld: bool,
    gc_names: bool,
    hinter: Option<&'a (bool, SectionHinter)>,
    relas: RelaTables<'a>,
    lazy_relas: &'a [LazyRelocations<'a>],
}

/// The object-wide facts classification gathers.
#[derive(Default)]
pub struct Summary {
    /// Name facts to OR into the object's flags.
    pub name_flags: NameFlags,
    pub may_have_link_order: bool,
    pub unknown_alloc_type: bool,
    /// Some non-allocated section has relocations.
    pub nonalloc_relocations: bool,
    link_order_sections: Vec<u32>,
    pub copied_bytes: u64,
    pub merge_bytes: u64,
}

/// The parts of an object that decide its classification.
#[derive(Clone, Copy)]
pub struct Object<'a> {
    pub name: &'a str,
    pub names: MeasuredNames<'a>,
    pub e_machine: u16,
    pub lld: bool,
    /// Some section may hold strings of STABS records.
    pub has_rewrites: bool,
    pub relas: RelaTables<'a>,
    pub lazy_relas: &'a [LazyRelocations<'a>],
}

/// Each section's class and, with a hinter in the storage, its placement hint.
pub struct Classified<'link> {
    pub classes: &'link [SectionClass],
    pub hints: &'link [u32],
    pub link_order_sections: &'link [u32],
    pub summary: Summary,
}

/// Classify every section of an object under the storage's policies.
#[inline(always)]
pub fn classify_object<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    object: Object<'_>,
) -> Result<Classified<'link>> {
    let count = object.names.sections.len();
    let classes = storage.slice(count, SectionClass::default());
    let hinter = storage.section_hinter();
    let hints: &mut [u32] = if hinter.is_some() { storage.slice(count, 0u32) } else { &mut [] };
    let Object { name, names, e_machine, lld, has_rewrites, relas, lazy_relas } = object;
    let gc_names = storage.gc_names_enabled();
    let inputs = Inputs { name, names, e_machine, lld, gc_names, hinter, relas, lazy_relas };
    let mut summary = classify(par, inputs, classes, hints)?;
    if has_rewrites {
        let strings = SectionClass::mark_stabstr(classes, names.sections, names.shstrtab);
        summary.copied_bytes = summary.copied_bytes.saturating_add(strings);
    }
    let link_order_sections = storage.copy_slice(&summary.link_order_sections);
    Ok(Classified { classes, hints, link_order_sections, summary })
}

/// Classify every section into `classes` and, with a hinter, its placement
/// hint into `hints` (empty otherwise). The first invalid section in order
/// is the error.
fn classify(
    par: &bald_par::Par,
    inputs: Inputs<'_>,
    classes: &mut [SectionClass],
    hints: &mut [u32],
) -> Result<Summary> {
    let count = inputs.names.sections.len();
    anyhow::ensure!(count == classes.len(), "section classification has the wrong length");
    anyhow::ensure!(
        hints.len() == if inputs.hinter.is_some() { count } else { 0 },
        "section hints have the wrong length"
    );
    match chunk_len(classes.len()) {
        None => classify_range(inputs, 0, classes, hints),
        Some(per) => classify_chunks(par, inputs, per, classes, hints),
    }
}

/// Without a hinter there is no slot for hints, so `zip` with them would stop at once.
fn unhinted_chunks(
    par: &bald_par::Par,
    inputs: Inputs<'_>,
    per: usize,
    classes: &mut [SectionClass],
    parts: &mut [Result<Summary>],
) {
    par.chunks_mut(classes, per)
        .zip(par.iter_mut(parts))
        .enumerate()
        .for_each(|(chunk, (classes, part))| *part = classify_range(inputs, chunk * per, classes, &mut []));
}

fn hinted_chunks(
    par: &bald_par::Par,
    inputs: Inputs<'_>,
    per: usize,
    classes: &mut [SectionClass],
    hints: &mut [u32],
    parts: &mut [Result<Summary>],
) {
    par.chunks_mut(classes, per)
        .zip(par.chunks_mut(hints, per))
        .zip(par.iter_mut(parts))
        .enumerate()
        .for_each(|(chunk, ((classes, hints), part))| *part = classify_range(inputs, chunk * per, classes, hints));
}

/// Classify `per` sections at a time in parallel.
fn classify_chunks(
    par: &bald_par::Par,
    inputs: Inputs<'_>,
    per: usize,
    classes: &mut [SectionClass],
    hints: &mut [u32],
) -> Result<Summary> {
    let mut parts = Vec::new();
    parts.resize_with(classes.len().div_ceil(per), || Ok(Summary::default()));
    if hints.is_empty() {
        unhinted_chunks(par, inputs, per, classes, &mut parts);
    } else {
        hinted_chunks(par, inputs, per, classes, hints, &mut parts);
    }
    let mut summary = Summary::default();
    for part in parts {
        let part = part?;
        summary.name_flags = summary.name_flags.union(part.name_flags);
        summary.may_have_link_order |= part.may_have_link_order;
        summary.unknown_alloc_type |= part.unknown_alloc_type;
        summary.nonalloc_relocations |= part.nonalloc_relocations;
        summary.link_order_sections.extend_from_slice(&part.link_order_sections);
        summary.copied_bytes = summary.copied_bytes.saturating_add(part.copied_bytes);
        summary.merge_bytes = summary.merge_bytes.saturating_add(part.merge_bytes);
    }
    Ok(summary)
}

fn classify_range(
    inputs: Inputs<'_>,
    first: usize,
    classes: &mut [SectionClass],
    hints: &mut [u32],
) -> Result<Summary> {
    let Inputs { name, names: MeasuredNames { sections, shstrtab, lengths }, .. } = inputs;
    let mut summary = Summary::default();
    for (offset, class) in classes.iter_mut().enumerate() {
        let index = first + offset;
        let (shdr, length) = (&sections[index], lengths[index]);
        // The parse measured every eagerly named section's name.
        let measured = || {
            let start = shdr.sh_name as usize;
            length
                .get()
                .and_then(|len| shstrtab.get(start..start.checked_add(len)?))
                .unwrap_or_else(|| c_str(shstrtab, shdr.sh_name))
        };
        // A plain placement hint rules out special GC names, including
        // for the many .text.* sections in COMDAT groups.
        if let Some((keep_text_prefix, hinter)) = inputs.hinter
            && shdr.sh_flags & SHF_ALLOC != 0
            && shdr.sh_flags & !bald_section_hints::PLAIN_FLAGS == 0
            && matches!(shdr.sh_type, bald_elf_types::SHT_PROGBITS | bald_elf_types::SHT_NOBITS)
            && let Some(len) = length.get()
            && let Some(section) = shstrtab.get(shdr.sh_name as usize..).and_then(|rest| rest.get(..len))
        {
            let hint = hinter(shdr, section, inputs.e_machine, name, *keep_text_prefix);
            if bald_section_hints::is_plain(hint) {
                let plain = SectionClass::of(shdr);
                *class = if inputs.gc_names { plain.with_plain_gc_name() } else { plain };
                hints[offset] = hint;
                if class.copied() {
                    summary.copied_bytes = summary.copied_bytes.saturating_add(shdr.sh_size);
                }
                continue;
            }
        }
        if shdr.sh_flags & SHF_ALLOC == 0
            && (!inputs.relas.get(index).is_empty()
                || inputs.lazy_relas.binary_search_by_key(&(index as u32), |table| table.target()).is_ok())
        {
            summary.nonalloc_relocations = true;
            summary.name_flags.note_gc_metadata(measured(), shdr.sh_type);
        }
        // Unloaded relocation and group tables have lazy names, no
        // placement hint, no GC roots and no bytes to copy. They can still
        // be relocation targets, which the check above accounts for.
        if matches!(shdr.sh_type, SHT_GROUP | SHT_RELA | SHT_CREL)
            && shdr.sh_flags & !(bald_elf_types::SHF_GROUP | bald_elf_types::SHF_INFO_LINK) == 0
        {
            *class = SectionClass::of(shdr);
            continue;
        }
        let name_at = shstrtab.get(shdr.sh_name as usize..).unwrap_or(&[]);
        summary.name_flags.note_ctf(length.get() == Some(4) && name_at.starts_with(b".ctf\0"));
        *class = SectionClass::of(shdr);
        if let Some((keep_text_prefix, hinter)) = inputs.hinter
            && class.named()
            && let Some(len) = length.get()
            && let Some(section) = name_at.get(..len)
        {
            hints[offset] = hinter(shdr, section, inputs.e_machine, name, *keep_text_prefix);
        }
        if shdr.sh_flags & SHF_LINK_ORDER != 0 {
            summary.may_have_link_order = true;
            summary.link_order_sections.push(index as u32);
        }
        summary.unknown_alloc_type |= bald_section_class::unknown_input_type(shdr.sh_type, shdr.sh_flags, inputs.lld);
        if shdr.sh_flags & SHF_LINK_ORDER != 0 && shdr.sh_link as usize >= sections.len() {
            return Err(msg(format!("{name}: SHF_LINK_ORDER section has invalid sh_link {}", { shdr.sh_link })));
        }
        if inputs.gc_names && class.gc_candidate(shdr) {
            *class = class.with_gc_name_for(measured(), shdr, inputs.lld);
        }
        if class.copied() {
            summary.copied_bytes = summary.copied_bytes.saturating_add(shdr.sh_size);
            if shdr.sh_flags & SHF_MERGE != 0 {
                summary.merge_bytes = summary.merge_bytes.saturating_add(shdr.sh_size);
            }
        }
    }
    Ok(summary)
}

#[test]
fn groups_keep_their_placement_and_metadata_still_observes_relocations() {
    use bald_elf_types::{EM_X86_64, SHF_EXECINSTR, SHF_GNU_RETAIN, SHF_GROUP, SHF_INFO_LINK, SHT_PROGBITS};
    let header = |sh_type, sh_flags| Shdr {
        sh_name: 0,
        sh_type,
        sh_flags,
        sh_addr: 0,
        sh_offset: 0,
        sh_size: 16,
        sh_link: 0,
        sh_info: 0,
        sh_addralign: 1,
        sh_entsize: 0,
    };
    let code = SHF_ALLOC | SHF_EXECINSTR | SHF_GROUP;
    let headers = [
        header(SHT_PROGBITS, code),
        header(SHT_PROGBITS, code | SHF_GNU_RETAIN),
        header(SHT_GROUP, 0),
        header(SHT_CREL, SHF_GROUP),
        header(SHT_RELA, SHF_INFO_LINK),
        header(SHT_RELA, SHF_LINK_ORDER),
    ];
    let mut lengths = [SectionNameLength::LAZY; 6];
    let mut scan = NameScan::new(&headers, b".text.f\0", &mut lengths).unwrap();
    for _ in headers {
        scan.measure_next().unwrap();
    }
    let storage = LinkStorage::new();
    let rela = bald_elf_abi::Rela { r_offset: 0, r_info: 0, r_addend: 0 };
    let inputs = Inputs {
        name: "groups.o",
        names: scan.finish().unwrap(),
        e_machine: EM_X86_64,
        lld: true,
        gc_names: true,
        hinter: Some(&(false, bald_section_hints::hint)),
        relas: RelaTables::section(&storage, 2, &[rela]),
        lazy_relas: &[],
    };
    let mut classes = [SectionClass::default(); 6];
    let mut hints = [0; 6];
    let summary = classify_range(inputs, 0, &mut classes, &mut hints).unwrap();
    assert_eq!(bald_section_hints::plain_hint(&headers[0], b".text.f", EM_X86_64, false), Some(hints[0]));
    assert!(bald_section_hints::is_plain(hints[0]));
    assert_eq!(classes[0].gc_name(), Some((false, false, false)));
    assert_eq!(classes[1].gc_name(), Some((true, false, false)));
    assert_eq!(summary.copied_bytes, 32);
    assert!(summary.nonalloc_relocations);
    assert_eq!(summary.link_order_sections, [5]);
    assert_eq!(&hints[2..], &[0; 4]);
    assert!(classes[2..].iter().all(|c| !c.named() && !c.copied()));
}

#[test]
fn measured_names_replace_stale_lengths_and_preserve_lazy_sections() {
    let section = |sh_name, sh_type| Shdr {
        sh_name,
        sh_type,
        sh_flags: 0,
        sh_addr: 0,
        sh_offset: 0,
        sh_size: 0,
        sh_link: 0,
        sh_info: 0,
        sh_addralign: 1,
        sh_entsize: 0,
    };
    let headers = [section(0, 1), section(10, 1), section(0, SHT_NULL)];
    let strings = b".text.foo\0.text\0";
    let mut lengths = [5, 9, 1].map(SectionNameLength::from_validated_length);
    assert!(NameScan::new(&headers, strings, &mut lengths[..2]).is_err());
    let mut scan = NameScan::new(&headers, strings, &mut lengths).unwrap();
    scan.measure_next().unwrap();
    assert!(scan.finish().is_err());
    let mut scan = NameScan::new(&headers, strings, &mut lengths).unwrap();
    for _ in headers {
        scan.measure_next().unwrap();
    }
    let measured = scan.finish().unwrap();
    assert_eq!(measured.lengths()[0].get(), Some(9));
    assert_eq!(measured.lengths()[1].get(), Some(5));
    assert_eq!(measured.lengths()[2].get(), None);
}
