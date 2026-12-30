//! `.relr.dyn` site collection: the base-relative input and GOT words that
//! RELR packs, shared by RELR sizing and writing.
use anyhow::{Result, bail};
use bald_elf_types::Arch;
use bald_got_key::{GotEntry, GotTarget};
use bald_got_types::AddressEntry;
use bald_input_types::{FileId, FileRef, GlobalId, InputSectionId, InputSymbolId, SectionRelocationId, SymbolId};
use bald_layout_merge_types::OutputSection;
use bald_layout_placement::{Deletions, Placement};
use bald_layout_records::relr::EntrySize;
use bald_layout_types::GlobalSet;
use bald_reloc::{
    base_relative_site, ifunc_got_resolver, relr_input_alignment, relr_word_site, unaligned_dynamic_word,
};
use bald_reloc_scan::GF_BASE_REL;
use bald_resolve_types::Resolution;
use packed::{PackableSite, relr_candidate};
use rayon::prelude::*;

/// The exact layout state needed to discover RELR relocation sites.
#[derive(Clone, Copy)]
pub struct RelrLayout<'view, 'link> {
    pub outsecs: &'view [OutputSection],
    pub placements: &'view [&'link mut [Placement]],
    pub got: &'view bald_got_types::GotTable,
    pub got_addr: u64,
    pub iplt: &'view bald_iplt_table::IpltTable,
    pub abs64_sites: &'view [Vec<SectionRelocationId>],
    pub global_flags: &'view [u8],
    pub glob_dat: &'view [GlobalId],
    pub pie: bool,
    pub unaligned_words: bool,
    pub lld: bool,
    pub arch: Arch,
    /// The RELR entry size: 8 for ELFCLASS64, 4 for ELFCLASS32.
    pub entry_size: EntrySize,
    pub memtag: Option<&'view bald_aarch64_memtag::relocations::Tags>,
    pub deletions: &'view Deletions,
}

/// Encoded `.relr.dyn` entries, each a `word`-byte value.
pub fn relr_words(
    par: &bald_par::Par,
    files: &[FileRef],
    resolution: &Resolution,
    layout: &bald_layout_types::Layout,
    entry_size: EntrySize,
) -> Result<Vec<u64>> {
    let Some(dynamic) = &layout.dynamic.info else {
        bail!("internal error: RELR sizing without dynamic sections");
    };
    relr_words_of(
        par,
        files,
        resolution,
        RelrLayout {
            outsecs: &layout.sections.outsecs,
            placements: &layout.sections.placements,
            got: &layout.synthetic.got,
            got_addr: layout.synthetic.got_addr,
            iplt: &layout.synthetic.iplt,
            abs64_sites: &layout.relocations.abs64_sites,
            global_flags: &layout.relocations.global_flags,
            glob_dat: &dynamic.metadata.glob_dat,
            pie: layout.image.pie,
            lld: layout.target.lld,
            unaligned_words: unaligned_dynamic_word(layout.target.arch, layout.target.lld, 1),
            arch: layout.target.arch,
            entry_size,
            memtag: dynamic.layout.memtag_globals.as_ref().map(|state| &state.tags),
            deletions: &layout.relocations.deletions,
        },
    )
}
/// Encoded `.relr.dyn` entries from the parts of a layout RELR reads, which
/// exist before symbol values do.
pub fn relr_words_of(
    par: &bald_par::Par,
    files: &[FileRef],
    resolution: &Resolution,
    layout: RelrLayout<'_, '_>,
) -> Result<Vec<u64>> {
    let size =
        if layout.entry_size.bytes() == 4 { bald_elf_relr::WordSize::Four } else { bald_elf_relr::WordSize::Eight };
    let mut addresses = relr_addresses(par, files, resolution, layout)?;
    Ok(bald_elf_relr::encode(&mut addresses, size))
}
// Keep the section test outside the per-site loop in the dense walk.
#[inline]
fn relr_section<const CAPPED: bool>(output: &OutputSection, natural: u64) -> bool {
    (if CAPPED { relr_input_alignment(output, natural) } else { natural }) >= 2
}

#[inline]
fn relr_coordinates(pack: bool, offset: u64, address: u64, address_mask: u64) -> bool {
    pack && offset & 1 == 0 && address & address_mask == 0
}

// Only an eligible word can enter a file's RELR list. A typed PowerPC
// field stays in RELA even when it is word-aligned.
mod packed {
    use super::{Arch, relr_coordinates, relr_word_site};

    pub(super) struct PackableSite(u64);

    #[inline]
    pub(super) fn relr_candidate(
        arch: Arch,
        lld: bool,
        rtype: u32,
        tagged: bool,
        (pack, base, offset, mask): (bool, u64, u64, u64),
    ) -> Option<PackableSite> {
        let address = base + offset;
        (!tagged
            && relr_coordinates(pack, offset, address, mask)
            && relr_word_site(arch, rtype)
            && (lld || !bald_elf_arch_dynamic::typed_relative_site(arch, lld, rtype)))
        .then_some(PackableSite(address))
    }

    #[derive(Default)]
    pub(super) struct Sites(Vec<u64>);
    impl Sites {
        #[inline]
        pub(super) fn push(&mut self, site: Option<PackableSite>) {
            if let Some(PackableSite(address)) = site {
                self.0.push(address);
            }
        }

        pub(super) fn finish(self) -> Vec<u64> {
            self.0
        }
    }
}

// Select the deletion-aware loop once per link. Ordinary RELR tables can
// contain millions of sites and must not probe the empty map at each one.
fn relr_input_addresses<const RELAXED: bool, const CAPPED: bool, const TAGGED: bool>(
    par: &bald_par::Par,
    files: &[FileRef],
    resolution: &Resolution,
    layout: RelrLayout<'_, '_>,
    tags: &bald_aarch64_memtag::relocations::Tags,
) -> Result<Vec<u64>> {
    let address_mask = if layout.unaligned_words { layout.entry_size.bytes() - 1 } else { 1 };
    let per_file = par
        .iter(files)
        .enumerate()
        .map(|(fi, obj)| -> Result<Vec<u64>> {
            // Sparse objects keep the direct walk: grouping single-site
            // sections costs more than the metadata lookups it can save.
            if layout.abs64_sites[fi].len() <= obj.sections.len() {
                return relr_sparse_addresses::<RELAXED, CAPPED, TAGGED>(
                    fi,
                    files,
                    resolution,
                    layout,
                    tags,
                    address_mask,
                );
            }
            let mut addrs = packed::Sites::default();
            // Sites are in section order. Resolve each section's metadata once,
            // including the rare script alignment and legacy-array permutation.
            for run in layout.abs64_sites[fi].chunk_by(|a, b| a.section() == b.section()) {
                let section = run[0].section();
                let shndx = section.index();
                let pl = &layout.placements[fi][shndx];
                if pl.out_sec == bald_layout_placement::EH_FRAME_SEC {
                    continue;
                }
                let osec = &layout.outsecs[pl.out_sec.output_index()];
                let relas = obj.relas_for(shndx)?;
                let natural = obj.sections[shndx].sh_addralign;
                let pack = relr_section::<CAPPED>(osec, natural);
                let legacy = if matches!(osec.name.as_ref(), b".init_array" | b".fini_array") {
                    bald_layout_placement::legacy::Array::for_section(obj, section, osec, layout.lld)?
                } else {
                    None
                };
                let deleted = if RELAXED {
                    layout.deletions.section(InputSectionId::new(FileId::from_usize_unchecked(fi), section))
                } else {
                    None
                };
                let base = osec.addr + pl.offset;
                for site in run {
                    let rela = &relas.at(site.relocation().index());
                    let offset = deleted.map_or(rela.r_offset, |deleted| deleted.remap(rela.r_offset.into()).get());
                    let offset = legacy.as_ref().map_or(offset, |array| array.offset(offset));
                    let coordinates = (pack, base, offset, address_mask);
                    addrs.push(relr_site::<TAGGED>(fi, files, resolution, layout, tags, rela, coordinates));
                }
            }
            Ok(addrs.finish())
        })
        .collect::<Result<Vec<_>>>()?;
    Ok(per_file.concat())
}
// Tagged globals keep their RELA records.
#[inline(always)]
fn relr_site<const TAGGED: bool>(
    fi: usize,
    files: &[FileRef],
    resolution: &Resolution,
    layout: RelrLayout<'_, '_>,
    tags: &bald_aarch64_memtag::relocations::Tags,
    rela: &bald_elf_abi::Rela,
    coordinates: (bool, u64, u64, u64),
) -> Option<PackableSite> {
    let (rtype, target) =
        (rela.rtype(), InputSymbolId::new(FileId::from_usize_unchecked(fi), SymbolId::from_u32(rela.sym())));
    let tagged = TAGGED && tags.size(files, resolution, target).is_some();
    let site = relr_candidate(layout.arch, layout.lld, rtype, tagged, coordinates)?;
    let flags = (layout.global_flags, Some(layout.iplt));
    let reference = (rtype, rela.r_addend);
    base_relative_site(files[fi], resolution, flags, target, layout.arch, reference).then_some(site)
}
// A direct scan for objects with few relocation sites per input section.
fn relr_sparse_addresses<const RELAXED: bool, const CAPPED: bool, const TAGGED: bool>(
    fi: usize,
    files: &[FileRef],
    resolution: &Resolution,
    layout: RelrLayout<'_, '_>,
    tags: &bald_aarch64_memtag::relocations::Tags,
    address_mask: u64,
) -> Result<Vec<u64>> {
    let obj = &files[fi];
    let mut addrs = packed::Sites::default();
    for site in &layout.abs64_sites[fi] {
        let section = site.section();
        let shndx = section.index();
        let pl = &layout.placements[fi][shndx];
        if pl.out_sec == bald_layout_placement::EH_FRAME_SEC {
            continue;
        }
        let output = &layout.outsecs[pl.out_sec.output_index()];
        let rela = &obj.relas_for(shndx)?.at(site.relocation().index());
        let natural = obj.sections[shndx].sh_addralign;
        let pack = relr_section::<CAPPED>(output, natural);
        let offset = if RELAXED {
            let id = InputSectionId::new(FileId::from_usize_unchecked(fi), section);
            layout.deletions.remap(id, rela.r_offset.into()).get()
        } else {
            rela.r_offset
        };
        let offset = if matches!(output.name.as_ref(), b".init_array" | b".fini_array") {
            bald_layout_placement::legacy::offset(obj, section, output, offset, layout.lld)?
        } else {
            offset
        };
        let coordinates = (pack, output.addr + pl.offset, offset, address_mask);
        addrs.push(relr_site::<TAGGED>(fi, files, resolution, layout, tags, rela, coordinates));
    }
    Ok(addrs.finish())
}
// Only a slot with no addend can hold an IFUNC resolver.
#[inline]
fn relr_got_site(
    slot: Option<AddressEntry>,
    (base, offset): (u64, u64),
    resolver: impl FnOnce(GotTarget) -> bool,
    packable: impl FnOnce(GotTarget) -> bool,
) -> Option<u64> {
    let AddressEntry { target, addend } = slot?;
    if addend == 0 && resolver(target) {
        return None;
    }
    packable(target).then_some(base + offset)
}
/// What decides which slots with addresses in this file the table has. The writer of the ordinary records asks the same
/// questions, for the slots that it leaves to the table (`got::Slots` in `bald-output-dyn-records`).
struct GotSlots<'a, 'file> {
    arch: Arch,
    got: &'a bald_got_types::GotTable,
    files: &'a [FileRef<'file>],
    flags: &'a [u8],
    iplt: &'a bald_iplt_table::IpltTable,
    /// Names with a record of their own.
    imports: &'a GlobalSet,
    tags: &'a bald_aarch64_memtag::relocations::Tags,
    resolution: &'a Resolution<'file>,
}

impl GotSlots<'_, '_> {
    #[inline(always)]
    fn site(&self, entry: GotEntry, place: (u64, u64)) -> Option<u64> {
        relr_got_site(
            self.got.address_slot(entry),
            place,
            |target| ifunc_got_resolver(self.arch, self.files, (self.flags, self.iplt), target),
            |target| self.moves(target),
        )
    }

    #[inline(always)]
    fn moves(&self, target: GotTarget) -> bool {
        match target {
            GotTarget::Global(global) => {
                self.flags[global.index()] & GF_BASE_REL != 0
                    && !self.imports.contains(&global)
                    && self.tags.global_size(self.files, self.resolution, global).is_none()
            }
            GotTarget::Local(file, symbol) => {
                let input = &self.files[file.index()].symbols[symbol.index()];
                !input.is_abs()
                    && !input.is_undef()
                    && self.tags.size(self.files, self.resolution, InputSymbolId::new(file, symbol)).is_none()
            }
        }
    }
}

/// Sorted R_*_RELATIVE site addresses shared by RELR sizing and writing.
fn relr_addresses(
    par: &bald_par::Par,
    files: &[FileRef],
    resolution: &Resolution,
    layout: RelrLayout<'_, '_>,
) -> Result<Vec<u64>> {
    let empty = bald_aarch64_memtag::relocations::Tags::default();
    let tags = layout.memtag.unwrap_or(&empty);
    let mut addrs = if !layout.pie {
        Vec::new()
    } else {
        let capped = layout.outsecs.iter().any(|section| {
            section.script_input_policy.subalign().is_some() || section.script_input_policy.late_subalign()
        });
        match (layout.deletions.is_empty(), capped, tags.is_empty()) {
            (true, false, true) => relr_input_addresses::<false, false, false>(par, files, resolution, layout, tags)?,
            (true, true, true) => relr_input_addresses::<false, true, false>(par, files, resolution, layout, tags)?,
            (false, false, true) => relr_input_addresses::<true, false, false>(par, files, resolution, layout, tags)?,
            (false, true, true) => relr_input_addresses::<true, true, false>(par, files, resolution, layout, tags)?,
            (true, false, false) => relr_input_addresses::<false, false, true>(par, files, resolution, layout, tags)?,
            (true, true, false) => relr_input_addresses::<false, true, true>(par, files, resolution, layout, tags)?,
            (false, false, false) => relr_input_addresses::<true, false, true>(par, files, resolution, layout, tags)?,
            (false, true, false) => relr_input_addresses::<true, true, true>(par, files, resolution, layout, tags)?,
        }
    };
    let imports = GlobalSet::from_slice(layout.glob_dat, layout.global_flags.len());
    let slots = GotSlots {
        arch: layout.arch,
        got: layout.got,
        files,
        flags: layout.global_flags,
        iplt: layout.iplt,
        imports: &imports,
        tags,
        resolution,
    };
    for &(entry, offset) in &layout.got.entries {
        if let Some(address) = slots.site(entry, (layout.got_addr, offset)) {
            addrs.push(address);
        }
    }
    par.sort_unstable(&mut addrs);
    Ok(addrs)
}

#[cfg(test)]
mod packing;
