use anyhow::Result;
use bald_elf_types::SHF_WRITE;
use bald_input_storage::par_collect_ok;
use bald_input_types::{FileId, FileRef, InputSectionId, InputSymbolId, SectionRelocationId, SymbolId};
use bald_layout_address_dependence::AddressDependence;
use bald_layout_merge_types::OutputSection;
use bald_layout_placement::{Deletions, Placement};
use bald_layout_types::GlobalSet;
use bald_reloc::{base_relative_site, irelative_site, symbolic_word_gidx};
use bald_resolve_types::Resolution;
use rayon::prelude::*;
#[derive(Clone, Copy, Default)]
pub struct DynamicRelocCounts {
    pub relative: u64,
    pub unaligned_relative: u64,
    /// The `relative` sites `.relr.dyn` cannot hold (see
    /// [`bald_reloc::relr_packable`]): they stay in `.rela.dyn` under RELR.
    pub relative_unpackable: u64,
    pub symbolic: u64,
    pub address_dependent: AddressDependence,
    /// The first dynamic relocation aimed at a section without SHF_WRITE:
    /// the output needs DT_TEXTREL, or `-z text` rejects it.
    pub first_textrel: Option<(usize, SectionRelocationId)>,
    /// A dynamic relocation in a read-only section names an IFUNC: GNU ld
    /// warns that the loader may call the resolver before relocating text.
    pub ifunc_textrel: bool,
}
/// Count the relocations at `abs64_sites`, which has the sites of `first` and
/// the files after it.
#[expect(clippy::too_many_arguments)]
pub fn count_abs64_dynamic_relocations<const SCRIPTED: bool, const TAGGED: bool>(
    par: &bald_par::Par,
    files: &[FileRef],
    resolution: &Resolution,
    dynamic_present: bool,
    preemptible: &GlobalSet,
    (global_flags, iplt): (&[u8], &bald_iplt_table::IpltTable),
    (first, abs64_sites): (usize, &[Vec<SectionRelocationId>]),
    pic: bool,
    pack_relr: bool,
    placed: (&[OutputSection], &[&mut [Placement]]),
    (arch, lld): (bald_elf_types::Arch, bool),
    deletions: &Deletions,
    tags: &bald_aarch64_memtag::relocations::Tags,
    addresses: Option<&[u64]>,
) -> Result<DynamicRelocCounts> {
    if !pic && !dynamic_present {
        return Ok(DynamicRelocCounts::default());
    }
    // Fixed x86-64 words need an extra resolver record only in IFUNC images.
    // Ordinary images keep the existing early rejection without another flag lookup.
    let fixed_ifunc64 = arch == bald_elf_types::Arch::X86_64 && !iplt.keys.is_empty();
    let fixed_ifunc_v1 = arch == bald_elf_types::Arch::Ppc64V1 && !iplt.keys.is_empty();
    let unaligned_mask = if bald_reloc::unaligned_dynamic_word(arch, lld, 1) { arch.word_size() - 1 } else { 0 };
    // Base-relative fields recorded with their own type (`typed_relative_site`).
    let typed_fields =
        !lld && arch.is_ppc64() || matches!(arch, bald_elf_types::Arch::Sparc64 | bald_elf_types::Arch::X32);
    // The scan already collected precisely the placed, allocated abs64 sites.
    // Count both possible dynamic forms while that compact list is hot.
    let per_file: Vec<DynamicRelocCounts> = {
        par_collect_ok(
            par,
            par.iter(abs64_sites).enumerate().map(|(at, sites)| -> Result<DynamicRelocCounts> {
                let file_idx = first + at;
                let object = &files[file_idx];
                let mut counts = DynamicRelocCounts::default();
                // The scanner groups sites by section; resolve its shared coordinates once.
                for run in sites.chunk_by(|a, b| a.section() == b.section()) {
                    let section = run[0].section();
                    let placement = &placed.1[file_idx][section.index()];
                    let relas = object.relas_for(section.index())?;
                    if placement.out_sec == bald_layout_placement::EH_FRAME_SEC {
                        // SH glibc applies the load bias to local frame words
                        // through the DT_RELACOUNT prefix. These remapped
                        // sites do not participate in RELR packing.
                        let mut relatives = 0;
                        if pic && arch.is_sh4() {
                            let file = FileId::from_usize_unchecked(file_idx);
                            for site in run {
                                let sym = relas.at(site.relocation().index()).sym();
                                let target = InputSymbolId::new(file, SymbolId::from_u32(sym));
                                if symbolic_word_gidx(
                                    object,
                                    resolution,
                                    (preemptible, global_flags),
                                    section.index(),
                                    target,
                                    true,
                                )
                                .is_none()
                                {
                                    relatives += 1;
                                }
                            }
                        }
                        counts.relative += relatives;
                        if pack_relr {
                            counts.relative_unpackable += relatives;
                        }
                        counts.symbolic += run.len() as u64 - relatives;
                        counts.first_textrel.get_or_insert((file_idx, run[0]));
                        continue;
                    }
                    let output = &placed.0[placement.out_sec.output_index()];
                    let address = addresses.map_or(output.addr, |bases| bases[placement.out_sec.output_index()]);
                    let (base, residue) = (address + placement.offset, address % arch.word_size());
                    let dependent = (unaligned_mask != 0
                        && bald_reloc::relr_input_alignment(output, object.sections[section.index()].sh_addralign)
                            < arch.word_size())
                        || (pack_relr && (SCRIPTED || output.align < 2));
                    let deleted =
                        deletions.section(InputSectionId::new(FileId::from_usize_unchecked(file_idx), section));
                    let pack =
                        bald_reloc::relr_input_alignment(output, object.sections[section.index()].sh_addralign) >= 2;
                    let writable = (if SCRIPTED { output.flags } else { object.sections[section.index()].sh_flags })
                        & SHF_WRITE
                        != 0;
                    for &site in run {
                        let rela = &relas.at(site.relocation().index());
                        let target =
                            InputSymbolId::new(FileId::from_usize_unchecked(file_idx), SymbolId::from_u32(rela.sym()));
                        // Fixed images only emit symbolic words here. Reject local
                        // and locally bound targets before the base-relative test,
                        // which otherwise repeats symbol/IFUNC classification for
                        // every absolute word. PIC images also need relative words.
                        if !pic
                            && !((fixed_ifunc_v1 || fixed_ifunc64 && rela.rtype() == bald_elf_types::R_X86_64_64)
                                && rela.r_addend == 0
                                && irelative_site(object, resolution, (global_flags, Some(iplt)), target).is_some())
                            && symbolic_word_gidx(
                                object,
                                resolution,
                                (preemptible, global_flags),
                                site.section().index(),
                                target,
                                bald_reloc_scan::nopie_weak_words(arch, lld),
                            )
                            .is_none()
                        {
                            continue;
                        }
                        let base_relative = base_relative_site(
                            object,
                            resolution,
                            (global_flags, Some(iplt)),
                            target,
                            arch,
                            (rela.rtype(), rela.r_addend),
                        );
                        let dynamic = if pic && base_relative {
                            if dependent {
                                counts.address_dependent.add(placement.out_sec.output_index(), residue);
                            }
                            let offset = deleted.map_or(rela.r_offset, |map| map.remap(rela.r_offset.into()).get());
                            let address = base + offset;
                            let unaligned = address & unaligned_mask != 0
                                || typed_fields && bald_elf_arch_dynamic::typed_relative_site(arch, lld, rela.rtype());
                            if unaligned {
                                counts.symbolic += 1;
                                counts.unaligned_relative += u64::from(arch != bald_elf_types::Arch::X32);
                            } else {
                                counts.relative += 1;
                            }
                            if pack_relr && !unaligned {
                                counts.relative_unpackable += u64::from(
                                    TAGGED && tags.size(files, resolution, target).is_some()
                                        || !bald_reloc::relr_word_site(arch, rela.rtype())
                                        || !pack
                                        || !bald_reloc::relr_packable(2, offset | address),
                                );
                            }
                            true
                        } else if dynamic_present
                            && !base_relative
                            && (!pic
                                || symbolic_word_gidx(
                                    object,
                                    resolution,
                                    (preemptible, global_flags),
                                    site.section().index(),
                                    target,
                                    true,
                                )
                                .is_some())
                        {
                            counts.symbolic += 1;
                            true
                        } else if pic && bald_reloc_scan::tp_word(arch, rela.rtype()) {
                            // A library's own thread-local: a TPREL64 with no symbol.
                            counts.symbolic += 1;
                            true
                        } else if pic
                            && (arch.is_arm()
                                || arch.is_aarch64()
                                || arch.is_riscv()
                                || arch.is_ppc64()
                                || arch.is_x86_family()
                                || matches!(arch, bald_elf_types::Arch::Ppc32 | bald_elf_types::Arch::Sparc64))
                            && irelative_site(object, resolution, (global_flags, Some(iplt)), target).is_some()
                        {
                            // An x86 IRELATIVE record, after the RELATIVE prefix.
                            counts.symbolic += 1;
                            true
                        } else {
                            false
                        };
                        if dynamic && !writable {
                            counts.first_textrel.get_or_insert((file_idx, site));
                            counts.ifunc_textrel |= ifunc_target(files, object, resolution, target);
                        }
                    }
                }
                Ok(counts)
            }),
        )
    }?;
    let mut counts = DynamicRelocCounts::default();
    for file in per_file {
        counts.relative += file.relative;
        counts.unaligned_relative += file.unaligned_relative;
        counts.relative_unpackable += file.relative_unpackable;
        counts.symbolic += file.symbolic;
        counts.address_dependent.merge(file.address_dependent);
        if counts.first_textrel.is_none() {
            counts.first_textrel = file.first_textrel;
        }
        counts.ifunc_textrel |= file.ifunc_textrel;
    }
    Ok(counts)
}
/// Recount LLD's dynamic x86-64 inspection image after it discards forbidden text relocations.
#[expect(clippy::too_many_arguments)]
pub fn without_textrel(
    par: &bald_par::Par,
    files: &[FileRef],
    resolution: &Resolution,
    preemptible: &GlobalSet,
    binding: (&[u8], &bald_iplt_table::IpltTable),
    abs64_sites: &mut [Vec<SectionRelocationId>],
    pic: bool,
    pack_relr: bool,
    placed: (&[OutputSection], &[&mut [Placement]]),
    deletions: &Deletions,
    scripted: bool,
) -> Result<DynamicRelocCounts> {
    for (file, sites) in files.iter().zip(abs64_sites.iter_mut()) {
        sites.retain(|site| file.sections[site.section().index()].sh_flags & SHF_WRITE != 0);
    }
    let count = if scripted {
        count_abs64_dynamic_relocations::<true, false>
    } else {
        count_abs64_dynamic_relocations::<false, false>
    };
    count(
        par,
        files,
        resolution,
        true,
        preemptible,
        binding,
        (0, abs64_sites),
        pic,
        pack_relr,
        placed,
        (bald_elf_types::Arch::X86_64, true),
        deletions,
        &bald_aarch64_memtag::relocations::Tags::default(),
        None,
    )
}

/// Whether `target` is a global defined by an STT_GNU_IFUNC, preemptible or
/// not. As in GNU ld (`elf_x86_allocate_dynrelocs`), a local IFUNC does not
/// count.
#[cold]
fn ifunc_target(
    files: &[FileRef],
    object: &bald_input_types::ObjectFile,
    resolution: &Resolution,
    target: InputSymbolId,
) -> bool {
    let Some(local) = target.sym.index().checked_sub(object.first_global) else { return false };
    let global = resolution.file_globals[target.file.index()][local];
    let bald_resolve_types::Definition::Section(r) = resolution.globals[global.index()].def else { return false };
    files[r.file.index()].symbols.get(r.sym.index()).is_some_and(|sym| sym.sym_type() == bald_elf_types::STT_GNU_IFUNC)
}
