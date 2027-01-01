pub mod gnu_text;
pub mod merges;
use anyhow::{Result, bail};
use bald_arithmetic::Pow2Alignment;
use bald_elf_section_contracts::{Contract, ContractOptions, FileContracts, NameKind, contract};
use bald_elf_types::{SHF_ALLOC, SHF_EXECINSTR, SHF_LINK_ORDER, SHF_MERGE, SHF_TLS, SHF_WRITE};
use bald_input_policy::warnings::Sections as WarningSections;
use bald_input_storage::{LinkStorage, par_collect_ok};
use bald_input_types::{FileId, FileRef, InputSectionId, ObjectFile, SectionId};
use bald_layout_bin_active_set::{ActiveSet, PLACE_OVERFLOW, PreSec};
use bald_layout_bin_chunks::lookup::{ChunkLookup, Input, Refused};
use bald_layout_bin_chunks::names::{NameKey, NameLookup};
use bald_layout_bin_chunks::{ChunkId, FileMergeId};
use bald_layout_bin_chunks::{Chunks, PackedClass, SecClass};
use bald_layout_bin_names::{
    DebugOutput, OrphanNaming, SectionDisposition, classified_name, decompressed_debug_name, incremental_pad_eligible,
    incremental_slot, is_gnu_property_section, is_riscv_attributes_section, scripted_orphan_name,
    section_disposition_in, unclaimed_name,
};
use bald_layout_bin_script::ContribRank;
use bald_layout_placement::{Deletions, Placement};
use bald_layout_types::LinkWarning;
use bald_merge_eligibility::is_mergeable;
use bald_parallel_write::{prefetch_ahead, prefetch_read};
use bald_script_claim::FileClaims;
use bald_script_sections::Place;
use rayon::prelude::*;
/// Metadata omitted from final output without consulting section names.
#[inline(always)]
pub fn dropped_final_metadata(obj: &ObjectFile<'_>, index: usize, lld: bool) -> Result<bool> {
    Ok(bald_elf_section_contracts::empty_arm_exidx(obj, index) || excluded_final_metadata(obj, index, lld)?)
}

/// AArch64 `.memtag.globals.static`, whose records name the globals its object
/// reaches by tagged addresses. Final links consume it. Partial links drop it,
/// as LLD does: merged records would claim that inputs which reach a global
/// untagged agreed to tag it, and their accesses would fault. Every object can
/// access an untagged global.
#[inline(always)]
pub fn memtag_membership(obj: &ObjectFile<'_>, index: usize) -> bool {
    obj.sections[index].sh_type == 0x7000_0007 && obj.e_machine == bald_elf_types::EM_AARCH64
}

/// Final links also cannot retain metadata whose SHF_EXCLUDE anchor is
/// removed; partial links keep both inputs.
#[inline(always)]
fn excluded_final_metadata(obj: &ObjectFile<'_>, index: usize, lld: bool) -> Result<bool> {
    let section = &obj.sections[index];
    if memtag_membership(obj, index) {
        return Ok(true);
    }
    if section.sh_flags & SHF_LINK_ORDER == 0 {
        return Ok(false);
    }
    let Some(target) = obj.sections.get(section.sh_link as usize) else {
        return Ok(false);
    };
    if target.sh_flags & bald_elf_types::SHF_EXCLUDE == 0 {
        return Ok(false);
    }
    if lld {
        return Err(invalid_link_order(obj, index));
    }
    Ok(true)
}

#[cold]
#[inline(never)]
fn invalid_link_order(obj: &ObjectFile<'_>, index: usize) -> anyhow::Error {
    let section = &obj.sections[index];
    let target = &obj.sections[section.sh_link as usize];
    anyhow::anyhow!(
        "{}: SHF_LINK_ORDER section {} refers to excluded section {}",
        obj.name,
        String::from_utf8_lossy(obj.section_name(section)),
        String::from_utf8_lossy(obj.section_name(target))
    )
}

/// Where a script sends a section; ld's `/DISCARD/` takes its link-order sections too.
#[inline(always)]
pub fn script_placement<'a, const COMMON: bool>(
    claims: &mut Option<FileClaims<'a, '_>>,
    obj: &ObjectFile<'_>,
    index: usize,
    name: &[u8],
) -> Result<Option<Place<'a>>> {
    bald_layout_input_placement::place::<COMMON>(claims, obj, index, name)
}

/// Replacing scripts control priority ordering. INSERT and LLD OVERWRITE
/// leave unclaimed inputs under the built-in ordering rules.
#[inline(always)]
pub fn uses_default_init_priority(script: Option<&bald_script_sections::Sections>, placed: Option<Place<'_>>) -> bool {
    script.is_none_or(|script| !script.owns_init_priority()) && placed.is_none()
}

/// Precomputed per-file classification (pass A), outside layout so it overlaps resolution.
/// Reads parsed sections, COMDAT masks and --strip-debug, not resolution results.
/// Valid for one bin_sections call with empty deletions and unchanged masks.
/// GC and RISC-V relaxation invalidate it (callers pass None).
/// Code-only relaxation re-binning reuses a clone; packing applies deletions.
#[derive(Clone)]
pub struct PreClass<'link> {
    pub naming: OrphanNaming,
    pub per_file: Vec<PreFile<'link>>,
}

impl PreClass<'_> {
    /// Whether the pre-pass already proved `validate_lld` passes for these
    /// options: every file settled, and the files agree. The pre-pass saw
    /// only COMDAT masks, a subset of any later discard mask, and removing
    /// contributors cannot create a disagreement.
    pub fn contracts_agree(&self, par: &bald_par::Par, naming: OrphanNaming) -> bool {
        let same = |a: OrphanNaming| {
            (a.lld, a.relocatable, a.keep_text_prefix, a.merge_sections)
                == (naming.lld, naming.relocatable, naming.keep_text_prefix, naming.merge_sections)
        };
        if !naming.lld || !same(self.naming) {
            return false;
        }
        let Some(files) = self.per_file.iter().map(|file| file.contracts).collect::<Option<Vec<_>>>() else {
            return false;
        };
        bald_elf_section_contracts::agree(par, &files)
    }
}

/// One file's name-heavy classification. `active` is the compact stream of
/// (section index, class) records which survived the classification pre-pass.
#[derive(Clone, Copy)]
pub struct PreFile<'link> {
    pub active: ActiveSet<'link>,
    stack_exec: bool,
    /// Distinct (output name, script spec rank) pairs of this file, in
    /// first-use order; `PreSec::Place` entries index it. Without a script
    /// every rank is `ORPHAN` and this is just the names.
    pub names: &'link [(&'link [u8], ContribRank)],
    /// Init/fini-array contributors. GC pins these sections by name, so a
    /// list built before the mark remains valid afterwards.
    priority_secs: &'link [SectionId],
    /// SHF_LINK_ORDER sections (see `FileBin::link_order_secs`).
    link_order_secs: &'link [SectionId],
    /// GNU warning records found in the same section-name walk. The section
    /// identity lets the later pack step apply any GC-expanded discard mask.
    warning_secs: &'link [(SectionId, LinkWarning<'link>)],
    /// `-z keep-text-section-prefix`, for names the pack step recomputes.
    naming: OrphanNaming,
    /// LLD links without a script: this file's section contracts under the
    /// COMDAT masks, gathered while the walk had each header and name in
    /// cache. `None` when unsettled or not gathered.
    contracts: Option<&'link [NameKind<'link>]>,
}

fn retain_script_name<'script, 'link>(
    storage: &'link LinkStorage,
    retained: &mut rustc_hash::FxHashMap<&'script [u8], &'link [u8]>,
    name: &'script [u8],
) -> &'link [u8] {
    if let Some(&retained) = retained.get(name) {
        return retained;
    }
    let copy = storage.with_arena(|arena| arena.aligned_copy(name));
    retained.insert(name, copy);
    copy
}

/// Run the name-heavy classification pre-pass ahead of time (parallel per
/// file). ICF can require the prescan even below the parallel-binning cutoff.
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn classify_all<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    discarded: &[Option<Vec<bool>>],
    strip_debug: DebugOutput,
    (script, fragment): (Option<&bald_script_sections::Sections>, Option<&bald_script_sections::Sections>),
    naming: OrphanNaming,
    force: bool,
) -> Result<Option<PreClass<'link>>> {
    let total_sections: usize = files.iter().map(|o| o.sections.len()).sum();
    if !force && !bald_performance_policy::merge::PRODUCTION.parallel_bin(total_sections) {
        return Ok(None);
    }
    let walk = Walk { storage, strip_debug, naming, script, fragment };
    let per_file = par_collect_ok(
        par,
        par.iter(files).enumerate().map(|(fi, obj)| {
            let discarded = discarded[fi].as_deref();
            if obj.common_storage.is_some() {
                prepass_file::<true>(&walk, obj, discarded)
            } else {
                prepass_file::<false>(&walk, obj, discarded)
            }
        }),
    )?;
    Ok(Some(PreClass { per_file, naming }))
}

/// The name-heavy half of classify: decide each section's PreSec. Reads
/// only the parsed object, the COMDAT mask, and --strip-debug.
fn prepass_file<'link, const COMMON: bool>(
    walk: &Walk<'_, 'link>,
    obj: &ObjectFile<'link>,
    comdat_mask: Option<&[bool]>,
) -> Result<PreFile<'link>> {
    let Walk { storage, strip_debug, naming, script, .. } = *walk;
    const PACKED_SECTION_LIMIT: usize = 1 << 24;
    enum ActiveBuffer<'a> {
        Packed(&'a mut [u32]),
        Wide(&'a mut [u64]),
    }
    impl ActiveBuffer<'_> {
        fn push(&mut self, active_n: &mut usize, shndx: usize, class: PreSec) {
            let code = class.packed();
            match self {
                ActiveBuffer::Packed(buf) => buf[*active_n] = ((shndx as u32) << 8) | code as u32,
                ActiveBuffer::Wide(buf) => buf[*active_n] = ((shndx as u64) << 8) | code as u64,
            }
            *active_n += 1;
        }
    }
    let mut active_buf = storage.with_arena(|arena| {
        if obj.sections.len() <= PACKED_SECTION_LIMIT {
            ActiveBuffer::Packed(arena.slice_zeroed(obj.sections.len()))
        } else {
            ActiveBuffer::Wide(arena.slice_zeroed(obj.sections.len()))
        }
    });
    let mut active_n = 0usize;
    let mut stack_exec = false;
    let mut priority_secs: Vec<SectionId> = Vec::new();
    let mut link_order_secs: Vec<SectionId> = Vec::new();
    let mut warning_secs: Vec<(SectionId, LinkWarning<'link>)> = Vec::new();
    // Distinct output names of this file, in first-use order; Place
    // entries index it. A file rarely has more than a dozen.
    let mut onames: Vec<(&'link [u8], ContribRank)> = Vec::new();
    let mut oname_lookup = NameLookup::default();
    let mut script_names = rustc_hash::FxHashMap::default();
    let mut claims = bald_layout_input_placement::claims(script, obj);
    let ahead_on = prefetch_ahead();
    // Script names do not live for the link; those links validate later.
    let mut contracts = (naming.lld && script.is_none()).then(FileContracts::default);
    let contract_options = ContractOptions {
        script: None,
        relocatable: naming.relocatable,
        keep_text_prefix: naming.keep_text_prefix,
        merge_sections: naming.merge_sections,
        // Only stricter: a disagreement here leaves the verdict to `validate_lld`.
        unique: false,
    };
    // Parse-time hints decide ordinary sections without their headers.
    let hints = (naming.lld && script.is_none() && !naming.relocatable && obj.place_hints.len() == obj.sections.len())
        .then_some(obj.place_hints)
        .filter(|_| storage.section_hinter().is_some_and(|(keep, _)| *keep == naming.keep_text_prefix));
    // Per distinct hint (`bald_section_hints::key`): None until decided,
    // then the Place index, or None for a section left unplaced.
    let mut by_hint: [Option<Option<u8>>; bald_section_hints::KEYS] = [None; bald_section_hints::KEYS];
    let unhinted = |shndx: usize| hints.is_none_or(|hints| hints.get(shndx).is_none_or(|&hint| hint == 0));
    for (shndx, shdr) in obj.sections.iter().enumerate() {
        // Metadata has neither a placement hint nor an output contract.
        // Filter it before reading the discard mask or chasing future names.
        if !obj.sec_class[shndx].named() {
            continue;
        }
        // The parse touched these headers and names long ago: fetch the
        // header 16 sections ahead and, once it is cached, the name 8 ahead.
        // COMDAT losers', hinted and unnamed (metadata) sections' headers are
        // never read.
        if ahead_on
            && let Some(ahead) = obj.sections.get(shndx + 16)
            && obj.sec_class.get(shndx + 16).is_none_or(|class| class.named())
            && !comdat_mask.is_some_and(|m| m[shndx + 16])
            && unhinted(shndx + 16)
        {
            prefetch_read(ahead);
        }
        let discarded = comdat_mask.is_some_and(|m| m[shndx]);
        // A hint's verdict is a function of the hint alone: decide each
        // distinct hint once per file.
        if let Some(hints) = hints
            && !discarded
            && let Some(key) = bald_section_hints::key(hints[shndx])
            && let Some(verdict) = by_hint[key]
        {
            if let Some(place) = verdict {
                active_buf.push(&mut active_n, shndx, PreSec::Place(place));
            }
            continue;
        }
        if let Some(hinted) =
            hints.and_then(|hints| bald_section_hints::Hinted::of(hints[shndx])).filter(|_| !discarded)
        {
            debug_assert!(hint_agrees(obj, shndx, hinted, (strip_debug, naming), contract_options));
            if let Some(contracts) = &mut contracts {
                contracts.add(Contract::Kind(hinted.output, bald_elf_section_contracts::plain_kind(hinted.tls)));
            }
            let verdict = hinted.placed(strip_debug).then(|| {
                let ni = oname_lookup.intern(&mut onames, hinted.output, ContribRank::ORPHAN);
                if ni >= PLACE_OVERFLOW as usize { PLACE_OVERFLOW } else { ni as u8 }
            });
            if let Some(place) = verdict {
                active_buf.push(&mut active_n, shndx, PreSec::Place(place));
            }
            if let Some(key) = hints.and_then(|hints| bald_section_hints::key(hints[shndx])) {
                by_hint[key] = Some(verdict);
            }
            continue;
        }
        if ahead_on
            && let Some(ahead) = obj.sections.get(shndx + 8)
            && obj.sec_class.get(shndx + 8).is_some_and(|class| class.named())
            && !comdat_mask.is_some_and(|m| m[shndx + 8])
            && unhinted(shndx + 8)
            && let Some(name) = obj.shstrtab.get(ahead.sh_name as usize)
        {
            prefetch_read(name);
        }
        if let Some(contracts) = &mut contracts {
            contracts.add(contract(obj, shndx, discarded, contract_options));
        }
        if bald_elf_section_contracts::empty_arm_exidx(obj, shndx) {
            continue;
        }
        if discarded {
            // Record an executable-stack marker even when it is a COMDAT loser.
            const STACK: &[u8] = b".note.GNU-stack";
            if obj.sec_name_lens.get(shndx).is_none_or(|len| len.get().is_none_or(|len| len == STACK.len()))
                && shdr.sh_flags & SHF_EXECINSTR != 0
                && obj.section_name(shdr) == STACK
            {
                stack_exec = true;
            }
            continue;
        }
        // GC may still drop this section: `pack_file` refuses the survivors.
        if naming.lld && shdr.sh_flags & SHF_LINK_ORDER != 0 && excluded_final_metadata(obj, shndx, true).is_err() {
            link_order_secs.push(SectionId::from_usize_unchecked(shndx));
            continue;
        }
        let class = match walk.decide::<COMMON>(
            obj,
            shndx,
            &mut claims,
            &mut stack_exec,
            &mut script_names,
            &mut warning_secs,
        )? {
            Decision::Skip => continue,
            Decision::Merge => PreSec::Merge,
            Decision::Property => PreSec::Property,
            Decision::RiscvAttrs => PreSec::RiscvAttrs,
            Decision::EhFrame => PreSec::EhFrame,
            Decision::Place { name: oname, rank, priority } => {
                if priority {
                    priority_secs.push(SectionId::from_usize_unchecked(shndx));
                }
                if shdr.sh_flags & SHF_LINK_ORDER != 0 {
                    link_order_secs.push(SectionId::from_usize_unchecked(shndx));
                }
                let ni = oname_lookup.intern(&mut onames, oname, rank);
                PreSec::Place(if ni >= PLACE_OVERFLOW as usize { PLACE_OVERFLOW } else { ni as u8 })
            }
        };
        active_buf.push(&mut active_n, shndx, class);
    }
    let contracts = contracts.and_then(FileContracts::finish);
    let (names, link_order_secs, priority_secs, warning_secs, contracts) = storage.with_arena(|arena| {
        (
            &*arena.copy_slice(&onames),
            &*arena.copy_slice(&link_order_secs),
            &*arena.copy_slice(&priority_secs),
            &*arena.copy_slice(&warning_secs),
            contracts.map(|contracts| &*arena.copy_slice(&contracts)),
        )
    });
    let active = match active_buf {
        ActiveBuffer::Packed(buf) => ActiveSet::Packed(&buf[..active_n]),
        ActiveBuffer::Wide(buf) => ActiveSet::Wide(&buf[..active_n]),
    };
    Ok(PreFile { active, stack_exec, names, priority_secs, link_order_secs, warning_secs, naming, contracts })
}

/// The pre-pass's and serial walk's verdict on a named COMDAT survivor.
enum Decision<'link> {
    Skip,
    Merge,
    Property,
    RiscvAttrs,
    EhFrame,
    /// Placed whole under `name` at `rank`; `priority` sorts by init priority.
    Place {
        name: &'link [u8],
        rank: ContribRank,
        priority: bool,
    },
}

/// The inputs fixed for one file's walk.
#[derive(Clone, Copy)]
struct Walk<'script, 'link> {
    storage: &'link LinkStorage,
    strip_debug: DebugOutput,
    naming: OrphanNaming,
    script: Option<&'script bald_script_sections::Sections>,
    fragment: Option<&'script bald_script_sections::Sections>,
}

/// Both linkers place an orphan in an INSERTed (LLD: or OVERWRITE_SECTIONS)
/// description of its output name, so its strings merge in that description's
/// body, not the built-in one. Inputs that GNU ld's default script names join
/// its own statement.
#[inline]
pub fn inserted_host(lld: bool, script: Option<&bald_script_sections::Sections>, in_name: &[u8]) -> bool {
    script.is_some_and(|script| {
        if lld {
            script
                .output(bald_layout_bin_names::output_name(in_name))
                .is_some_and(|output| script.insert().is_some() || output.overwrite_orphan)
        } else {
            script.insert().is_some()
                && !script.default_precedes
                && !bald_layout_default_names::named_by_default_script(in_name)
                && script.output(in_name).is_some()
        }
    })
}

impl<'script, 'link> Walk<'script, 'link> {
    #[inline(always)]
    fn decide<const COMMON: bool>(
        self,
        obj: &ObjectFile<'link>,
        shndx: usize,
        claims: &mut Option<FileClaims<'script, '_>>,
        stack_exec: &mut bool,
        script_names: &mut rustc_hash::FxHashMap<&'script [u8], &'link [u8]>,
        warning_secs: &mut Vec<(SectionId, LinkWarning<'link>)>,
    ) -> Result<Decision<'link>> {
        let Walk { storage, strip_debug, naming, script, fragment } = self;
        let shdr = &obj.sections[shndx];
        if excluded_final_metadata(obj, shndx, naming.lld)?
            || bald_elf_section_contracts::discard_build_id(obj, shndx, false)
        {
            return Ok(Decision::Skip);
        }
        let Some(in_name) =
            classified_name(storage, obj, shndx, strip_debug, stack_exec, (naming, script), warning_secs)?
        else {
            return Ok(Decision::Skip);
        };
        if naming.discarded(obj, in_name) {
            return Ok(Decision::Skip);
        }
        // Where a script sends this section, asked once. `/DISCARD/`
        // outranks every special case below it, and a section a spec claims
        // is placed whole rather than merge-deduplicated (see the serial
        // walk for why).
        let placed = script_placement::<COMMON>(claims, obj, shndx, in_name)?;
        if placed == Some(Place::Discard) {
            // What a property note says of its object's code stays true.
            return Ok(if is_gnu_property_section(in_name) { Decision::Property } else { Decision::Skip });
        }
        let ordered = placed
            .is_none()
            .then(|| bald_layout_input_placement::ordering_fragment_name(fragment, obj, in_name, shdr.sh_flags))
            .flatten();
        let claimed = ordered.is_some() || matches!(placed, Some(bald_script_sections::Place::Into { .. }));
        // Under a replacing script, an orphan keeps its own name, which the
        // merge pipeline's built-in names would not: it is placed whole, as
        // the sections the script names are.
        Ok(
            if !claimed
                && naming.merge_sections
                && !naming.replacing_script
                && shdr.sh_flags & SHF_MERGE != 0
                && !inserted_host(naming.lld, script, in_name)
                && is_mergeable(shdr, obj.section_bytes(shndx)?, obj.relocation_count(shndx) != 0)
            {
                Decision::Merge
            } else if is_gnu_property_section(in_name) {
                Decision::Property
            } else if is_riscv_attributes_section(in_name, obj.e_machine) {
                Decision::RiscvAttrs
            } else if obj.is_eh_frame(in_name) {
                Decision::EhFrame
            } else {
                let (oname, rank) = match placed {
                    Some(bald_script_sections::Place::Into { name, rank, .. }) => {
                        (retain_script_name(storage, script_names, name), ContribRank::named(rank)?)
                    }
                    _ if ordered.is_some() => {
                        (retain_script_name(storage, script_names, ordered.unwrap()), ContribRank::ORPHAN)
                    }
                    _ => (
                        unclaimed_name::<COMMON>(obj, in_name, shdr, naming),
                        gnu_text::rank(script.is_none(), naming.lld, in_name)?,
                    ),
                };
                let priority = uses_default_init_priority(script, placed)
                    && bald_layout_bin_names::is_init_priority_output(oname, naming.lld);
                Decision::Place { name: oname, rank, priority }
            },
        )
    }
}

/// Whether the full classification decides `hinted`'s section as its hint.
fn hint_agrees(
    obj: &ObjectFile<'_>,
    shndx: usize,
    hinted: bald_section_hints::Hinted,
    (debug, naming): (DebugOutput, OrphanNaming),
    options: ContractOptions<'_>,
) -> bool {
    let (shdr, name) = (&obj.sections[shndx], obj.section_name(&obj.sections[shndx]));
    let contract = matches!(contract(obj, shndx, false, options), Contract::Kind(output, kind)
        if output == hinted.output && kind == bald_elf_section_contracts::plain_kind(hinted.tls));
    let placed = matches!(
        section_disposition_in(shdr, name, debug, WarningSections::for_input(true, true)),
        SectionDisposition::Placed
    );
    contract
        && placed == hinted.placed(debug)
        && obj.sec_class[shndx].named()
        && !excluded_final_metadata(obj, shndx, true).unwrap_or(true)
        && !bald_elf_section_contracts::discard_build_id(obj, shndx, false)
        && scripted_orphan_name(obj, name, shdr, naming) == hinted.output
        && shdr.sh_flags & (SHF_MERGE | SHF_LINK_ORDER) == 0
        && !obj.is_eh_frame(name)
}

/// Placement inputs shared by the preclassified and single-pass workers.
pub struct Packing<'script, 'link> {
    pub storage: &'link LinkStorage,
    pub script: Option<&'script bald_script_sections::Sections>,
    pub fragment: Option<&'script bald_script_sections::Sections>,
    pub deletions: &'script Deletions,
    pub incremental: bool,
}

#[inline]
fn allocate_bin<'link>(
    storage: &'link LinkStorage,
    len: usize,
    pre: Option<&PreFile<'link>>,
) -> (&'link mut [PackedClass], &'link mut FileBin<'link>) {
    storage.with_arena(|arena| {
        let classes = arena.slice_zeroed::<PackedClass>(len);
        let fb = unsafe {
            arena.boxed_borrowed(FileBin {
                classes: &mut [],
                active_secs: pre.map(|p| p.active),
                chunks: Chunks::new(),
                stack_exec: pre.is_some_and(|p| p.stack_exec),
                merge_secs: merges::FileMerges::pending(&[]),
                special_secs: &[],
                priority_secs: pre.map_or(&[], |p| p.priority_secs),
                link_order_secs: pre.map_or(&[], |p| p.link_order_secs),
                warning_secs: pre.map_or(&[], |p| p.warning_secs),
                first_eh_frame: None,
            })
        };
        (classes, fb)
    })
}

/// Pack precomputed classes with current discard masks; GC only adds drops.
/// Chunk keys use interned output names without decoding them again.
pub fn pack_file<'link>(
    packing: &Packing<'_, 'link>,
    file: FileId,
    obj: &ObjectFile<'link>,
    pre: PreFile<'link>,
    comdat_mask: Option<&[bool]>,
) -> Result<&'link mut FileBin<'link>> {
    let Packing { storage, script, fragment, deletions, incremental } = *packing;
    let PreFile { active, names, naming, .. } = pre;
    if naming.lld {
        for section in pre.link_order_secs {
            if !comdat_mask.is_some_and(|mask| mask[section.index()]) {
                excluded_final_metadata(obj, section.index(), true)?;
            }
        }
    }
    let (classes, fb) = allocate_bin(storage, obj.sections.len(), Some(&pre));
    // Few sections per file merge or are special: lists of exactly those,
    // not section-count buffers, which spread a file's pages out.
    let (mut merge, mut special) = (Vec::new(), Vec::new());
    let mut chunk_lookup = ChunkLookup::new(naming.lld, script.is_none());
    let mut claims = None;
    let ahead_on = prefetch_ahead();
    for (position, (shndx, p)) in active.iter().enumerate() {
        // A dropped section's header is never read: fetch only kept ones.
        if ahead_on
            && let Some(ahead) = active.section_at(position + 8)
            && !comdat_mask.is_some_and(|m| m.get(ahead).copied().unwrap_or(false))
        {
            for header in obj.sections.get(ahead..).unwrap_or_default().iter().take(2) {
                prefetch_read(header);
            }
        }
        if comdat_mask.is_some_and(|m| m[shndx]) {
            continue; // gc-sections addition; classes[shndx] stays Dropped
        }
        match p {
            PreSec::Merge => {
                classes[shndx] = PackedClass::new(SecClass::Merge(FileMergeId::from_usize_unchecked(merge.len())));
                merge.push(SectionId::from_usize_unchecked(shndx));
            }
            PreSec::Property => {
                classes[shndx] = PackedClass::new(SecClass::Property);
                special.push(SectionId::from_usize_unchecked(shndx));
            }
            PreSec::RiscvAttrs => {
                classes[shndx] = PackedClass::new(SecClass::RiscvAttrs);
                special.push(SectionId::from_usize_unchecked(shndx));
            }
            PreSec::EhFrame => {
                classes[shndx] = PackedClass::new(SecClass::EhFrame);
                let id = SectionId::from_usize_unchecked(shndx);
                if fb.first_eh_frame.is_none() {
                    fb.first_eh_frame = Some(id);
                } else {
                    special.push(id);
                }
            }
            PreSec::Place(ni) => {
                let (name, rank) = if ni == PLACE_OVERFLOW {
                    let raw = obj.section_name(&obj.sections[shndx]);
                    let in_name = decompressed_debug_name(storage, obj, shndx, raw).unwrap_or(raw);
                    let flags = obj.sections[shndx].sh_flags;
                    match script.and_then(|sc| match obj.common_storage {
                        Some(_) => bald_layout_bin_names::script_place::<true>(sc, obj, in_name, flags),
                        None => claims
                            .get_or_insert_with(|| FileClaims::new(sc, obj.origin.source(obj.name)))
                            .place(in_name, flags),
                    }) {
                        Some(bald_script_sections::Place::Into { name, rank, .. }) => {
                            (storage.with_arena(|arena| arena.aligned_copy(name)), ContribRank::named(rank)?)
                        }
                        _ if let Some(name) = bald_layout_input_placement::ordering_fragment_name(
                            fragment,
                            obj,
                            in_name,
                            obj.sections[shndx].sh_flags,
                        ) =>
                        {
                            (storage.retain(name.to_vec()).as_slice(), ContribRank::ORPHAN)
                        }
                        _ => (
                            unclaimed_name::<true>(obj, in_name, &obj.sections[shndx], naming),
                            gnu_text::rank(script.is_none(), naming.lld, in_name)?,
                        ),
                    }
                } else {
                    names[ni as usize]
                };
                classes[shndx] = pack_section(
                    &mut fb.chunks,
                    &mut chunk_lookup,
                    obj,
                    InputSectionId::new(file, SectionId::from_usize_unchecked(shndx)),
                    (name, rank),
                    deletions,
                    incremental,
                )?;
            }
        }
    }
    fb.classes = classes;
    (fb.merge_secs, fb.special_secs) =
        storage.with_arena(|arena| (merges::FileMerges::pending(arena.copy_slice(&merge)), arena.copy_slice(&special)));
    Ok(fb)
}

// Binning rewrites a file's class table into its placements in place.
const _: () = core::assert!(
    size_of::<Placement>() == size_of::<PackedClass>() && align_of::<Placement>() == align_of::<PackedClass>()
);

pub struct FileBin<'link> {
    pub classes: &'link mut [PackedClass],
    /// Compact classification stream from `PreClass`. When present, the
    /// placement scatter can leave the pre-filled Dropped entries alone and
    /// visit only sections which classification said could be placed.
    pub active_secs: Option<ActiveSet<'link>>,
    pub chunks: Chunks<'link>,
    pub stack_exec: bool,
    /// Section indices classified Merge / Property / RiscvAttrs, so the
    /// serial fold visits them directly.
    pub merge_secs: merges::FileMerges<'link>,
    pub special_secs: &'link [SectionId],
    /// Init/fini-array contributors compacted during classification.
    pub priority_secs: &'link [SectionId],
    /// Sections with SHF_LINK_ORDER: their output order has to follow the
    /// order of the sections they point at, so layout needs to know which
    /// they are.
    pub link_order_secs: &'link [SectionId],
    /// Warning records discovered during classification, paired with their
    /// section so a preclassified file can be filtered by the final mask.
    pub warning_secs: &'link [(SectionId, LinkWarning<'link>)],
    /// The common single unwind input stays inline. Later ones join special_secs.
    pub first_eh_frame: Option<SectionId>,
}

/// Classify one file's sections and pack its placed sections into per-output-
/// name chunks. Pure per-file work — runs in parallel across files.
pub fn classify_file<'link>(
    packing: &Packing<'_, 'link>,
    file: FileId,
    obj: &ObjectFile<'link>,
    comdat_mask: Option<&[bool]>,
    strip_debug: DebugOutput,
    naming: OrphanNaming,
) -> Result<&'link mut FileBin<'link>> {
    if obj.common_storage.is_some() {
        classify_file_impl::<true>(packing, file, obj, comdat_mask, strip_debug, naming)
    } else {
        classify_file_impl::<false>(packing, file, obj, comdat_mask, strip_debug, naming)
    }
}

fn classify_file_impl<'link, const COMMON: bool>(
    packing: &Packing<'_, 'link>,
    file: FileId,
    obj: &ObjectFile<'link>,
    comdat_mask: Option<&[bool]>,
    strip_debug: DebugOutput,
    naming: OrphanNaming,
) -> Result<&'link mut FileBin<'link>> {
    let Packing { storage, script, fragment, deletions, incremental } = *packing;
    let (classes, fb) = allocate_bin(storage, obj.sections.len(), None);
    let mut claims = bald_layout_input_placement::claims(script, obj);
    let mut script_names = rustc_hash::FxHashMap::default();
    // Few sections per file merge or are special: lists of exactly those,
    // not section-count buffers, which spread a file's pages out.
    let (mut merge, mut special) = (Vec::new(), Vec::new());
    let mut priority_secs: Vec<SectionId> = Vec::new();
    let mut link_order_secs: Vec<SectionId> = Vec::new();
    let mut warning_secs: Vec<(SectionId, LinkWarning<'link>)> = Vec::new();
    let mut chunk_lookup = ChunkLookup::new(naming.lld, script.is_none());
    let walk = Walk { storage, strip_debug, naming, script, fragment };
    for (shndx, shdr) in obj.sections.iter().enumerate() {
        if !obj.sec_class[shndx].named() || bald_elf_section_contracts::empty_arm_exidx(obj, shndx) {
            continue;
        }
        if comdat_mask.is_some_and(|m| m[shndx]) {
            if shdr.sh_flags & SHF_EXECINSTR != 0 && obj.section_name(shdr) == b".note.GNU-stack" {
                fb.stack_exec = true;
            }
            continue;
        }
        let decision =
            walk.decide::<COMMON>(obj, shndx, &mut claims, &mut fb.stack_exec, &mut script_names, &mut warning_secs)?;
        let (name, rank) = match decision {
            Decision::Skip => continue,
            Decision::Merge => {
                classes[shndx] = PackedClass::new(SecClass::Merge(FileMergeId::from_usize_unchecked(merge.len())));
                merge.push(SectionId::from_usize_unchecked(shndx));
                continue;
            }
            Decision::Property | Decision::RiscvAttrs => {
                let class =
                    if matches!(decision, Decision::Property) { SecClass::Property } else { SecClass::RiscvAttrs };
                classes[shndx] = PackedClass::new(class);
                special.push(SectionId::from_usize_unchecked(shndx));
                continue;
            }
            Decision::EhFrame => {
                classes[shndx] = PackedClass::new(SecClass::EhFrame);
                let id = SectionId::from_usize_unchecked(shndx);
                if fb.first_eh_frame.is_none() {
                    fb.first_eh_frame = Some(id);
                } else {
                    special.push(id);
                }
                continue;
            }
            Decision::Place { name, rank, priority } => {
                if priority {
                    priority_secs.push(SectionId::from_usize_unchecked(shndx));
                }
                (name, rank)
            }
        };
        if shdr.sh_flags & SHF_LINK_ORDER != 0 {
            link_order_secs.push(SectionId::from_usize_unchecked(shndx));
        }
        classes[shndx] = pack_section(
            &mut fb.chunks,
            &mut chunk_lookup,
            obj,
            InputSectionId::new(file, SectionId::from_usize_unchecked(shndx)),
            (name, rank),
            deletions,
            incremental,
        )?;
    }
    fb.classes = classes;
    (fb.merge_secs, fb.special_secs) =
        storage.with_arena(|arena| (merges::FileMerges::pending(arena.copy_slice(&merge)), arena.copy_slice(&special)));
    storage.with_arena(|arena| {
        fb.priority_secs = arena.copy_slice(&priority_secs);
        fb.warning_secs = arena.copy_slice(&warning_secs);
        fb.link_order_secs = arena.copy_slice(&link_order_secs);
    });
    Ok(fb)
}

/// Lay one placed section out in its file's chunk for `(name, rank)`.
#[inline(always)]
fn pack_section<'link>(
    chunks: &mut Chunks<'link>,
    lookup: &mut ChunkLookup<'link>,
    obj: &ObjectFile<'link>,
    section: InputSectionId,
    (name, rank): NameKey<'link>,
    deletions: &Deletions,
    incremental: bool,
) -> Result<PackedClass> {
    let shndx = section.section().index();
    let shdr = &obj.sections[shndx];
    let (sec_size, align) = obj.section_geometry(shndx);
    let sec_size = sec_size - deletions.total(section);
    let Some(align) = Pow2Alignment::new(align) else {
        bail!("{}: section alignment {} is not a power of two", obj.name, align);
    };
    // LLD chunk keys only separate notes, so the folded type never regroups sections.
    let folded = bald_layout_bin_names::FoldedSection::classify(
        name,
        || obj.section_name(shdr),
        shdr.sh_type,
        lookup.lld() && rank.spec().is_none(),
    );
    let private = if lookup.lld() { bald_layout_bin_chunks::PRIVATE_FLAGS } else { 0 };
    let wx = shdr.sh_flags
        & (SHF_ALLOC
            | SHF_WRITE
            | SHF_EXECINSTR
            | SHF_TLS
            | SHF_MERGE
            | private
            | if obj.e_machine == bald_elf_types::EM_X86_64 { 0x1000_0000 } else { 0 });
    let advance = if incremental && incremental_pad_eligible(shdr.sh_type, shdr.sh_flags, name) {
        incremental_slot(sec_size)
    } else {
        sec_size
    };
    let input = Input { section: folded, rank, flags: shdr.sh_flags, wx, align, advance };
    let (chunk, rel) = lookup.place(chunks, input, shndx + 1, obj.sections.len()).map_err(|refused| match refused {
        Refused::Tls(chunk) => bald_elf_section_contracts::tls_mismatch(chunks.as_slice()[chunk].name()),
        Refused::Overflow(reason) => anyhow::Error::msg(reason),
    })?;
    if chunk >= PackedClass::MAX_CHUNKS {
        return Err(bald_error::unsupported(format!("{}: too many distinct output sections in one object", obj.name)));
    }
    Ok(PackedClass::new(SecClass::Normal { chunk: ChunkId::from_usize_unchecked(chunk), rel }))
}
