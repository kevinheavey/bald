#![forbid(clippy::pub_use)]
use anyhow::{Result, bail};
use bald_elf_types::{
    SHF_ALLOC, SHF_LINK_ORDER, SHF_MERGE, SHF_TLS, SHF_WRITE, SHT_NOBITS, SHT_NOTE, SHT_PROGBITS, SHT_X86_64_UNWIND,
};
use bald_input_types::{FileRef, ObjectFile};
use bald_script_claim::Claim;
use bald_script_sections::{Place, Sections};
use rustc_hash::FxHashMap;

/// Build IDs describe the output that generated them. Only GNU partial
/// links retain input IDs, even when a script explicitly claims the section.
#[inline(always)]
pub fn discard_build_id(object: &ObjectFile<'_>, index: usize, gnu_partial: bool) -> bool {
    !gnu_partial
        && object.sections[index].sh_type == SHT_NOTE
        && object.section_name(&object.sections[index]) == b".note.gnu.build-id"
}

/// A TLS mismatch makes ordinary variables alias template or unrelated storage.
/// Call from the existing flag folds, before their OR erases the mismatch.
#[cold]
#[inline(never)]
pub fn tls_mismatch(name: &[u8]) -> anyhow::Error {
    anyhow::anyhow!(
        "incompatible section flags for {}: TLS and non-TLS inputs cannot share storage",
        String::from_utf8_lossy(name)
    )
}

/// LLD's section-type contracts. Both frontends check TLS flags during packing.
#[expect(clippy::too_many_arguments, reason = "the contracts' inputs and the Par their scan runs on")]
pub fn validate_lld(
    par: &bald_par::Par,
    files: &[FileRef<'_>],
    discarded: &[Option<Vec<bool>>],
    script: Option<&Sections>,
    relocatable: bool,
    keep_text_prefix: bool,
    merge_sections: bool,
    unique: bool,
    diagnostics: Option<&bald_args_diagnostics::Diagnostics>,
) -> Result<()> {
    // Plain PROGBITS/NOBITS contributors are mutually compatible. Keep
    // ordinary links out of the indexed validation path entirely.
    use rayon::prelude::*;
    if !par.iter(files).any(|file| {
        file.sections.iter().any(|section| {
            section.sh_flags & (SHF_TLS | SHF_MERGE | SHF_LINK_ORDER) != 0
                || section.sh_type >= 0x6000_0000 && !bald_layout_bin_names::name_irrelevant_type(section.sh_type)
        })
    }) {
        return Ok(());
    }
    let options = ContractOptions { script, relocatable, keep_text_prefix, merge_sections, unique };
    if compatible(par, files, discarded, options) {
        return Ok(());
    }
    let mut seen = FxHashMap::default();
    for (fi, file) in files.iter().enumerate() {
        for (si, section) in file.sections.iter().enumerate() {
            if discarded[fi].as_ref().is_some_and(|mask| mask[si]) {
                continue;
            }
            let name = match contribution(file, si, options) {
                Contribution::Skip => continue,
                Contribution::Output(name) => name,
                Contribution::WritableMerge => bail!(
                    "{}: ({}): writable SHF_MERGE section is not supported",
                    file.name,
                    String::from_utf8_lossy(file.section_name(section))
                ),
                Contribution::InvalidLinkOrder => bail!(
                    "a section {} with SHF_LINK_ORDER should not refer a non-regular section: {}:({})",
                    String::from_utf8_lossy(file.section_name(section)),
                    file.name,
                    String::from_utf8_lossy(file.section_name(&file.sections[section.sh_link as usize]))
                ),
            };
            if let Some(&(flags, kind)) = seen.get(name) {
                if (flags ^ section.sh_flags) & SHF_TLS != 0 {
                    bail!("{}: incompatible section flags for {}", file.name, String::from_utf8_lossy(name));
                }
                if !types_compatible(kind, section.sh_type) {
                    if !diagnostics.is_none_or(bald_args_diagnostics::Diagnostics::recovering_errors) {
                        bail!("{}: section type mismatch for {}", file.name, String::from_utf8_lossy(name));
                    }
                    if let Some(diagnostics) = diagnostics {
                        diagnostics.warn(format_args!(
                            "{}: section type mismatch for {}",
                            file.name,
                            String::from_utf8_lossy(name)
                        ));
                    }
                }
            } else {
                seen.insert(name, (section.sh_flags, section.sh_type));
            }
        }
    }
    Ok(())
}

/// Each output name's (TLS flag, type class): every contributor must agree.
type OutputKinds<'a> = FxHashMap<&'a [u8], (u64, u64)>;

/// The kind of a PROGBITS or NOBITS section with `tls` (its `SHF_TLS` bit).
pub fn plain_kind(tls: u64) -> (u64, u64) {
    (tls, class(bald_elf_types::SHT_PROGBITS))
}

fn class(kind: u32) -> u64 {
    if can_merge(kind) { 1 << 32 } else { u64::from(kind) }
}

/// Record `name`'s kind, or `false` when it disagrees with the recorded one.
fn add<'a>(names: &mut OutputKinds<'a>, name: &'a [u8], kind: (u64, u64)) -> bool {
    *names.entry(name).or_insert(kind) == kind
}

/// An output name and the (TLS flag, type class) its contributors share.
pub type NameKind<'a> = (&'a [u8], (u64, u64));

/// One section's part in `validate_lld`'s agreement: nothing, an outright
/// rejection, or its output name and (TLS flag, type class).
pub enum Contract<'a> {
    Skip,
    Reject,
    Kind(&'a [u8], (u64, u64)),
}

/// The options `validate_lld` checks sections under.
#[derive(Clone, Copy)]
pub struct ContractOptions<'s> {
    pub script: Option<&'s Sections>,
    pub relocatable: bool,
    pub keep_text_prefix: bool,
    pub merge_sections: bool,
    /// `--unique`: an orphan shares its output section with no other input.
    pub unique: bool,
}

/// Section `si`'s contract. `discarded` is its current discard bit. With a
/// discard mask that only grows, a rejected or disagreeing superset is the
/// only way a later, smaller set can fail: dropping contributors never
/// creates a disagreement.
#[inline(always)]
pub fn contract<'a>(file: &ObjectFile<'a>, si: usize, discarded: bool, options: ContractOptions<'a>) -> Contract<'a> {
    // COMDAT losers and metadata sections need no header or name lookup.
    if discarded || file.sec_class.len() == file.sections.len() && !file.sec_class[si].named() {
        return Contract::Skip;
    }
    match contribution(file, si, options) {
        Contribution::Skip => Contract::Skip,
        Contribution::WritableMerge | Contribution::InvalidLinkOrder => Contract::Reject,
        Contribution::Output(name) => {
            let section = &file.sections[si];
            Contract::Kind(name, (section.sh_flags & SHF_TLS, class(section.sh_type)))
        }
    }
}

enum Contribution<'a> {
    Skip,
    Output(&'a [u8]),
    WritableMerge,
    InvalidLinkOrder,
}

/// The parallel check needs only a verdict. The serial retry needs the
/// original rejection reason, in input order, before script placement.
#[inline(always)]
fn contribution<'a>(file: &ObjectFile<'a>, si: usize, options: ContractOptions<'a>) -> Contribution<'a> {
    let ContractOptions { script, relocatable, keep_text_prefix, merge_sections, unique } = options;
    let section = &file.sections[si];
    if bald_layout_bin_names::name_irrelevant_type(section.sh_type) {
        return Contribution::Skip;
    }
    let name = file.section_name(section);
    // LLD drops every `.note.GNU-stack`, whatever its type, before it
    // compares types. Only an unusual type can disagree with the others.
    if section.sh_type >= 0x6000_0000 && name == b".note.GNU-stack" {
        return Contribution::Skip;
    }
    if !relocatable && section.sh_flags & (SHF_WRITE | SHF_LINK_ORDER) != 0 {
        // A partial link passes a writable SHF_MERGE section on (LLD #211500).
        if merge_sections
            && section.sh_size != 0
            && section.sh_entsize != 0
            && section.sh_flags & (SHF_MERGE | SHF_WRITE) == SHF_MERGE | SHF_WRITE
        {
            return Contribution::WritableMerge;
        }
        if section.sh_flags & SHF_LINK_ORDER != 0
            && let Some(target) = file.sections.get(section.sh_link as usize)
            && (merge_sections && target.sh_size != 0 && target.sh_entsize != 0 && target.sh_flags & SHF_MERGE != 0
                || bald_layout_bin_names::is_eh_frame_section(file.section_name(target)))
        {
            return Contribution::InvalidLinkOrder;
        }
    }
    match script.and_then(|script| script.place(file.origin.source(file.name), name, section.sh_flags)) {
        Some(Place::Discard) => Contribution::Skip,
        Some(Place::Into { name, .. }) => Contribution::Output(name),
        None if unique => Contribution::Skip,
        None if !relocatable => {
            Contribution::Output(bald_layout_bin_names::orphan_output_name(file.name, name, keep_text_prefix, true))
        }
        None => Contribution::Output(name),
    }
}

/// One file's distinct (output name, kind) pairs, or `None` once a section
/// was rejected, two disagreed, or more than `LIMIT` names appeared (then
/// the caller runs the full check). A file contributes to a dozen names.
#[derive(Default)]
pub struct FileContracts<'a> {
    names: Vec<NameKind<'a>>,
    unsettled: bool,
}

impl<'a> FileContracts<'a> {
    const LIMIT: usize = 32;

    #[inline(always)]
    pub fn add(&mut self, contract: Contract<'a>) {
        let (name, kind) = match contract {
            Contract::Skip => return,
            Contract::Reject => {
                self.unsettled = true;
                return;
            }
            Contract::Kind(name, kind) => (name, kind),
        };
        if self.unsettled {
            return;
        }
        // Built-in names are static, so the pointer usually matches.
        let same = |known: &[u8]| std::ptr::eq(known, name) || known == name;
        match self.names.iter().find(|(known, _)| same(known)) {
            Some(&(_, known)) => self.unsettled |= known != kind,
            None if self.names.len() < Self::LIMIT => self.names.push((name, kind)),
            None => self.unsettled = true,
        }
    }

    pub fn finish(self) -> Option<Vec<NameKind<'a>>> {
        (!self.unsettled).then_some(self.names)
    }
}

/// Whether the workers' maps agree with each other. A partial link that
/// keeps its inputs' section names has hundreds of thousands of them, so
/// large maps are compared shard by shard.
fn maps_agree(par: &bald_par::Par, maps: Vec<OutputKinds<'_>>) -> bool {
    use rayon::prelude::*;
    use std::hash::BuildHasher;
    const SHARDS: usize = 64;
    fn agree<'a>(mut pairs: impl Iterator<Item = NameKind<'a>>) -> bool {
        let mut names = OutputKinds::default();
        pairs.all(|(name, kind)| add(&mut names, name, kind))
    }
    if maps.len() < 2 {
        return true;
    }
    if maps.iter().map(|map| map.len()).sum::<usize>() < 1 << 13 {
        return agree(maps.into_iter().flatten());
    }
    let split: Vec<_> = (par.into_iter(maps))
        .map(|map| {
            let mut shards = vec![Vec::<NameKind<'_>>::new(); SHARDS];
            for (name, kind) in map {
                let hash = rustc_hash::FxBuildHasher.hash_one(name);
                shards[(hash >> 32) as usize % SHARDS].push((name, kind));
            }
            shards
        })
        .collect();
    par.into_iter(0..SHARDS).all(|shard| agree(split.iter().flat_map(|shards| shards[shard].iter().copied())))
}

/// Whether every file's pairs agree across files: then `validate_lld` over
/// the same sections, or any subset of them, rejects nothing.
pub fn agree(par: &bald_par::Par, files: &[&[NameKind<'_>]]) -> bool {
    use rayon::prelude::*;
    par.iter(files)
        .try_fold(OutputKinds::default, |mut names, file| {
            file.iter().all(|&(name, kind)| add(&mut names, name, kind)).then_some(names)
        })
        .collect::<Option<Vec<_>>>()
        .is_some_and(|maps| maps_agree(par, maps))
}

/// Whether `validate_lld` finds nothing to reject, decided in parallel.
/// A pair is compatible with a name's first contributor exactly when both
/// share its TLS flag and type class, an equivalence, so workers fold
/// files in any order and agree when merged. The serial walk runs only
/// when something fails, to report the same first error.
fn compatible(
    par: &bald_par::Par,
    files: &[FileRef<'_>],
    discarded: &[Option<Vec<bool>>],
    options: ContractOptions<'_>,
) -> bool {
    use rayon::prelude::*;
    (par.iter(files).enumerate())
        .try_fold(OutputKinds::default, move |mut names, (fi, file)| {
            let mask = discarded[fi].as_deref();
            for si in 0..file.sections.len() {
                match contract(file, si, mask.is_some_and(|mask| mask[si]), options) {
                    Contract::Skip => {}
                    Contract::Reject => return None,
                    Contract::Kind(name, kind) => {
                        if !add(&mut names, name, kind) {
                            return None;
                        }
                    }
                }
            }
            Some(names)
        })
        .collect::<Option<Vec<_>>>()
        .is_some_and(|maps| maps_agree(par, maps))
}

/// A zero-length ARM code section contributes no EHABI coverage.
#[inline(always)]
pub fn empty_arm_exidx(obj: &ObjectFile<'_>, index: usize) -> bool {
    // The machine first: elsewhere the (possibly COMDAT-losing) header stays unread.
    obj.e_machine == bald_elf_types::EM_ARM && {
        let section = &obj.sections[index];
        section.sh_type == 0x7000_0001
            && obj.sections.get(section.sh_link as usize).is_some_and(|code| code.sh_size == 0)
    }
}

/// An LLD image base bounds every allocated section in the built-in layout.
pub fn validate_image_base(
    sections: &[bald_layout_merge_types::OutputSection],
    order: &[bald_layout_merge_types::OutputSectionId],
    base: u64,
) -> Result<()> {
    for section in order.iter().map(|id| &sections[*id]) {
        if section.flags & SHF_ALLOC != 0 && section.size != 0 && section.addr < base {
            bail!(
                "section '{}' address ({:#x}) is smaller than image base ({base:#x}); specify --image-base",
                String::from_utf8_lossy(&section.name),
                section.addr
            );
        }
    }
    Ok(())
}

/// LLD permits differing regular section types only within its PROGBITS class.
pub fn types_compatible(left: u32, right: u32) -> bool {
    left == right || can_merge(left) && can_merge(right)
}

fn can_merge(kind: u32) -> bool {
    matches!(
        kind,
        SHT_PROGBITS
            | SHT_NOBITS
            | SHT_NOTE
            | SHT_X86_64_UNWIND
            | bald_elf_types::SHT_INIT_ARRAY
            | bald_elf_types::SHT_FINI_ARRAY
            | bald_elf_types::SHT_PREINIT_ARRAY
    )
}
