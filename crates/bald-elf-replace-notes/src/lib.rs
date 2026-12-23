//! GNU note identities and machine-specific re-placement metadata policy.
use bald_elf_replace_elf::{Elf, u32_at};
use rustc_hash::FxHashMap;

/// Why an edit's metadata keeps it from being patched in.
#[derive(Debug)]
pub enum Refusal {
    /// The edit's GNU properties do not merge into the image's; a full
    /// property verification may still accept them.
    GnuProperties,
    Other(String),
}
impl From<String> for Refusal {
    fn from(reason: String) -> Self {
        Refusal::Other(reason)
    }
}
impl From<&str> for Refusal {
    fn from(reason: &str) -> Self {
        Refusal::Other(reason.into())
    }
}
impl From<Refusal> for String {
    fn from(refusal: Refusal) -> Self {
        match refusal {
            Refusal::GnuProperties => GNU_PROPERTIES.into(),
            Refusal::Other(reason) => reason,
        }
    }
}
/// What a [`Refusal::GnuProperties`] reports.
pub const GNU_PROPERTIES: &str = "changed GNU properties need a full link";

pub fn notes(object: &Elf<'_>) -> u64 {
    let loaded = |(i, section): (usize, &bald_elf_replace_elf::Section)| {
        (section.kind == bald_elf_types::SHT_NOTE && section.flags & bald_elf_types::SHF_ALLOC != 0)
            .then(|| object.bytes(i).unwrap_or_default())
    };
    let unpatched = uncopied(object).is_some() || own_table(object);
    bald_input_fingerprint::notes(object.sections.iter().enumerate().filter_map(loaded), unpatched)
}

/// The first section of `object` that no patch writes
/// (`bald_elf64_view::uncopied`).
pub fn uncopied<'a>(object: &Elf<'a>) -> Option<&'a [u8]> {
    object.sections.iter().enumerate().find_map(|(i, section)| {
        let name = object.section_name(i).unwrap_or_default();
        bald_elf64_view::uncopied::uncopied(section.kind, section.flags, section.size, name).then_some(name)
    })
}

/// Whether `object` has entries in a table of the program's own, whose
/// places in the image a patch does not keep.
fn own_table(object: &Elf<'_>) -> bool {
    bald_elf64_view::Elf64View::parse(object.data).is_ok_and(|view| bald_elf64_view::own_tables::any(view, object.data))
}

/// Fail if a patch would leave out, or leave stale, what `object` has or,
/// by the hash of its [`notes`], `had` in a section no patch writes.
/// Nor does a patch keep code next to what it runs on into.
pub fn check_uncopied(object: &Elf<'_>, had: Option<u64>) -> Result<(), String> {
    if bald_elf64_view::runs_on::any(object.data) {
        return Err("its code runs on into the next section".into());
    }
    if own_table(object) {
        return Err("it has entries in a table that is ordered by its place in the image".into());
    }
    match uncopied(object) {
        Some(name) => Err(format!("{} is written by full links only", String::from_utf8_lossy(name))),
        None if had.is_some_and(|notes| notes & 1 != 0) => {
            Err("the object had a section that only full links write".into())
        }
        None => Ok(()),
    }
}

/// Whether the code before `address` runs on into what is there,
/// which a patch must then leave in place.
pub fn runs_into(image: &Elf<'_>, address: u64) -> bool {
    const LAST: u64 = 16;
    let before = |section: &&bald_elf_replace_elf::Section| {
        section.flags & bald_elf_types::SHF_EXECINSTR != 0
            && section.addr < address
            && address - section.addr <= section.size
    };
    image.sections.iter().find(before).is_some_and(|section| {
        let first = section.addr.max(address.saturating_sub(LAST));
        let code = image.offset_of(first).and_then(|at| {
            let at = usize::try_from(at).ok()?;
            image.data.get(at..at.checked_add((address - first) as usize)?)
        });
        code.is_some_and(|code| bald_elf64_view::runs_on::surely(image.header.machine, code))
    })
}

/// Each property type and its payload.
pub fn properties<'a>(elf: &Elf<'a>) -> Result<FxHashMap<u32, &'a [u8]>, String> {
    let Some(i) = elf.find(b".note.gnu.property") else {
        return Ok(FxHashMap::default());
    };
    let bytes = elf.bytes(i).ok_or("a GNU property note is malformed")?;
    let align = elf.sections[i].align;
    Ok(bald_elf_property_read::read::<false>(bytes, false, align, |_, _| true)?.into_iter().collect())
}

/// Whether a full link merging an object of properties `object` into an
/// output of properties `output` leaves the output's as they are. x86
/// features every input must have (IBT, SHSTK) stay on only if the object
/// has them; ones any input may need must already be on. A property only
/// some inputs record may differ; any other must match. So must AArch64's
/// features (BTI, PAC, GCS), which every input must have too: an object
/// with one the output lacks may have been the last without it.
pub fn merges_into(object: &FxHashMap<u32, &[u8]>, output: &FxHashMap<u32, &[u8]>, aarch64: bool, new: bool) -> bool {
    let word = |data: Option<&&[u8]>| data.and_then(|d| u32_at(d, 0)).unwrap_or(0);
    let kinds = object.keys().chain(output.keys());
    kinds.copied().all(|kind| {
        let (mine, all) = (word(object.get(&kind)), word(output.get(&kind)));
        match kind {
            // GNU_PROPERTY_AARCH64_FEATURE_1_AND
            0xc000_0000 if aarch64 => mine == all,
            // The x86 ranges below are other properties on AArch64.
            0xc000_0000..=0xdfff_ffff if aarch64 => object.get(&kind) == output.get(&kind),
            // GNU_PROPERTY_X86_UINT32_AND (IBT, SHSTK), which every input
            // must have, and GNU_PROPERTY_X86_UINT32_OR and
            // GNU_PROPERTY_1_NEEDED, which any input may ask for: the kernel
            // and the loader act on both. An object new to the link takes
            // nothing away: it must have the features the image has, and
            // ask for no more than the image does. One the image had with
            // other notes may have been the one input without a feature,
            // or the one that needed a level, and what its notes were is
            // not known: only its having exactly what the image has leaves
            // the image's what a full link would merge.
            0xc000_0002..=0xc000_7fff if new => all & !mine == 0 && (output.contains_key(&kind) || mine == 0),
            0xc000_8000..=0xc000_ffff | 0xb000_8000..=0xb000_ffff if new => mine & !all == 0,
            0xc000_0002..=0xc000_7fff | 0xc000_8000..=0xc000_ffff | 0xb000_8000..=0xb000_ffff => mine == all,
            // GNU_PROPERTY_X86_UINT32_OR_AND: recorded when every input has it.
            0xc001_0000..=0xc001_7fff => {
                !output.contains_key(&kind) || (object.contains_key(&kind) && mine & !all == 0)
            }
            _ => object.get(&kind) == output.get(&kind),
        }
    })
}

#[derive(Debug)]
pub enum Verified {
    Unchecked,
    Remerged,
    SelectedStatic(rustc_hash::FxHashSet<(usize, usize)>),
}

/// Check an edit's process properties and executable-stack contract.
pub fn check(output: &Elf<'_>, object: &Elf<'_>, had: Option<u64>, verified: &Verified) -> Result<(), Refusal> {
    if !object.sections.iter().any(|s| s.flags & bald_elf_types::SHF_ALLOC != 0) {
        return Ok(());
    }
    let selected = matches!(verified, Verified::SelectedStatic(inputs) if inputs.contains(&(object.data.as_ptr() as usize, object.data.len())));
    if !selected && had != Some(notes(object)) {
        let (mine, all) = (properties(object)?, properties(output)?);
        let aarch64 = output.header.machine == bald_elf_types::EM_AARCH64;
        // Exact contributions suffice without walking other inputs. On x86,
        // a complete unchanged aggregate can also prove the original subset
        // rule safe; the architecture-specific AArch64 feature rule stays strict.
        if !merges_into(&mine, &all, aarch64, had.is_none())
            && !(matches!(verified, Verified::Remerged) && !aarch64 && merges_into(&mine, &all, false, true))
        {
            return Err(Refusal::GnuProperties);
        }
    }
    let stack = object.find(b".note.GNU-stack").map(|i| object.sections[i]);
    let output = output.segments.iter().find(|s| s.kind == 0x6474e551);
    if let (Some(stack), Some(output)) = (stack, output)
        && (stack.flags & bald_elf_types::SHF_EXECINSTR != 0) == (output.flags & bald_elf_types::PF_X != 0)
    {
        return Ok(());
    }
    Err("changed stack policy needs a full link".into())
}

/// Every recomputed property must retain the image's original payload.
pub fn verify(output: &Elf<'_>, merged: &[(u32, Vec<u8>)]) -> Result<(), String> {
    let old = properties(output)?;
    if old.len() != merged.len() || merged.iter().any(|(kind, data)| old.get(kind).copied() != Some(data.as_slice())) {
        return Err(GNU_PROPERTIES.into());
    }
    Ok(())
}
