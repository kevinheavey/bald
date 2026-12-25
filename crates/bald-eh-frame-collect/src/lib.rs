//! The records of `.eh_frame`: what stays of one input section ([`walk`]), and what a small link keeps of all of them.
//! `clanker-docs/aeneas.md` lists what is proved here.
use anyhow::Result;
use bald_eh_frame_runs::cies;
use bald_error::implementation::{missing, missing_message};
use bald_input_types::InputSectionId;
use bald_layout_script_types::{EhFrameFragmentId, EhFrames, Frag, FragKind};
use rustc_hash::FxHashMap;
pub mod parallel;
pub mod walk;
pub fn cie_fragment(rec: &Rec) -> FragKind {
    let relative_at = if rec.kind == RecKind::RelativeCie { u32::MAX } else { 0 };
    FragKind::Cie { relative_at }
}
#[derive(Clone, Copy)]
pub struct CieIndex(pub u32);
#[derive(Clone, Copy)]
struct RecordIndex(u32);
#[derive(Clone, Copy)]
struct CachedCie {
    key: CieIndex,
    encoding: u8,
    relative: bool,
}
/// One 16-byte input record. Keep CIE keys separate until cross-section deduplication.
pub struct Rec {
    pub in_off: u32,
    pub len: u32,
    /// Index into the sparse CIE-key array: this CIE, or an FDE's owner.
    pub payload: CieIndex,
    /// FDE pointer encoding, parsed once at its CIE.
    pub pc_enc: u8,
    pub kind: RecKind,
}
const _: [(); 16] = [(); std::mem::size_of::<Rec>()];
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RecKind {
    Fde,
    Cie,
    /// A CIE whose FDEs' absolute pointers are converted to PC-relative.
    RelativeCie,
}
impl Rec {
    #[inline(always)]
    pub fn is_cie(&self) -> bool {
        self.kind != RecKind::Fde
    }
}
/// What parsing one section found, folded over every section.
#[derive(Clone, Copy, Default)]
pub struct Found {
    /// Its relocations were out of order and had to be sorted, or in GNU mode some follow the records.
    pub unsorted: bool,
    /// Input CFI, counted before pruning.
    pub cfi: bool,
    /// A CIE whose FDE pointers are converted to PC-relative.
    pub relative: bool,
    /// Unparsable, kept whole as GNU ld does.
    pub opaque: bool,
    /// A kept FDE describes an empty section (see `aliased_fdes`).
    pub empty_target: bool,
}
/// Small links deduplicate CIEs in record order and use parsed owner ordinals directly.
pub fn collect_serial<K: Eq + std::hash::Hash>(
    sections: &[InputSectionId],
    parsed: Vec<(Vec<Rec>, Vec<K>)>,
) -> Result<EhFrames> {
    let mut cie_dedup: FxHashMap<K, EhFrameFragmentId> = FxHashMap::default();
    let mut placed = Placed { frags: Vec::new(), size: 0, fde_count: 0, local_cies: Vec::new() };
    for (&section, (recs, keys)) in sections.iter().zip(parsed) {
        // Each CIE record has the next key.
        let mut keys = keys.into_iter();
        placed.local_cies.clear();
        for record in recs {
            if record.is_cie() {
                let key = keys.next().ok_or_else(|| missing("CIE record has no deduplication key"))?;
                if let Some(&idx) = cie_dedup.get(&key) {
                    placed.local_cies.push(idx);
                } else {
                    let idx =
                        placed.cie(section, &record).ok_or_else(|| missing("too many rebuilt .eh_frame records"))?;
                    cie_dedup.insert(key, idx);
                }
            } else if !placed.fde(section, &record) {
                return Err(missing_message(format!("FDE at {}: CIE not found", record.in_off)));
            }
        }
    }
    let Placed { frags, mut size, fde_count, .. } = placed;
    if !frags.is_empty() {
        size += 4; // null terminator record
    }
    Ok(EhFrames { frags: std::sync::Arc::new(frags), size, fde_count, ..EhFrames::default() })
}
/// The records that [`collect_serial`] has kept, one after another.
struct Placed {
    frags: Vec<Frag>,
    size: u64,
    fde_count: usize,
    /// Canonical fragments in this section's parsed CIE ordinal order.
    local_cies: Vec<EhFrameFragmentId>,
}
impl Placed {
    #[inline(always)]
    fn push(&mut self, section: InputSectionId, rec: &Rec, kind: FragKind) {
        self.frags.push(Frag { section, in_off: rec.in_off, len: rec.len, out_off: self.size, kind });
        self.size += u64::from(rec.len);
    }
    /// Keep a CIE that no earlier one equals. `None`: there are too many records.
    #[inline(always)]
    fn cie(&mut self, section: InputSectionId, rec: &Rec) -> Option<EhFrameFragmentId> {
        let idx = EhFrameFragmentId::try_from_usize(self.frags.len())?;
        self.local_cies.push(idx);
        self.push(section, rec, cie_fragment(rec));
        Some(idx)
    }
    /// Keep an FDE, unless its section has no such CIE before it.
    #[inline(always)]
    fn fde(&mut self, section: InputSectionId, rec: &Rec) -> bool {
        let Some(&cie) = self.local_cies.get(rec.payload.0 as usize) else {
            return false;
        };
        self.fde_count += 1;
        self.push(section, rec, FragKind::Fde { cie, pc_enc: rec.pc_enc });
        true
    }
}
struct Owners<'a>(&'a [Rec]);
impl cies::Owned for Owners<'_> {
    fn count(&self) -> usize {
        self.0.len()
    }
    fn cie(&self, record: usize) -> Option<u32> {
        let record = &self.0[record];
        (!record.is_cie()).then_some(record.payload.0)
    }
}

/// Compact both CIE ordinals and key storage after GNU drops dead FDE owners.
pub fn retain_live_cies<K>(records: &mut Vec<Rec>, keys: &mut Vec<K>) {
    let mut ordinals = vec![cies::DEAD; keys.len()];
    cies::renumber(&Owners(records), &mut ordinals);
    records.retain(|record| ordinals[record.payload.0 as usize] != cies::DEAD);
    for record in records {
        record.payload = CieIndex(ordinals[record.payload.0 as usize]);
    }
    let mut index = 0;
    keys.retain(|_| {
        let keep = ordinals[index] != cies::DEAD;
        index += 1;
        keep
    });
}
/// Keep an unsupported CIE's category at the next typed boundary.
#[cold]
fn cie_error(error: bald_eh_frame_read::augmentation::CieError) -> anyhow::Error {
    if error.kind().is_unsupported() { bald_error::unsupported(error.to_string()) } else { anyhow::Error::new(error) }
}
#[cfg(test)]
mod tests {
    use super::*;
    use bald_eh_frame_pc_begin::DW_EH_PE_PCREL;
    use bald_eh_frame_read::augmentation::{AugmentationScan, fde_encoding};
    #[test]
    fn unsupported_cies_keep_their_category() {
        let category = |body: &[u8]| {
            let error = fde_encoding(&[&[0; 8][..], body].concat(), 8, AugmentationScan::All).unwrap_err();
            bald_error::categorize(bald_error_core::ErrorKind::InvalidInput, cie_error(error)).kind()
        };
        assert_eq!(category(&[2, 0]), bald_error_core::ErrorKind::UnsupportedFeature);
        assert_eq!(category(&[1, b'z']), bald_error_core::ErrorKind::InvalidInput);
    }
    #[test]
    fn cie_augmentation_cannot_consume_instructions() {
        let mut cie = vec![0; 8];
        cie.extend_from_slice(&[1, b'z', b'R', 0, 1, 0x7f, 16, 0, DW_EH_PE_PCREL]);
        let error = fde_encoding(&cie, 8, AugmentationScan::All).unwrap_err();
        assert!(error.to_string().contains("truncated"), "{error}");
    }
}
