//! Reuse byte-identical ordinary fingerprints while refreshing output geometry.

use bald_binary_read::read_u32_le as u32_at;
use bald_input_cache_fingerprint::geometry::Placement;
use bald_input_cache_format::Loaded;
use bald_input_cache_notes::retained::RetainedNotes;
use bald_input_cache_records::Record;
use bald_input_cache_types::{SectionCopyRecord, SymbolSlot};
use bald_input_name::NoteTime;
use bald_input_types::{SymbolId, SymbolTableId};

pub struct Refresh<'a> {
    loaded: &'a Loaded<'a>,
    notes: RetainedNotes<'a>,
    symtab_off: u64,
}
impl<'a> Refresh<'a> {
    pub fn new(loaded: &'a Loaded<'a>, args: u64, symtab_off: u64) -> Option<Self> {
        if args == 0 || args != loaded.args_hash || loaded.incremental || loaded.size_relocations {
            return None;
        }
        Some(Self { loaded, notes: RetainedNotes::decode(loaded.notes, loaded.notes_off)?, symtab_off })
    }
    /// `hash` must cover this run's complete raw source view. The caller still
    /// checks the initial identity after this and all other fingerprint reads.
    pub fn record(&self, r: &Record<'_>, hash: Option<u64>) -> Option<Vec<u8>> {
        if r.data.len() > 64 << 10
            || r.data.get(..6) != Some(b"\x7fELF\x02\x01")
            || u32_at(r.data, 16) != Some(0x003e_0001)
            || !r.opaque.is_empty()
            || !r.deletions.is_empty()
            || !r.dynsym_slots.is_empty()
            || !r.fde_slots.is_empty()
        {
            return None;
        }
        let hash = hash.filter(|&h| h != 0)?;
        let entry = self.loaded.index.get(r.path.as_bytes())?;
        if entry.size != r.size
            || self.notes.content_hash(r.path, entry.size, NoteTime { mtime_ns: entry.mtime_ns, stamp: entry.stamp })
                != Some(hash)
            || !entry.patch_intact()
        {
            return None;
        }
        geometry(entry.unchecked_patch(), &r.jobs, &r.sym_slots, self.symtab_off)
    }
}

/// The blobs of archive members the last full link read as they are now,
/// carried to this link's placement of them.
///
/// After a full link of Bald's own debug build (81,000 rlib members) the
/// teardown took 2.8 s, most of it fingerprinting members no edit had
/// touched, while the next edit compiled: a quicker one waited for it. The
/// records that link kept (`bald_input_member_hashes::records`) tell such
/// a member: from an archive whose file is as it was, or by its hash, by
/// its codegen unit where rustc renamed it. Its blob is the object's but
/// for where this link placed it
/// (`bald_input_cache_fingerprint::geometry::write_placement`), unless a
/// null link or patch since rewrote it: its checksum then differs from the
/// one recorded.
pub struct Members<'a> {
    loaded: &'a Loaded<'a>,
    records: bald_input_member_hashes::records::Records,
    /// Each member's stable key: its recorded key, or None where two
    /// members share one. Made for the first member of a rebuilt archive.
    stable: bald_par::Once<rustc_hash::FxHashMap<String, Option<String>>>,
}

impl<'a> Members<'a> {
    /// For a link whose arguments (`args`, or with the inputs' names left
    /// out, `renamed`: rustc names its objects after each session) hash as
    /// the cache's link's, keeping its blobs as `--incremental` does,
    /// without `.text` slots or sections it takes as opaque. A blob is its
    /// object's bytes but for those and the placement.
    pub fn new(loaded: &'a Loaded<'a>, cache: &std::path::Path, (args, renamed): (u64, u64)) -> Option<Self> {
        let same = |now: u64, then: u64| now != 0 && now == then;
        if !(same(args, loaded.args_hash) || same(renamed, loaded.rename_args_hash))
            || !loaded.incremental
            || loaded.size_relocations
        {
            return None;
        }
        let records = bald_input_member_hashes::records::load(cache, &loaded.generation)?;
        (!records.members.is_empty()).then(|| Self { loaded, records, stable: bald_par::Once::new() })
    }

    /// The archives of `notes` whose files are as the last full link read
    /// them: their members are the ones it recorded, by the same keys.
    /// Most of a Rust program's libraries are, and hashing their members
    /// took the teardown's one thread most of its time.
    pub fn unchanged_archives<'n>(&self, notes: &'n [bald_input_note::Note<'_>]) -> std::collections::HashSet<&'n str> {
        let read = |n: &bald_input_note::Note<'_>| (n.size, n.time.mtime_ns, n.time.stamp);
        (notes.iter())
            .filter(|n| !n.racy && n.data.starts_with(b"!<arch>\n"))
            .filter(|n| self.records.archives.get(n.path.as_str()) == Some(&read(n)))
            .map(|n| n.path.as_str())
            .collect()
    }

    /// The recorded blob of member `r`, whose bytes hash to `hash`, if it
    /// takes the placement `placement`.
    pub fn record(&self, r: &Record<'_>, hash: u64, placement: &Placement<'_>) -> Option<&'a [u8]> {
        let key = match self.records.members.get(r.path) {
            Some(_) => r.path,
            None => {
                let members = &self.records.members;
                let stable = self.stable.get_or_init(|| {
                    let mut stable: rustc_hash::FxHashMap<String, Option<String>> = rustc_hash::FxHashMap::default();
                    for key in members.keys() {
                        let found = stable.entry(self::stable(key).into_owned()).or_insert_with(|| Some(key.clone()));
                        if found.as_ref().is_some_and(|recorded| recorded != key) {
                            *found = None;
                        }
                    }
                    stable
                });
                stable.get(&*self::stable(r.path))?.as_deref()?
            }
        };
        let &(recorded, _) = self.records.members.get(key)?;
        (recorded == hash).then(|| self.blob(r, key, placement))?
    }

    /// The recorded blob and hash of member `r`, if its archive is among
    /// those `unchanged` ([`Self::unchanged_archives`]) and it takes the
    /// placement `placement`.
    pub fn unchanged(
        &self,
        r: &Record<'_>,
        placement: &Placement<'_>,
        unchanged: &std::collections::HashSet<&str>,
    ) -> Option<(&'a [u8], u64)> {
        let (archive, _) = r.path.strip_suffix(')')?.rsplit_once('(')?;
        if !unchanged.contains(archive) {
            return None;
        }
        let &(hash, _) = self.records.members.get(r.path)?;
        Some((self.blob(r, r.path, placement)?, hash))
    }

    /// The blob recorded for `key`, as the full link wrote it.
    fn blob(&self, r: &Record<'_>, key: &str, placement: &Placement<'_>) -> Option<&'a [u8]> {
        if !r.opaque.is_empty() || !r.deletions.is_empty() {
            return None;
        }
        let &(_, check) = self.records.members.get(key)?;
        let entry = self.loaded.index.get(key.as_bytes())?;
        if entry.size != r.size || entry.patch_check != check || !entry.patch_intact() {
            return None;
        }
        bald_input_cache_fingerprint::geometry::fits_placement(entry.unchecked_patch(), placement)
            .then_some(entry.unchecked_patch())
    }
}

/// A member key with rustc's session left out of its name.
fn stable(key: &str) -> std::borrow::Cow<'_, str> {
    match key.strip_suffix(')').and_then(|head| head.split_once('(')) {
        Some((archive, member)) => {
            format!("{}({})", bald_input_name::stable_input_name(archive), bald_rustc_unit_name::unit_name(member))
                .into()
        }
        None => bald_input_name::stable_input_name(key),
    }
}

fn geometry(
    bytes: &[u8],
    jobs: &[SectionCopyRecord],
    slots: &[SymbolSlot<SymbolTableId>],
    symtab_off: u64,
) -> Option<Vec<u8>> {
    let old = bald_input_cache_fingerprint::geometry::Ordinary::decode(bytes)?;
    if old.jobs.len() != jobs.len() || old.slots.len() != slots.len() {
        return None;
    }
    let mut result = bytes.to_vec();
    result.get_mut(36..44)?.copy_from_slice(&symtab_off.to_le_bytes());
    for (i, row) in old.slots.iter().enumerate() {
        let input = SymbolId::from_u32(u32_at(row, 0)?);
        if old.slots[..i].iter().any(|r| u32_at(r, 0) == Some(input.get())) {
            return None;
        }
        let new = slots.iter().find(|s| s.input == input)?;
        let at = old.slots_offset + i * 8 + 4;
        result.get_mut(at..at + 4)?.copy_from_slice(&new.output.get().to_le_bytes());
    }
    let mut seen = [false; 64];
    for (i, row) in old.jobs.iter().enumerate() {
        let section = bald_input_types::SectionId::from_u32(u32_at(row, 0)?);
        let size = u32_at(row, 4)?;
        let prior = seen.get_mut(section.index())?;
        if *prior || old.section_size(section)? != size {
            return None;
        }
        *prior = true;
        let new = jobs.iter().find(|j| j.section == section && j.size == u64::from(size))?;
        let at = old.jobs_offset + i * 16 + 8;
        result.get_mut(at..at + 8)?.copy_from_slice(&new.output_offset.to_le_bytes());
    }
    Some(result)
}

#[cfg(test)]
mod tests {
    use super::geometry;
    use bald_binary_read::endian::{ByteOrder, Le};
    use bald_input_cache_fingerprint::decode_patch_blob;
    use bald_input_cache_types::{SectionCopyRecord, SymbolSlot};
    use bald_input_types::{SectionId, SymbolId, SymbolTableId};
    #[test]
    fn refreshes_only_placements_and_refuses_changed_or_duplicate_geometry() {
        let mut bytes = vec![0u8; 152];
        for (at, value) in
            [(0, 2u32), (4, 1), (28, 0), (32, 1), (64, u32::MAX), (120, 8), (128, 1), (132, 3), (136, 1), (140, 8)]
        {
            Le::put_at::<u32>(&mut bytes, at, value);
        }
        bytes[24] = 0; // ordinary, without window proofs
        bytes[25] = 2; // x86-64, ordinary, no dynsym
        Le::put_at::<u16>(&mut bytes, 26, u16::MAX);
        bytes[112..114].copy_from_slice(&[16, 8]);
        Le::put_at(&mut bytes, 36, 100u64);
        Le::put_at(&mut bytes, 144, 200u64);
        let section = SectionId::from_u32(1);
        let input = SymbolId::from_u32(1);
        let jobs = [SectionCopyRecord::new(section, 400, 8)];
        let slots = [SymbolSlot::new(input, SymbolTableId::from_u32(5))];
        let fresh = geometry(&bytes, &jobs, &slots, 300).unwrap();
        let decoded = decode_patch_blob(&fresh).unwrap();
        assert_eq!(decoded.out_symtab_off, 300);
        assert_eq!(decoded.jobs[&section], (400, 8));
        assert_eq!(decoded.sym_slots[&input].get(), 5);
        for i in 0..bytes.len() {
            if !(36..44).contains(&i) && !(132..136).contains(&i) && !(144..152).contains(&i) {
                assert_eq!(bytes[i], fresh[i]);
            }
        }
        assert!(geometry(&bytes, &[SectionCopyRecord::new(section, 400, 16)], &slots, 300).is_none());
        assert!(
            geometry(&bytes, &jobs, &[SymbolSlot::new(SymbolId::from_u32(0), SymbolTableId::from_u32(5))], 300)
                .is_none()
        );
        assert!(geometry(&bytes, &[jobs[0], jobs[0]], &slots, 300).is_none());
        for at in [24, 25, 44, 64, 68, 112, 113] {
            let mut invalid = bytes.clone();
            invalid[at] ^= 64;
            assert!(geometry(&invalid, &jobs, &slots, 300).is_none(), "byte {at}");
        }
        for end in 0..bytes.len() {
            assert!(geometry(&bytes[..end], &jobs, &slots, 300).is_none());
        }
    }
}

#[cfg(test)]
mod hashed_geometry_tests {
    use super::geometry;
    use bald_input_cache_fingerprint::decode_patch_blob;
    use bald_input_cache_types::patch_header::{PATCH_BLOB_HEADER_LEN, PatchArch, PatchBlobHeader, PatchSymtab};
    use bald_input_cache_types::{SectionCopyRecord, SymbolSlot};
    use bald_input_types::{SectionId, SymbolId, SymbolTableId};
    #[test]
    fn borrowed_refresh_preserves_section_and_relocation_hash_tables() {
        // Two sections: aggregate metadata and one hashed, relocated body.
        let h = PatchBlobHeader {
            section_count: 2,
            job_count: 1,
            shdr_hash: 1,
            strtab_hash: 2,
            incremental: false,
            has_window_proofs: false,
            has_dynsym: false,
            arch: PatchArch::X86_64,
            symtab_idx: PatchSymtab::ABSENT,
            symbol_size_count: 0,
            symtab_slot_count: 1,
            out_symtab_off: 100,
            dynsym_slot_count: 0,
            masked_symtab_hash: 3,
            eh_struct_hash: 0,
            eh_shndx: None,
            fde_count: 0,
            out_dynsym_off: 0,
            aggregate_hash: 4,
            branch_hash: 5,
            tls_shape: 6,
            notes: 7,
        };
        let mut bytes = h.encode().to_vec();
        assert_eq!(bytes.len(), PATCH_BLOB_HEADER_LEN);
        bytes.extend_from_slice(&[32, 5, 0, 0, 0, 0, 0, 0]);
        bytes.extend_from_slice(&8u64.to_le_bytes()); // compact size plus padding
        bytes.extend_from_slice(&17u64.to_le_bytes()); // section hash
        bytes.extend_from_slice(&29u64.to_le_bytes()); // relocation-window hash
        bytes.extend_from_slice(&1u32.to_le_bytes());
        bytes.extend_from_slice(&3u32.to_le_bytes());
        bytes.extend_from_slice(&1u32.to_le_bytes());
        bytes.extend_from_slice(&8u32.to_le_bytes());
        bytes.extend_from_slice(&200u64.to_le_bytes());
        let jobs = [SectionCopyRecord::new(SectionId::from_u32(1), 400, 8)];
        let slots = [SymbolSlot::new(SymbolId::from_u32(1), SymbolTableId::from_u32(7))];
        let fresh = geometry(&bytes, &jobs, &slots, 300).unwrap();
        let old = decode_patch_blob(&bytes).unwrap();
        let new = decode_patch_blob(&fresh).unwrap();
        assert_eq!(old.sechash, new.sechash);
        assert_eq!(old.winhash, new.winhash);
        assert_eq!(new.sechash[1], 17);
        assert_eq!(new.winhash[1], 29);
        assert_eq!(new.jobs[&jobs[0].section], (400, 8));
        assert_eq!(new.sym_slots[&slots[0].input].get(), 7);
    }
}
