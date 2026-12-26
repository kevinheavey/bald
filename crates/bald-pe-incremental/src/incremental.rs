//! Checked COFF contribution snapshots. Direct C13 patches handle fixed ranges;
//! stable-layout replay also repairs changed modules and uniquely owned types.
//! Every path preserves resolution, layout and global symbol identities.
use bald_cache_codec::{Cursor, write_blob as blob, write_usize as put};
use bald_coff::CoffObject;
use bald_coff_archive::ShortImport;
use bald_coff_types::IMAGE_SCN_MEM_DISCARDABLE;
use bald_input_cache_format::PeRevision;
use bald_pe_guid::{GuidHash, GuidImports};
use bald_pe_incr_container::{Room, SNAPSHOT_LIMIT};
use bald_pe_incremental_debug as advanced;
use bald_pe_incremental_proof::{DebugSlot, Slot, shape, write_slot};
use bald_pe_write_plan::coff_content_digest;
use bald_pe_write_prepare::Prepared;
use std::collections::BTreeMap;
const MAGIC: &[u8; 8] = b"BPEPATCH";
/// A full recording spans multiple PE revisions.
///
/// ```compile_fail,E0308
/// use bald_input_cache_format::{Generation, PeRevision};
/// fn stale(generation: Generation, revision: PeRevision) -> bool {
///     generation != revision
/// }
/// ```
pub fn recorded_revision(bytes: &[u8]) -> Option<PeRevision> {
    (bytes.get(..8)? == MAGIC).then_some(())?;
    bytes.get(64..80)?.try_into().ok().map(PeRevision)
}
/// Set an unsealed plan's revision before `finish_snapshot` seals its checksum.
///
/// ```compile_fail,E0308
/// use bald_input_cache_format::Generation;
/// bald_pe_incremental::incremental::bind_revision(&mut [0; 80], Generation([0; 16]));
/// ```
pub fn bind_revision(bytes: &mut [u8], revision: PeRevision) -> Option<()> {
    recorded_revision(bytes)?;
    bytes.get_mut(64..80)?.copy_from_slice(&revision.0);
    Some(())
}
fn hash(bytes: &[u8]) -> u128 {
    twox_hash::XxHash3_128::oneshot(bytes)
}

// Map rows use raw contribution lengths; slot capacities are insufficient.
fn report_geometry(object: &CoffObject<'_>) -> [u8; 16] {
    let mut proof = Vec::new();
    for (i, section) in object.sections.iter().enumerate() {
        let name = object.section_name_at(i);
        if matches!(name, b".debug$S" | b".debug$T") && section.characteristics & IMAGE_SCN_MEM_DISCARDABLE != 0 {
            continue;
        }
        blob(&mut proof, name);
        advanced::prove_section(&mut proof, section, section.size_of_raw_data as usize);
    }
    hash(&proof).to_le_bytes()
}

fn seal(mut bytes: Vec<u8>) -> Vec<u8> {
    let digest = hash(&bytes[24..]);
    bytes[8..24].copy_from_slice(&digest.to_le_bytes());
    bytes
}
/// What decides which of an archive's members a link selects, and what it
/// reads from members it has no object for: its symbol index (by member
/// name, which survives a rebuild that moves members), its short-import
/// records and its bitcode. Native members the link left out may change
/// freely as long as this does not.
pub fn archive_digest_of(archive: &bald_coff_archive::Archive<'_>) -> Option<[u8; 16]> {
    let has_objects = archive.members.iter().any(|(_, member)| matches!(member, bald_coff_archive::Member::Coff(_)));
    if archive.index.is_empty() && has_objects {
        return None;
    }
    let mut proof = Vec::new();
    for &(symbol, offset) in &archive.index {
        blob(&mut proof, symbol);
        let at = archive.members.binary_search_by_key(&offset, |(offset, _)| *offset).ok()?;
        match archive.names[at].as_ref() {
            // Members sharing a name are known only by their offset.
            "" => {
                put(&mut proof, usize::MAX);
                put(&mut proof, offset as usize);
            }
            name => blob(&mut proof, name.as_bytes()),
        }
    }
    // A link reads every import record, and LTO consumes bitcode members
    // without leaving an object a patch could compare.
    for (_, member) in &archive.members {
        match member {
            bald_coff_archive::Member::Import(body) => blob(&mut proof, body),
            // Rust's lib.rmeta is neither: no link reads it.
            bald_coff_archive::Member::Coff(body) => {
                if let Some(bitcode) = bald_coff_types::sections::lto_bitcode(body) {
                    blob(&mut proof, bitcode);
                }
            }
            bald_coff_archive::Member::Thin(_) | bald_coff_archive::Member::Meta => {}
        }
    }
    Some(hash(&proof).to_le_bytes())
}

/// The snapshot of a full link, or nothing when it is past the size a patch reads.
#[expect(clippy::too_many_arguments)]
pub fn record(
    par: &bald_par::Par,
    objects: &[CoffObject<'_>],
    imports: &[ShortImport],
    prepared: &Prepared<'_>,
    image: &[u8],
    protected: Option<usize>,
    debug_ranges: &[Vec<bald_pdb_model::C13Patch>],
    inputs: (Option<&rustc_hash::FxHashSet<String>>, Option<&rustc_hash::FxHashSet<String>>),
    archives: &[(String, [u8; 16])],
    symbols: &crate::symbols::Symbols<'_>,
    imports_at: &crate::symbols::ImportAddresses,
    options: &bald_pe_write_plan::PeOptions,
    states: &[Vec<u8>],
    crcs: &[Vec<bald_pdb_model::SectionCrc>],
    digests: &[[u8; 16]],
    image_digest: Option<[u8; 16]>,
) -> Vec<u8> {
    use rayon::prelude::*;
    let detailed = |object: &CoffObject<'_>| inputs.0.is_none_or(|inputs| inputs.contains(&object.name));
    let state = |oi: usize| states.get(oi).map_or(&[][..], Vec::as_slice);
    let broad_input = |oi: usize, object: &CoffObject<'_>| {
        !options.gc_sections
            && detailed(object)
            && inputs.1.is_none_or(|hot| hot.contains(&object.name))
            && !(state(oi).is_empty() && prepared.debug_plan.as_ref().is_some_and(|plan| plan.has_pdb()))
    };
    let broad = |oi: usize, object: &CoffObject<'_>| {
        broad_input(oi, object)
            .then(|| advanced::record(oi, object, prepared, symbols, imports_at, options, image, protected, state(oi)))
            .flatten()
    };
    // Records too large to keep would raise the link's peak memory. Large
    // inputs are measured first: what their slots take at least, then, unless
    // the rest surely fits, the broad records one by one.
    if objects.iter().map(|object| object.data.len()).sum::<usize>() > SNAPSHOT_LIMIT / 8 {
        let (least, rest) = par
            .iter(objects)
            .enumerate()
            .map(|(oi, object)| {
                let mut least = 88 + object.name.len();
                if detailed(object) {
                    least += bald_pe_incremental_proof::slots::least_len(object, oi, prepared, image)
                        + debug_ranges.get(oi).map_or(0, |ranges| ranges.len() * 48);
                }
                let rest = if broad_input(oi, object) { broad_estimate(oi, object, prepared, state(oi)) } else { 0 };
                (least, rest)
            })
            .reduce(|| (0, 0), |a, b| (a.0 + b.0, a.1 + b.1));
        let room = Room::default();
        room.add(least);
        if least + rest > SNAPSHOT_LIMIT {
            par.iter(objects).enumerate().for_each(|(oi, object)| {
                if !room.is_full()
                    && let Some(broad) = broad(oi, object)
                {
                    room.add(broad.encoded_len(state(oi)));
                }
            });
        }
        if room.is_full() {
            return Vec::new();
        }
    }
    let mut out = MAGIC.to_vec();
    out.extend_from_slice(&[0; 16]);
    let guid_offset = prepared
        .debug_plan
        .as_ref()
        .filter(|d| d.record_size != 0)
        .map(|d| prepared.outsecs[d.out.index()].file_off + d.record_off + 4);
    put(&mut out, guid_offset.map_or(usize::MAX, |n| n as usize));
    if let Some(at) = guid_offset {
        out.extend_from_slice(&image[at as usize..at as usize + 16]);
    } else {
        out.extend_from_slice(&[0; 16]);
    }
    out.extend_from_slice(&image_digest.unwrap_or_else(|| bald_pe_incr_image::image::digest(par, image)));
    out.extend_from_slice(&options.incremental_generation.0);
    // A GUID `--build-id` fixed stays as it is across relinks, in the image
    // and the PDB.
    put(&mut out, usize::from(options.build_id.fixed_guid().is_some()));
    put(&mut out, archives.len());
    for (path, digest) in archives {
        blob(&mut out, path.as_bytes());
        out.extend_from_slice(digest);
    }
    put(&mut out, objects.len());
    let room = Room::default();
    let records: Vec<Vec<u8>> = par
        .iter(objects)
        .enumerate()
        .map(|(oi, object)| {
            room.record(|out| {
                record_object(
                    out,
                    oi,
                    object,
                    prepared,
                    image,
                    protected,
                    debug_ranges,
                    detailed(object),
                    options,
                    states,
                    crcs.get(oi).map_or(&[], Vec::as_slice),
                    digests.get(oi).copied(),
                    || broad(oi, object),
                );
            })
        })
        .collect();
    if !room.append(records, &mut out) {
        return Vec::new();
    }
    put(&mut out, imports.len() * 7);
    for import in imports {
        for bytes in [
            &import.machine.to_le_bytes()[..],
            import.dll.as_slice(),
            import.name.as_slice(),
            import.import_name.as_slice(),
            &import.import_type.to_le_bytes(),
            &import.identity_name_type().to_le_bytes(),
            &import.ordinal_or_hint.to_le_bytes(),
        ] {
            blob(&mut out, bytes);
        }
    }
    out.extend_from_slice(&bald_pe_guid_policy::fingerprint(options).0);
    seal(out)
}

/// About what the broad record of an object that can be patched takes.
fn broad_estimate(oi: usize, object: &CoffObject<'_>, prepared: &Prepared<'_>, state: &[u8]) -> usize {
    let sections = object.sections.iter().enumerate().map(|(si, section)| {
        let placement = prepared.placements[oi][si];
        let relocated =
            section.characteristics & IMAGE_SCN_MEM_DISCARDABLE == 0 && !placement.dropped() && !placement.folded;
        112 + if relocated { object.relocs(si).len() * 56 } else { 0 }
    });
    state.len() + object.symbols.len() * 24 + sections.sum::<usize>()
}

#[expect(clippy::too_many_arguments)]
fn record_object(
    out: &mut Vec<u8>,
    oi: usize,
    object: &CoffObject<'_>,
    prepared: &Prepared<'_>,
    image: &[u8],
    protected: Option<usize>,
    debug_ranges: &[Vec<bald_pdb_model::C13Patch>],
    detailed: bool,
    options: &bald_pe_write_plan::PeOptions,
    states: &[Vec<u8>],
    crcs: &[bald_pdb_model::SectionCrc],
    digest: Option<[u8; 16]>,
    broad: impl FnOnce() -> Option<advanced::Context>,
) {
    blob(out, object.name.as_bytes());
    put(out, usize::from(object.lto_summary.is_some() && !options.gnu_symbols));
    let digest = digest.or_else(|| prepared.debug_plan.as_ref().and_then(|plan| plan.object_digests.get(oi).copied()));
    out.extend_from_slice(&digest.unwrap_or_else(|| coff_content_digest(object)));
    // A changed input without slots or a broad record always misses.
    // Keep its content digest for the GUID and its section geometry only
    // when a map or base file can need the more specific diagnostic.
    let reports = options.map_names.is_some() || options.base_file;
    let geometry = if detailed || reports { report_geometry(object) } else { [0; 16] };
    out.extend_from_slice(&geometry);
    if !detailed {
        out.extend_from_slice(&[0; 16]);
        put(out, 0);
        put(out, 0);
        blob(out, &[]);
        return;
    }
    let slots = bald_pe_incremental_proof::slots::slots(object, oi, prepared, image, protected, crcs);
    let debug: Vec<_> = debug_ranges
        .get(oi)
        .into_iter()
        .flatten()
        .map(|range| {
            let data = object.section_data(&object.sections[range.section]);
            DebugSlot { range: range.clone(), digest: hash(&data[range.input..range.input + range.len]).to_le_bytes() }
        })
        .collect();
    let fingerprint = shape(object, &slots, &debug).unwrap_or([0; 16]);
    out.extend_from_slice(&fingerprint);
    put(out, slots.len());
    for slot in slots {
        write_slot(out, &slot);
    }
    write_debug(out, &debug);
    let state = states.get(oi).map_or(&[][..], Vec::as_slice);
    if let Some(broad) = broad() {
        put(out, broad.encoded_len(state));
        broad.encode(state, out);
    } else {
        put(out, 0);
    }
}
fn write_debug(out: &mut Vec<u8>, slots: &[DebugSlot]) {
    put(out, slots.len());
    for slot in slots {
        let r = &slot.range;
        for n in [r.section, r.input, r.c13, r.len] {
            put(out, n);
        }
        out.extend_from_slice(&slot.digest);
    }
}
struct PdbPatch {
    stream: usize,
    from_end: usize,
    bytes: Vec<u8>,
    before: [u8; 16],
}
/// An output patch fully constructed and bounds-checked before any mutation.
pub struct Plan {
    pub writes: Vec<(usize, Vec<u8>)>,
    pdb_patches: Vec<PdbPatch>,
    advanced: Vec<advanced::Change>,
    state_ranges: Vec<(usize, usize, usize)>,
    old_guid: [u8; 16],
    pub guid: [u8; 16],
    snapshot: Vec<u8>,
}

/// Prepared image, after consuming or skipping PDB work. No offset into
/// the original variable-length records survives this transition.
pub struct ImagePlan {
    pub writes: Vec<(usize, Vec<u8>)>,
    pub guid: [u8; 16],
    /// Unsealed until the writer binds the final revision and finishes the image digest.
    pub snapshot: Vec<u8>,
}
/// Why a patch cannot apply, and the objects it found changed: the full
/// link that follows should record those in detail.
pub struct Miss {
    pub kind: bald_relink_reason::Kind,
    pub cause: bald_relink_reason::Cause,
    /// The cause of the re-placing patch's decline, when this miss is the
    /// in-place patch's that was tried after it.
    pub replace_cause: bald_relink_reason::Cause,
    pub reason: String,
    pub changed: Vec<String>,
}

impl Miss {
    /// Both attempts' causes, the re-placing patch's first.
    pub fn causes(&self) -> [&bald_relink_reason::Cause; 2] {
        [&self.replace_cause, &self.cause]
    }
}

impl From<String> for Miss {
    fn from(reason: String) -> Self {
        bald_relink_reason::Decline::proof(reason).into()
    }
}

impl From<&str> for Miss {
    fn from(reason: &str) -> Self {
        reason.to_owned().into()
    }
}

struct GuidSite(usize);
impl GuidSite {
    fn read(at: usize, expected: &[u8; 16], image: &[u8]) -> Result<Option<Self>, &'static str> {
        if at == usize::MAX {
            return Ok(None);
        }
        if at.checked_add(16).and_then(|end| image.get(at..end)) != Some(&expected[..]) {
            return Err("the output's debug GUID differs from the snapshot");
        }
        Ok(Some(Self(at)))
    }
}

impl Plan {
    pub fn into_image(self) -> ImagePlan {
        ImagePlan { writes: self.writes, guid: self.guid, snapshot: self.snapshot }
    }

    // Keep equal-sized records in place. From the first resize onwards,
    // copy each gap once in snapshot order.
    fn replacing(mut self, mut update: impl FnMut(usize, &[u8]) -> Option<Vec<u8>>) -> Option<ImagePlan> {
        let mut next = Vec::new();
        let mut from = 0;
        for &(module, at, len) in &self.state_ranges {
            let end = at.checked_add(len)?;
            let old = self.snapshot.get_mut(at..end)?.get_mut(8..)?;
            let bytes = update(module, old)?;
            if next.is_empty() {
                if bytes.len() == old.len() {
                    old.copy_from_slice(&bytes);
                    continue;
                }
                // Only a single replacement gives us the exact final size.
                let mut capacity = self.snapshot.len();
                if self.state_ranges.len() == 1 {
                    capacity = capacity - len + 8 + bytes.len();
                }
                next.reserve(capacity);
            }
            next.extend_from_slice(self.snapshot.get(from..at)?);
            blob(&mut next, &bytes);
            from = end;
        }
        if !next.is_empty() {
            next.extend_from_slice(self.snapshot.get(from..)?);
            self.snapshot = next;
        }
        Some(self.into_image())
    }

    pub fn is_shallow(&self) -> bool {
        self.advanced.is_empty()
    }
}
/// Plan a patch of `image` for the `changed` inputs, or say why it must link in full.
pub fn prepare<D: AsRef<[u8]>>(
    par: &bald_par::Par,
    encoded: &[u8],
    changed: &BTreeMap<String, D>,
    image: &[u8],
) -> Result<Plan, Miss> {
    prepare_impl::<_, false>(par, encoded, changed, image, None)
}

/// Plan only edits that preserve every input contribution and reported symbol.
pub fn prepare_fixed_geometry<D: AsRef<[u8]>>(
    par: &bald_par::Par,
    encoded: &[u8],
    changed: &BTreeMap<String, D>,
    image: &[u8],
) -> Result<Plan, Miss> {
    prepare_impl::<_, true>(par, encoded, changed, image, None)
}

/// Use the image digest the narrow writer's page overlay computes, which
/// `digest` computes when first called: only once every changed object's
/// proof holds, as most declines need no hash of the whole image.
pub fn prepare_gc<D: AsRef<[u8]>>(
    par: &bald_par::Par,
    encoded: &[u8],
    changed: &BTreeMap<String, D>,
    image: &[u8],
    digest: &dyn Fn() -> [u8; 16],
) -> Result<Plan, Miss> {
    prepare_impl::<_, true>(par, encoded, changed, image, Some(digest))
}

type Parsed<'a> = BTreeMap<String, (CoffObject<'a>, [u8; 16])>;

/// Retain direct inputs for the narrow writer's contribution checks, even
/// when only the COFF timestamp changed and no write was needed.
pub fn prepare_narrow<'a, D: AsRef<[u8]>>(
    par: &bald_par::Par,
    encoded: &[u8],
    changed: &'a BTreeMap<String, D>,
    image: &[u8],
    digest: Option<&dyn Fn() -> [u8; 16]>,
    parsed: &mut Parsed<'a>,
) -> Result<Plan, bald_relink_reason::Decline> {
    prepare_recorded(par, encoded, changed, (image, digest), digest.is_some(), &mut Vec::new(), Some(parsed))
}

fn prepare_impl<D: AsRef<[u8]>, const FIXED_GEOMETRY: bool>(
    par: &bald_par::Par,
    encoded: &[u8],
    changed: &BTreeMap<String, D>,
    image: &[u8],
    digest: Option<&dyn Fn() -> [u8; 16]>,
) -> Result<Plan, Miss> {
    let mut touched = Vec::new();
    prepare_recorded(par, encoded, changed, (image, digest), FIXED_GEOMETRY, &mut touched, None)
        .map_err(|decline| Miss { changed: touched, ..decline.into() })
}

fn prepare_recorded<'a, D: AsRef<[u8]>>(
    par: &bald_par::Par,
    encoded: &[u8],
    changed: &'a BTreeMap<String, D>,
    (image, image_digest): (&[u8], Option<&dyn Fn() -> [u8; 16]>),
    fixed_geometry: bool,
    touched: &mut Vec<String>,
    mut parsed: Option<&mut Parsed<'a>>,
) -> Result<Plan, bald_relink_reason::Decline> {
    const CORRUPT: &str = "the patch snapshot is unreadable";
    if encoded.get(..8) != Some(MAGIC)
        || encoded.get(8..24) != encoded.get(24..).map(|b| hash(b).to_le_bytes().to_vec()).as_deref()
    {
        return Err(CORRUPT.into());
    }
    let mut cur = Cursor::new(&encoded[24..]);
    let offset = cur.num().ok_or(CORRUPT)?;
    let old_guid = cur.array::<16>().ok_or(CORRUPT)?;
    let guid_offset = GuidSite::read(offset, &old_guid, image)?;
    // Whether the output is the image the snapshot describes is checked
    // once its objects' proofs hold: a hash of the whole image costs more
    // than the proofs that decline most edits.
    let image_hash = cur.array::<16>().ok_or(CORRUPT)?;
    let revision = PeRevision(cur.array::<16>().ok_or(CORRUPT)?);
    let fixed_guid = cur.flag().ok_or(CORRUPT)?;
    let mut snapshot = Vec::with_capacity(encoded.len());
    snapshot.extend_from_slice(MAGIC);
    snapshot.extend_from_slice(&[0; 16]);
    put(&mut snapshot, guid_offset.as_ref().map_or(usize::MAX, |site| site.0));
    snapshot.extend_from_slice(&old_guid);
    snapshot.extend_from_slice(&image_hash);
    snapshot.extend_from_slice(&revision.0);
    put(&mut snapshot, usize::from(fixed_guid));
    // A changed archive contributes its changed members, by object name, if
    // it still selects the same members.
    let archive_count = cur.count::<24>().ok_or(CORRUPT)?;
    put(&mut snapshot, archive_count);
    let mut objects: BTreeMap<String, &[u8]> = BTreeMap::new();
    let mut rebuilt = Vec::new();
    for _ in 0..archive_count {
        let path = cur.blob().and_then(|b| std::str::from_utf8(b).ok()).ok_or(CORRUPT)?;
        let digest = cur.array::<16>().ok_or(CORRUPT)?;
        blob(&mut snapshot, path.as_bytes());
        snapshot.extend_from_slice(&digest);
        let Some(data) = changed.get(path) else {
            continue;
        };
        let may_reselect = || {
            bald_relink_reason::Decline::because(
                bald_relink_reason::Cause::ArchiveMayReselect,
                format!("{path} may now select different members"),
            )
        };
        if digest == [0; 16] {
            return Err(may_reselect());
        }
        let archive = bald_coff_archive::Archive::parse(par, data.as_ref()).map_err(|_| may_reselect())?;
        if archive_digest_of(&archive) != Some(digest) && bald_pe_incr_archive::whole_digest(&archive) != digest {
            return Err(may_reselect());
        }
        for ((_, member), name) in archive.members.iter().zip(&archive.names) {
            if let bald_coff_archive::Member::Coff(body) = member
                && !name.is_empty()
            {
                objects.insert(format!("{path}({name})"), body);
            }
        }
        rebuilt.push(path);
    }
    for (path, data) in changed {
        if !rebuilt.contains(&path.as_str()) {
            objects.insert(path.clone(), data.as_ref());
        }
    }
    let count = cur.count::<80>().ok_or(CORRUPT)?;
    put(&mut snapshot, count);
    let mut guid = GuidHash::new();
    let mut writes = Vec::new();
    let mut pdb_patches = Vec::new();
    let mut advanced = Vec::new();
    let mut state_ranges = Vec::new();
    let mut seen = rustc_hash::FxHashSet::default();
    let entry = std::cell::OnceCell::new();
    let entry_at =
        || *entry.get_or_init(|| bald_pe_incr_tables::headers::Headers::parse(image)?.entry_file_offset(image));
    // A changed object the last link did not record in detail.
    let mut cold = None;
    // The leading objects of the command line's directives and bitcode
    // inputs' have no PDB module: object `oi`'s is the PDB's object module
    // `oi - hidden`, of the `hidden` before it.
    let mut hidden = 0;
    for oi in 0..count {
        let name = cur.blob().and_then(|b| std::str::from_utf8(b).ok()).ok_or(CORRUPT)?;
        // Pinned members keep their display name in the in-slot record.
        // No independently supplied input can update both.
        if !seen.insert(name) && objects.contains_key(name) {
            return Err(format!("{name} does not name a unique object").into());
        }
        let omitted = cur.num().ok_or(CORRUPT)? != 0;
        let module = if omitted || hidden == oi && bald_pe_write_types::pdb_hidden_objects([name]) == 1 {
            hidden += 1;
            usize::MAX
        } else {
            oi - hidden
        };
        let mut digest = cur.array::<16>().ok_or(CORRUPT)?;
        let mut geometry = cur.array::<16>().ok_or(CORRUPT)?;
        let mut fingerprint = cur.array::<16>().ok_or(CORRUPT)?;
        let n = cur.count::<48>().ok_or(CORRUPT)?;
        let mut slots = Vec::with_capacity(n);
        for _ in 0..n {
            let section = cur.num().ok_or(CORRUPT)?;
            let output = cur.num().ok_or(CORRUPT)?;
            let len = cur.num().ok_or(CORRUPT)?;
            let capacity = cur.num().ok_or(CORRUPT)?;
            let fill = cur.num().and_then(|n| u32::try_from(n).ok()).ok_or(CORRUPT)?;
            if len > capacity
                || !matches!(fill, 0 | 0xcccc_cccc | 0xd420_0020)
                || output.checked_add(capacity).is_none_or(|end| end > image.len())
            {
                return Err(CORRUPT.into());
            }
            let windows = cur.ranges(len).ok_or(CORRUPT)?;
            let crc = cur.num().and_then(|n| u32::try_from(n).ok()).ok_or(CORRUPT)?;
            let crc_at = [cur.num().ok_or(CORRUPT)?, cur.num().ok_or(CORRUPT)?];
            slots.push(Slot { section, output, len, capacity, fill, windows, crc, crc_at });
        }
        let nd = cur.count::<48>().ok_or(CORRUPT)?;
        let mut debug = Vec::with_capacity(nd);
        for _ in 0..nd {
            let range = bald_pdb_model::C13Patch {
                section: cur.num().ok_or(CORRUPT)?,
                input: cur.num().ok_or(CORRUPT)?,
                c13: cur.num().ok_or(CORRUPT)?,
                len: cur.num().ok_or(CORRUPT)?,
            };
            if range.len == 0 || range.len.checked_add(4).is_none_or(|n| range.c13 < n) {
                return Err(CORRUPT.into());
            }
            debug.push(DebugSlot { range, digest: cur.array::<16>().ok_or(CORRUPT)? });
        }
        let mut broad = std::borrow::Cow::Borrowed(cur.blob().ok_or(CORRUPT)?);
        let member_of =
            rebuilt.iter().find(|archive| name.strip_prefix(**archive).is_some_and(|member| member.starts_with('(')));
        let data = objects.get(name);
        if let Some(archive) = member_of
            && data.is_none()
        {
            return Err(format!("{name} is no longer a uniquely named member of {archive}").into());
        }
        let object = data
            .map(|data| CoffObject::parse(name, data).map_err(|_| format!("{name} no longer parses as a COFF object")))
            .transpose()?
            .map(|object| (coff_content_digest(&object), object));
        if let Some((next, object)) = object.as_ref().filter(|(next, _)| *next != digest) {
            if bald_pe_comdat::has_autortfm_prefix(object) {
                return Err(format!("{name} has an AutoRTFM COMDAT that requires selection").into());
            }
            if module == usize::MAX {
                return Err(format!("{name} is one of the linker's own objects").into());
            }
            digest = *next;
            touched.push(name.to_owned());
            let next_geometry = report_geometry(object);
            if fixed_geometry && next_geometry != geometry {
                return Err(format!("{name}: a map or base file needs unchanged contribution geometry").into());
            }
            geometry = next_geometry;
            if fingerprint == [0; 16] && broad.is_empty() {
                cold.get_or_insert(name);
            } else if fingerprint == [0; 16]
                || shape(object, &slots, &debug) != Some(fingerprint)
                || (guid_offset.is_some()
                    && slots
                        .iter()
                        .any(|s| object.sections.get(s.section).is_none_or(|h| h.size_of_raw_data as usize != s.len)))
            {
                let patch = advanced::prepare(module, object, &broad, image, &entry_at)
                    .map_err(|why| format!("{name}: {why}"))?;
                writes.extend(patch.writes);
                broad = std::borrow::Cow::Owned(patch.encoded);
                advanced.push(patch.change);
                // The old direct C13 mapping no longer describes this module.
                fingerprint = [0; 16];
            } else {
                let unreadable = || format!("{name}: a recorded section is out of range");
                for slot in &mut debug {
                    let range = &slot.range;
                    let data = object.section_data(object.sections.get(range.section).ok_or_else(unreadable)?);
                    let bytes = range
                        .input
                        .checked_add(range.len)
                        .and_then(|end| data.get(range.input..end))
                        .ok_or_else(unreadable)?;
                    let next = hash(bytes).to_le_bytes();
                    if next != slot.digest {
                        pdb_patches.push(PdbPatch {
                            stream: 7 + module,
                            from_end: range.c13,
                            bytes: bytes.to_vec(),
                            before: slot.digest,
                        });
                        slot.digest = next;
                    }
                }
                for slot in &mut slots {
                    let data = object.section_data(object.sections.get(slot.section).ok_or_else(unreadable)?);
                    // A GC patch keeps the contribution length and padding.
                    // Avoid allocating a write for unchanged, unrelocated data.
                    if image_digest.is_some()
                        && slot.windows.is_empty()
                        && data.len() == slot.len
                        && image.get(slot.output..slot.output + slot.len) == Some(data)
                    {
                        continue;
                    }
                    let mut bytes = data.to_vec();
                    if guid_offset.is_some() && bytes.len() != slot.len {
                        return Err(format!("{name}: a section changed size").into());
                    }
                    if advanced::removes_entry(slot.output, slot.len, bytes.len(), &entry_at) {
                        return Err(format!("{name}: the entry symbol is outside its defining section").into());
                    }
                    slot.len = bytes.len();
                    let length = bytes.len();
                    bytes.resize(slot.capacity, 0);
                    for (i, byte) in bytes.iter_mut().enumerate().skip(length) {
                        *byte = slot.fill.to_le_bytes()[(slot.output + i) % 4];
                    }
                    for &(a, b) in &slot.windows {
                        bytes
                            .get_mut(a..b)
                            .zip(image.get(slot.output + a..slot.output + b))
                            .ok_or_else(unreadable)
                            .map(|(to, from)| to.copy_from_slice(from))?;
                    }
                    writes.push((slot.output, bytes));
                    // The section's contribution keeps its bytes' CRC.
                    if slot.crc_at != [0; 2] {
                        let header = &object.sections[slot.section];
                        let crc =
                            bald_pdb_model::data_crc(object.data, header.pointer_to_raw_data, header.size_of_raw_data);
                        if crc != slot.crc {
                            for &from_end in slot.crc_at.iter().filter(|&&at| at != 0) {
                                pdb_patches.push(PdbPatch {
                                    stream: 3,
                                    from_end,
                                    bytes: crc.to_le_bytes().to_vec(),
                                    before: hash(&slot.crc.to_le_bytes()).to_le_bytes(),
                                });
                            }
                            slot.crc = crc;
                        }
                    }
                }
            }
        }
        if let Some(parsed) = parsed.as_mut()
            && let Some((next, object)) = object
            && member_of.is_none()
        {
            parsed.insert(name.to_owned(), (object, next));
        }
        guid.object(name, &digest);
        blob(&mut snapshot, name.as_bytes());
        put(&mut snapshot, usize::from(omitted));
        snapshot.extend_from_slice(&digest);
        snapshot.extend_from_slice(&geometry);
        snapshot.extend_from_slice(&fingerprint);
        put(&mut snapshot, n);
        for slot in slots {
            write_slot(&mut snapshot, &slot);
        }
        write_debug(&mut snapshot, &debug);
        if !broad.is_empty() {
            state_ranges.push((module, snapshot.len(), broad.len() + 8));
        }
        blob(&mut snapshot, &broad);
    }
    if let Some(name) = cold {
        return Err(format!("{name} has no patch record yet; this link records it").into());
    }
    if let Some(path) = changed.keys().find(|path| !seen.contains(path.as_str()) && !rebuilt.contains(&path.as_str())) {
        return Err(format!("{path} is not an object or archive of the last link").into());
    }
    if image_hash != image_digest.map_or_else(|| bald_pe_incr_image::image::digest(par, image), |digest| digest()) {
        return Err("the output changed since the last link".into());
    }
    let count = cur.count::<8>().ok_or(CORRUPT)?;
    put(&mut snapshot, count);
    if !count.is_multiple_of(7) {
        return Err(CORRUPT.into());
    }
    let mut import_hash = GuidImports::default();
    for _ in 0..count / 7 {
        let mut fields = [&[][..]; 7];
        for field in &mut fields {
            *field = cur.blob().ok_or(CORRUPT)?;
            blob(&mut snapshot, field);
        }
        import_hash.record(fields);
    }
    import_hash.mix_into(&mut guid);
    let policy = bald_pe_guid::codec::PolicyDigest(cur.array::<16>().ok_or(CORRUPT)?);
    snapshot.extend_from_slice(&policy.0);
    if !cur.is_done() {
        return Err(CORRUPT.into());
    }
    let guid = if fixed_guid { old_guid } else { policy.mix_into(guid.finish()) };
    if let Some(GuidSite(at)) = guid_offset
        && !fixed_guid
    {
        writes.push((at, guid.to_vec()));
        snapshot[32..48].copy_from_slice(&guid);
    }
    sort_disjoint(&mut writes).ok_or("two patched contributions overlap")?;
    Ok(Plan { writes, pdb_patches, advanced, state_ranges, old_guid, guid, snapshot })
}

/// Sort `writes` by offset, rejecting any that overlap.
fn sort_disjoint(writes: &mut [(usize, Vec<u8>)]) -> Option<()> {
    writes.sort_unstable_by_key(|w| w.0);
    for pair in writes.windows(2) {
        if pair[0].0.checked_add(pair[0].1.len())? > pair[1].0 {
            return None;
        }
    }
    Some(())
}

pub fn finish_snapshot(par: &bald_par::Par, snapshot: Vec<u8>, image: &[u8]) -> Vec<u8> {
    finish_snapshot_digest(snapshot, bald_pe_incr_image::image::digest(par, image))
}
/// Finish with the digest of a fully prepared page overlay.
pub fn finish_snapshot_digest(mut snapshot: Vec<u8>, digest: [u8; 16]) -> Vec<u8> {
    snapshot[48..64].copy_from_slice(&digest);
    seal(snapshot)
}

/// Resolve module-stream ranges through the checked MSF directory and verify
/// each predecessor before any image, PDB or cache mutation.
pub struct PdbPlan {
    pub writes: Vec<(usize, Vec<u8>)>,
    pub len: usize,
}
/// Consume the plan so a successful resize cannot reuse old offsets.
/// On refusal both patch drivers discard the candidate without publishing it.
///
/// ```compile_fail,E0382
/// fn twice(plan: bald_pe_incremental::incremental::Plan) {
///     let _ = plan.into_image();
///     let _ = plan.into_image();
/// }
/// ```
pub fn prepare_pdb(
    par: &bald_par::Par,
    plan: Plan,
    bytes: &[u8],
    page_size: Option<u32>,
    phase: &mut dyn FnMut(&str),
) -> Result<(ImagePlan, PdbPlan), String> {
    let mut why = None;
    prepare_pdb_recorded(par, plan, bytes, page_size, phase, &mut why).ok_or_else(|| {
        why.map_or_else(
            || "the PDB does not match the patch snapshot".into(),
            |why| format!("the PDB update is outside the recorded proof: {why}"),
        )
    })
}

fn prepare_pdb_recorded(
    par: &bald_par::Par,
    plan: Plan,
    bytes: &[u8],
    page_size: Option<u32>,
    phase: &mut dyn FnMut(&str),
    why: &mut Option<String>,
) -> Option<(ImagePlan, PdbPlan)> {
    let reader = bald_pe_pdb::PatchReader::new(bytes)?;
    let guid = reader.guid_offset()?;
    if bytes.get(guid..guid.checked_add(16)?)? != plan.old_guid {
        return None;
    }
    let mut writes = vec![(guid, plan.guid.to_vec())];
    for patch in &plan.pdb_patches {
        let ranges = reader.ranges_from_end(patch.stream, patch.from_end, patch.bytes.len())?;
        let mut before = Vec::with_capacity(patch.bytes.len());
        let mut consumed = 0usize;
        for (offset, len) in ranges {
            before.extend_from_slice(bytes.get(offset..offset.checked_add(len)?)?);
            writes.push((offset, patch.bytes.get(consumed..consumed.checked_add(len)?)?.to_vec()));
            consumed += len;
        }
        if hash(&before).to_le_bytes() != patch.before {
            return None;
        }
    }
    sort_disjoint(&mut writes)?;
    if plan.advanced.iter().any(|c| c.has_pdb()) {
        let mut modified;
        let old = if plan.pdb_patches.is_empty() {
            bytes
        } else {
            modified = bytes.to_vec();
            for (at, bytes) in &writes {
                modified.get_mut(*at..at.checked_add(bytes.len())?)?.copy_from_slice(bytes);
            }
            &modified
        };
        let selected: Vec<_> = plan.advanced.iter().filter(|c| c.has_pdb()).collect();
        let objects: Vec<_> =
            selected.iter().map(|c| Some(vec![CoffObject::parse(&c.name, &c.object).ok()?])).collect::<Option<_>>()?;
        let changes: Vec<_> = selected.iter().zip(&objects).map(|(c, o)| c.module(par, o)).collect::<Option<_>>()?;
        let mut update = bald_pdb_incremental::incremental::prepare(
            par,
            (old, None),
            plan.guid,
            &changes,
            page_size,
            Default::default(),
            phase,
        )
        .map_err(|error| *why = Some(error))
        .ok()?;
        if !plan.pdb_patches.is_empty() && !update.repacked {
            // Page-local updates were computed against the module edits above;
            // those disjoint module edits must also reach the original PDB,
            // ahead of a header switch, which stays last.
            update.writes.splice(0..0, writes);
        }
        let mut new_states: BTreeMap<_, _> = update.states.into_iter().collect();
        let image = if new_states.is_empty() {
            plan.into_image()
        } else {
            plan.replacing(|module, encoded| {
                if let Some(state) = new_states.remove(&module) {
                    advanced::with_state(encoded, state)
                } else if let Some(repair) = &update.reindex {
                    advanced::reindex_types(encoded, repair)
                } else {
                    advanced::retire_type_ownership(encoded)
                }
            })?
        };
        if !new_states.is_empty() {
            return None;
        }
        return Some((image, PdbPlan { len: update.len, writes: update.writes }));
    }
    Some((plan.into_image(), PdbPlan { writes, len: bytes.len() }))
}

impl From<bald_relink_reason::Decline> for Miss {
    fn from(reason: bald_relink_reason::Decline) -> Self {
        Self {
            kind: reason.kind,
            cause: reason.cause,
            replace_cause: bald_relink_reason::Cause::Other,
            reason: reason.detail,
            changed: Vec::new(),
        }
    }
}

#[test]
fn resized_module_ranges_preserve_gaps_and_original_offsets() {
    let snapshot = |a: &[u8], b: &[u8]| {
        let mut out = vec![1];
        blob(&mut out, a);
        out.extend_from_slice(b"cd");
        blob(&mut out, b);
        out.push(2);
        out
    };
    for (a, b) in [(b"X".as_slice(), b"YZ".as_slice()), (b"X", b"F"), (b"BBB", b"F")] {
        let original = Plan {
            snapshot: snapshot(b"B", b"EF"),
            writes: vec![],
            guid: [0; 16],
            old_guid: [0; 16],
            state_ranges: vec![(0, 1, 9), (1, 12, 10)],
            pdb_patches: vec![],
            advanced: vec![],
        };
        let storage = original.snapshot.as_ptr();
        let changed = original
            .replacing(|i, old| {
                assert_eq!(old, [b"B".as_slice(), b"EF"][i]);
                Some([a, b][i].to_vec())
            })
            .unwrap();
        if (a.len(), b.len()) == (1, 2) {
            assert_eq!(storage, changed.snapshot.as_ptr());
        }
        assert_eq!(changed.snapshot, snapshot(a, b));
    }
}

#[test]
fn guid_site_validates_the_entire_extent_before_scheduling() {
    let guid = [7; 16];
    assert!(GuidSite::read(usize::MAX, &guid, &[]).unwrap().is_none());
    assert!(GuidSite::read(usize::MAX - 1, &guid, &[]).is_err());
    assert!(GuidSite::read(2, &guid, &[7; 17]).is_err());
    assert!(GuidSite::read(1, &guid, &[6; 17]).is_err());
    assert_eq!(GuidSite::read(1, &guid, &[7; 17]).unwrap().unwrap().0, 1);
}
