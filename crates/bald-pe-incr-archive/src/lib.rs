//! What a re-placing PE patch records about input archives: each one's
//! symbol index by member, so a patch can tell index changes its own
//! changed members make from ones that could select differently, and the
//! names a full link would bind to imports.

pub mod selection;
use bald_pe_incr_state::state::name_key;

#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct MemberKey(u64);

#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct ArchiveOffset(pub u64);

#[repr(transparent)]
#[derive(Clone, Copy)]
pub struct NameShare(pub u64);

/// Decode the key only after removing the order header from the wire index.
pub fn rows(members: &Members) -> impl Iterator<Item = (MemberKey, u64)> + '_ {
    members.iter().map(|&(key, sum)| (MemberKey(key), sum))
}

/// A member's key in a recorded index: a hash of its stable name.
pub fn member_key(name: &str) -> MemberKey {
    MemberKey(twox_hash::XxHash3_128::oneshot(name.as_bytes()) as u64)
}

/// A name's share of its member's index digest, the wrapping sum of its
/// names' shares: a patch works out which names a member gained or lost
/// by adding and taking away shares (`bald_pe_incr_expand`).
pub fn name_share(name: &[u8]) -> NameShare {
    const SEED: u64 = 0x6d65_6d62_6572;
    // Names of up to 240 bytes need no secret; longer ones fail without one,
    // and take the call that copies the default secret for any name.
    let hash = twox_hash::XxHash3_128::oneshot_with_seed_and_secret(SEED, &[], name)
        .unwrap_or_else(|_| twox_hash::XxHash3_128::oneshot_with_seed(SEED, name));
    NameShare(hash as u64)
}

/// A streaming hash that gathers short pieces: hashing each by itself costs
/// several times what copying it does.
struct Gathered {
    hash: twox_hash::XxHash3_128,
    pieces: Vec<u8>,
}

impl Gathered {
    const ROOM: usize = 4096;

    fn new() -> Self {
        Self { hash: twox_hash::XxHash3_128::new(), pieces: Vec::new() }
    }

    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        if self.pieces.len() + bytes.len() > self.pieces.capacity() && self.spill(bytes) {
            return;
        }
        self.pieces.extend_from_slice(bytes);
    }

    /// Hash the pieces so far, and `bytes` if they are too long to gather.
    #[cold]
    fn spill(&mut self, bytes: &[u8]) -> bool {
        self.hash.write(&self.pieces);
        self.pieces.clear();
        self.pieces.reserve_exact(Self::ROOM);
        let long = bytes.len() > Self::ROOM;
        if long {
            self.hash.write(bytes);
        }
        long
    }

    fn finish_128(mut self) -> u128 {
        self.hash.write(&self.pieces);
        self.hash.finish_128()
    }
}

/// An archive's opaque imports/bitcode digest and a versioned index containing
/// duplicate-provider order followed by per-member defined-name digests.
pub type Selection = ([u8; 16], Vec<(u64, u64)>);
/// A recorded index's (member key, digest) rows.
pub type Members = [(u64, u64)];

/// An archive's digest (`bald_pe_incremental::incremental::archive_digest_of`)
/// and its selection, in one walk of its index, hashing as it goes. The
/// selection is what a link reads from members it has no object for
/// (import records and bitcode), and the symbol index by member: which
/// members' symbols changed is all a patch needs to know. Members sharing
/// a name have no key and make the index unusable. Thin member bodies remain
/// independently guarded by their recorded source inputs.
pub fn digest_and_selection(archive: &bald_coff_archive::Archive<'_>) -> (Option<[u8; 16]>, Option<Selection>) {
    prove::<true>(archive)
}

/// The complete index/import/bitcode digest, without allocating selection
/// metadata. Body-only archive edits need no more detailed proof.
pub fn digest(archive: &bald_coff_archive::Archive<'_>) -> Option<[u8; 16]> {
    prove::<false>(archive).0
}

/// What a whole archive (`/WHOLEARCHIVE`, `--whole-archive`) loads: every
/// member, whatever its index says. Its digest covers the member list too,
/// so a member added, removed or renamed is a change a patch refuses;
/// body edits of the same members keep it.
pub fn whole_digest(archive: &bald_coff_archive::Archive<'_>) -> [u8; 16] {
    use bald_coff_archive::Member;
    let mut hash = twox_hash::XxHash3_128::new();
    hash.write(b"whole");
    hash.write(&digest(archive).unwrap_or([0; 16]));
    for (((_, member), name), at) in archive.members.iter().zip(&archive.names).zip(0u64..) {
        let kind = match member {
            Member::Coff(_) => 0u8,
            Member::Import(_) => 1,
            Member::Thin(_) => 2,
            Member::Meta => continue,
        };
        hash.write(&[kind]);
        let name: &str = name.as_ref();
        if let Member::Thin(path) = member {
            let path = path.as_os_str().as_encoded_bytes();
            hash.write(&(path.len() as u64).to_le_bytes());
            hash.write(path);
        } else if name.is_empty() {
            // Members sharing a name are known only by their place.
            hash.write(&at.to_le_bytes());
        }
        hash.write(&(name.len() as u64).to_le_bytes());
        hash.write(name.as_bytes());
    }
    hash.finish_128().to_le_bytes()
}

/// Whether `archive` still matches the digest a link recorded for it, as
/// an archive it selected members from or one it loaded whole.
pub fn matches(archive: &bald_coff_archive::Archive<'_>, recorded: [u8; 16]) -> bool {
    recorded != [0; 16] && (digest(archive) == Some(recorded) || whole_digest(archive) == recorded)
}

fn prove<const SELECT: bool>(archive: &bald_coff_archive::Archive<'_>) -> (Option<[u8; 16]>, Option<Selection>) {
    use bald_coff_archive::Member;
    let has_objects = archive.members.iter().any(|(_, member)| matches!(member, Member::Coff(_)));
    let mut digest = (!(archive.index.is_empty() && has_objects)).then(Gathered::new);
    let thin = archive.members.iter().any(|(_, member)| matches!(member, Member::Thin(_)));
    let mut by_member: Option<Vec<Option<u64>>> = SELECT.then(|| (0..archive.members.len()).map(|_| None).collect());
    let length = |len: usize| (len as u64).to_le_bytes();
    let mut rest = Gathered::new();
    let mut order = Gathered::new();
    // Index order chooses the first provider even if physical member order
    // stays fixed. Unique names may come and go independently; only duplicate
    // provider chains are an additional selection dependency.
    let mut first = rustc_hash::FxHashMap::with_capacity_and_hasher(
        if SELECT { archive.index.len() } else { 0 },
        Default::default(),
    );
    let mut location = None;
    for &(symbol, offset) in &archive.index {
        // Compiler archives group many symbols per member. Reuse that
        // lookup while still accepting arbitrary index order.
        let at = match location {
            Some((previous, at)) if previous == offset => at,
            _ => {
                let Ok(at) = archive.members.binary_search_by_key(&offset, |m| m.0) else {
                    return (None, None);
                };
                location = Some((offset, at));
                at
            }
        };
        let name = archive.names.get(at).map_or("", |name| name.as_ref());
        if SELECT {
            let previous = first.entry(symbol).or_insert(name);
            if *previous != name {
                order.write(&[0]);
                for bytes in [symbol, previous.as_bytes(), name.as_bytes()] {
                    order.write(&length(bytes.len()));
                    order.write(bytes);
                }
            }
        }
        if let Some(digest) = &mut digest {
            digest.write(&length(symbol.len()));
            digest.write(symbol);
            if name.is_empty() {
                // Members sharing a name are known only by their offset.
                digest.write(&length(usize::MAX));
                digest.write(&length(offset as usize));
            } else {
                digest.write(&length(name.len()));
                digest.write(name.as_bytes());
            }
        }
        if name.is_empty() {
            by_member = None;
        }
        if let Some(by_member) = &mut by_member {
            let names = by_member[at].get_or_insert(0);
            *names = names.wrapping_add(name_share(symbol).0);
        }
    }
    // What a link reads of members it has no object for: import records
    // and bitcode.
    for (_, member) in &archive.members {
        let body = match member {
            Member::Import(body) => *body,
            Member::Coff(body) => match bald_coff_types::sections::lto_bitcode(body) {
                Some(bitcode) => bitcode,
                None => continue,
            },
            Member::Thin(_) | Member::Meta => continue,
        };
        if let Some(digest) = &mut digest {
            digest.write(&length(body.len()));
            digest.write(body);
        }
        if SELECT {
            rest.write(&[1]);
            rest.write(&length(body.len()));
            rest.write(body);
        }
    }
    let selection = by_member.map(|by_member| {
        let mut members: Vec<(u64, u64)> = by_member
            .iter()
            .enumerate()
            .filter_map(|(at, names)| Some((member_key(&archive.names[at]).0, (*names)?)))
            .collect();
        selection::prepend_order(&mut members, order.finish_128(), thin);
        (rest.finish_128().to_le_bytes(), members)
    });
    (digest.map(|digest| digest.finish_128().to_le_bytes()), selection)
}

/// What a full incremental link records about its archives, each parsed
/// once: per archive its selection digest (`bald_pe_incremental`) and
/// index by member, and the names it would bind to imports.
pub fn record(
    par: &bald_par::Par,
    (paths, whole): (&[std::path::PathBuf], &rustc_hash::FxHashSet<std::path::PathBuf>),
    datas: &[&[u8]],
    delay_load: &[String],
    auto_import: bool,
    linear: bool,
) -> bald_pe_write_plan::ArchiveRecord {
    use bald_par::ParIteratorExt as _;
    use rayon::prelude::*;
    let parsed: Vec<(String, bool, Option<bald_coff_archive::Archive<'_>>)> = par
        .iter(paths)
        .zip(datas)
        .filter(|(_, data)| bald_coff_archive::is_archive(data))
        .map_par(|par, (path, data)| {
            let archive = bald_coff_archive::Archive::parse(par, data).ok();
            (path.display().to_string(), whole.contains(path), archive)
        })
        .collect();
    let (digests, indexes): (Vec<_>, Vec<_>) = par
        .iter(&parsed)
        .map(|(path, whole, archive)| {
            // A whole archive has no selection: any change to its member
            // list makes a patch refuse it (`whole_digest`).
            if *whole {
                return ((path.clone(), archive.as_ref().map_or([0; 16], whole_digest)), None);
            }
            let (digest, selection) = archive.as_ref().map_or((None, None), digest_and_selection);
            ((path.clone(), digest.unwrap_or([0; 16])), selection.map(|(rest, index)| (path.clone(), rest, index)))
        })
        .unzip();
    let archives: Vec<_> = parsed.into_iter().filter_map(|(path, _, archive)| Some((path, archive?))).collect();
    // An unreadable or unindexed archive, or a DLL linked directly, could
    // offer anything: no filter then.
    let objects = |archive: &bald_coff_archive::Archive<'_>| {
        archive.members.iter().any(|(_, member)| !matches!(member, bald_coff_archive::Member::Meta))
    };
    let offers = if archives.len() == digests.len()
        && !datas.iter().any(|data| data.starts_with(b"MZ"))
        && archives.iter().all(|(_, archive)| !archive.index.is_empty() || !objects(archive))
    {
        let count = archives.iter().map(|(_, archive)| archive.index.len()).sum();
        let names = archives.iter().flat_map(|(_, archive)| archive.index.iter().map(|&(symbol, _)| symbol));
        bald_pe_archive_offers::Offers::new(count, names)
    } else {
        bald_pe_archive_offers::Offers::default()
    };
    // Lazy extraction knows the selected member's spelling but not
    // whether it is unique. The complete walk has already marked the
    // shared names. Only regular, embedded objects can be pinned this way.
    let shared = par
        .iter(&archives)
        .filter_map(|(path, archive)| {
            let offsets: Vec<_> = archive
                .members
                .iter()
                .zip(&archive.names)
                .filter_map(|(&(offset, member), name)| {
                    let bald_coff_archive::Member::Coff(body) = member else { return None };
                    if !name.is_empty() {
                        return None;
                    }
                    Some((bald_pe_write_plan::coff_bytes_digest(body)?, offset))
                })
                .collect();
            (!offsets.is_empty()).then(|| bald_pe_write_plan::SharedMembers { path: path.clone(), offsets })
        })
        .collect();
    let (importable, auto_imports) = import_candidates(par, &archives, delay_load, auto_import);
    let ranks = (!auto_imports.is_empty() && linear).then(|| {
        let mut ranks = rustc_hash::FxHashMap::default();
        for (rank, path) in paths.iter().enumerate() {
            if let (Some(path), Ok(rank)) = (path.to_str(), u32::try_from(rank)) {
                // Repeated archive occurrences need their individual scan events.
                ranks.entry(path).and_modify(|old| *old = None).or_insert(Some(rank));
            }
        }
        ranks
    });
    let auto_imports = auto_imports
        .into_iter()
        .map(|(base, key, name)| {
            let rank = (|| {
                let ranks = ranks.as_ref()?;
                let at = importable.names.binary_search_by_key(&key, |entry| entry.0).ok()?;
                let spec = importable.specs.get(importable.entry(at).spec() as usize)?;
                ranks.get(spec.library.as_str()).copied().flatten()
            })()
            .unwrap_or(u32::MAX);
            (base, key, name, rank)
        })
        .collect();
    bald_pe_write_plan::ArchiveRecord {
        auto_imports,
        shared,
        digests,
        indexes: indexes.into_iter().flatten().collect(),
        importable,
        offers,
    }
}

fn import_at<'a>(archive: &bald_coff_archive::Archive<'a>, offset: u64) -> Option<&'a [u8]> {
    let at = archive.members.binary_search_by_key(&offset, |(offset, _)| *offset).ok()?;
    match archive.members[at].1 {
        bald_coff_archive::Member::Import(body) => Some(body),
        bald_coff_archive::Member::Coff(_) | bald_coff_archive::Member::Thin(_) | bald_coff_archive::Member::Meta => {
            None
        }
    }
}

fn import_candidates(
    par: &bald_par::Par,
    archives: &[(String, bald_coff_archive::Archive<'_>)],
    delay_load: &[String],
    auto_import: bool,
) -> (bald_pe_write_plan::Importable, Vec<(u128, u128, Vec<u8>)>) {
    use rayon::prelude::*;
    use rustc_hash::FxHashMap;
    // Names import members offer, then each one's first definer.
    let offers: Vec<Vec<&[u8]>> = par
        .iter(archives)
        .map(|(_, archive)| {
            archive
                .index
                .iter()
                .filter(|&&(_, offset)| import_at(archive, offset).is_some())
                .map(|&(name, _)| name)
                .collect()
        })
        .collect();
    let mut offered: rustc_hash::FxHashSet<&[u8]> = offers.into_iter().flatten().collect();
    if auto_import {
        let bare: Vec<_> = offered.iter().filter_map(|name| name.strip_prefix(b"__imp_")).collect();
        offered.extend(bare);
    }
    // Per archive: (name, its import member's body if it is one).
    type Definers<'a> = Vec<(&'a [u8], Option<(&'a [u8], &'a str)>)>;
    let candidates: Vec<Definers<'_>> = par
        .iter(archives)
        .map(|(path, archive)| {
            archive
                .index
                .iter()
                .filter(|(name, _)| offered.contains(name))
                .map(|&(name, offset)| (name, import_at(archive, offset).map(|body| (body, path.as_str()))))
                .collect()
        })
        .collect();
    let mut first: FxHashMap<&[u8], Option<(&[u8], &str)>> = FxHashMap::default();
    for (name, body) in candidates.into_iter().flatten() {
        first.entry(name).or_insert(body);
    }
    let mut auto_imports = Vec::new();
    if auto_import {
        for (&name, &candidate) in &first {
            let Some(bare) = name.strip_prefix(b"__imp_") else {
                continue;
            };
            let Some((body, _)) = candidate else {
                continue;
            };
            let Ok(import) = bald_coff_archive::parse_short_import(body) else {
                continue;
            };
            if import.import_type != bald_coff_archive::IMPORT_TYPE_DATA
                || delay_load.iter().any(|dll| dll.as_bytes().eq_ignore_ascii_case(&import.dll))
            {
                continue;
            }
            // A native bare provider keeps this candidate dormant. Retain the
            // data IAT's provenance so retiring that provider can activate it.
            // A different import's bare definition still wins in archive order.
            if first.get(bare).is_some_and(|provider| provider.is_some_and(|(other, _)| !std::ptr::eq(other, body))) {
                continue;
            }
            auto_imports.push((name_key(bare), name_key(name), name.to_vec()));
        }
        auto_imports.sort_unstable();
    }
    let mut out = bald_pe_write_plan::Importable::default();
    let mut specs: FxHashMap<bald_pe_write_plan::ImportSpec, u32> = FxHashMap::default();
    for (name, body) in first {
        let Some((import, library)) =
            body.and_then(|(b, library)| Some((bald_coff_archive::parse_short_import(b).ok()?, library)))
        else {
            continue;
        };
        let delayed = delay_load.iter().any(|dll| dll.as_bytes().eq_ignore_ascii_case(&import.dll));
        // A CODE export can itself begin with __imp_. The short import's
        // exact advertised names determine the role, not its spelling prefix.
        let slot = if name == import.name.as_slice() {
            false
        } else if name.strip_prefix(b"__imp_") == Some(import.name.as_slice()) {
            true
        } else {
            continue;
        };
        if delayed
            // Code (0) and data (1); a constant (2) has no slot to bind.
            || import.import_type > 1
            || (!slot && import.import_type != bald_coff_archive::IMPORT_TYPE_CODE)
        {
            continue;
        }
        let spec = bald_pe_write_plan::ImportSpec {
            name: import.ordinal().is_none().then_some(import.import_name),
            dll: import.dll,
            hint: import.ordinal_or_hint,
            library: library.to_owned(),
        };
        let next = out.specs.len() as u32;
        let index = *specs.entry(spec.clone()).or_insert_with(|| {
            out.specs.push(spec);
            next
        });
        out.names.push((name_key(name), index << 1 | u32::from(!slot)));
    }
    out.names.sort_unstable();
    (out, auto_imports)
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_binary_read::endian::{ByteOrder, Le};

    #[test]
    fn gathered_pieces_hash_as_one() {
        let bytes: Vec<u8> = (0..60_000u32).map(|i| (i * 13) as u8).collect();
        for lengths in [&[][..], &[3, 8, 4080, 5, 1], &[4096, 1], &[1, 4097, 8, 20_000, 4095, 2], &[0, 300, 0]] {
            let (mut gathered, mut at) = (Gathered::new(), 0);
            for &length in lengths {
                gathered.write(&bytes[at..at + length]);
                at += length;
            }
            assert_eq!(gathered.finish_128(), twox_hash::XxHash3_128::oneshot(&bytes[..at]), "{lengths:?}");
        }
    }

    /// The selection as defined: every name gathered, then hashed.
    fn selection_of(archive: &bald_coff_archive::Archive<'_>) -> Option<Selection> {
        // An archive without an index (a Rust facade crate's rlib) offers a
        // link nothing: its selection is empty.
        let mut rest = Vec::new();
        let mut order = Vec::new();
        for (i, &(symbol, offset)) in archive.index.iter().enumerate() {
            let first = archive.index[..i].iter().find(|&&(name, _)| name == symbol);
            if let Some(&(_, previous)) = first {
                let name_at = |offset| {
                    let at = archive.members.binary_search_by_key(&offset, |m| m.0).unwrap();
                    archive.names[at].as_bytes()
                };
                if name_at(previous) != name_at(offset) {
                    order.push(0);
                    for bytes in [symbol, name_at(previous), name_at(offset)] {
                        order.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
                        order.extend_from_slice(bytes);
                    }
                }
            }
        }
        for (_, member) in &archive.members {
            let body = match member {
                bald_coff_archive::Member::Import(body) => body,
                bald_coff_archive::Member::Coff(body) => match bald_coff_types::sections::lto_bitcode(body) {
                    Some(bitcode) => bitcode,
                    None => continue,
                },
                bald_coff_archive::Member::Thin(_) => continue,
                bald_coff_archive::Member::Meta => continue,
            };
            rest.push(1);
            rest.extend_from_slice(&(body.len() as u64).to_le_bytes());
            rest.extend_from_slice(body);
        }
        // Each member's names' shares, summed.
        let mut entries: Vec<(usize, &[u8])> = Vec::with_capacity(archive.index.len());
        for &(symbol, offset) in &archive.index {
            let at = archive.members.binary_search_by_key(&offset, |(offset, _)| *offset).ok()?;
            if archive.names.get(at)?.is_empty() {
                return None;
            }
            entries.push((at, symbol));
        }
        entries.sort_by_key(|entry| entry.0);
        let mut members: Vec<(u64, u64)> = entries
            .chunk_by(|a, b| a.0 == b.0)
            .map(|group| {
                let sum = group.iter().fold(0u64, |sum, (_, name)| sum.wrapping_add(super::name_share(name).0));
                (member_key(&archive.names[group[0].0]).0, sum)
            })
            .collect();
        super::selection::prepend_order(
            &mut members,
            twox_hash::XxHash3_128::oneshot(&order),
            archive.members.iter().any(|(_, member)| matches!(member, bald_coff_archive::Member::Thin(_))),
        );
        Some((twox_hash::XxHash3_128::oneshot(&rest).to_le_bytes(), members))
    }

    #[test]
    fn one_walk_matches_the_definitions() {
        let exports: Vec<bald_pe_write_types::ExportSymbol> = (0..40)
            .map(|i| bald_pe_write_types::ExportSymbol {
                target: None,
                name: format!("function_{i}").into(),
                ordinal: i + 1,
                explicit_ordinal: false,
                is_data: i % 7 == 0,
                noname: false,
                private: false,
                is_constant: false,
                renames: None,
            })
            .collect();
        let mut data =
            bald_pe_implib::import_library(bald_coff_types::IMAGE_FILE_MACHINE_AMD64, b"example.dll", &exports)
                .unwrap();
        // Its members all share the DLL's name, as lld-link's do; name
        // each for itself so the index has keys.
        let mut at = 8;
        for i in 0.. {
            if at >= data.len() {
                break;
            }
            let size: usize = std::str::from_utf8(&data[at + 48..at + 58]).unwrap().trim().parse().unwrap();
            if i > 0 {
                let name = format!("m{i}/{:<16}", "");
                data[at..at + 16].copy_from_slice(&name.as_bytes()[..16]);
            }
            at += 60 + size + (size & 1);
        }
        let archive = bald_test_support_par::par(|par| bald_coff_archive::Archive::parse(par, &data)).unwrap();
        assert!(!archive.index.is_empty());
        let (digest, selection) = digest_and_selection(&archive);
        assert_eq!(super::digest(&archive), digest);
        assert_eq!(digest, bald_pe_incremental::incremental::archive_digest_of(&archive));
        assert!(digest.is_some());
        assert_eq!(selection, selection_of(&archive));
        assert!(selection.is_some_and(|s| !s.1.is_empty()));
    }
    #[test]
    fn fat_lto_payloads_are_opaque_archive_dependencies() {
        use bald_coff_archive::{Archive, Member};
        let mut body = vec![0; 86];
        body[..4].copy_from_slice(&[0x64, 0x86, 1, 0]);
        Le::put_at(&mut body, 8, 72u32);
        body[20..22].copy_from_slice(b"/4");
        Le::put_at(&mut body, 36, 12u32);
        Le::put_at(&mut body, 40, 60u32);
        body[60..64].copy_from_slice(b"BC\xc0\xde");
        Le::put_at(&mut body, 72, 14u32);
        body[76..].copy_from_slice(b".llvm.lto\0");
        let prove = |bytes: &[u8]| {
            let archive = Archive {
                members: vec![(1, Member::Coff(bytes))],
                names: vec!["fat".into()],
                index: vec![(b"value", 1)],
                sorted_index: Default::default(),
            };
            let proof = digest_and_selection(&archive);
            assert_eq!(proof.0, digest(&archive));
            assert_eq!(proof.0, bald_pe_incremental::incremental::archive_digest_of(&archive));
            assert_eq!(proof.1, selection_of(&archive));
            proof
        };
        let original = prove(&body);
        body[4] = 1; // Native COFF metadata is outside the IR dependency.
        assert_eq!(original, prove(&body));
        body[64] = 1;
        let edited = prove(&body);
        assert_ne!(original.0, edited.0);
        assert_ne!(original.1.as_ref().unwrap().0, edited.1.as_ref().unwrap().0);
        body[60] = 0;
        let native = prove(&body);
        assert_ne!(edited.0, native.0);
        body[64] = 2;
        assert_eq!(native, prove(&body));
    }

    #[test]
    fn auto_import_candidates_prove_bare_and_iat_archive_precedence() {
        use bald_coff_archive::{Archive, Member};
        type Candidates = (bald_pe_write_plan::Importable, Vec<(u128, u128, Vec<u8>)>);
        fn candidates(archives: &[(String, Archive<'_>)], delay_load: &[String], auto_import: bool) -> Candidates {
            bald_test_support_par::par(|par| super::import_candidates(par, archives, delay_load, auto_import))
        }
        let export = bald_pe_write_types::ExportSymbol {
            target: None,
            name: "value".into(),
            ordinal: 1,
            explicit_ordinal: false,
            is_data: true,
            noname: false,
            private: false,
            is_constant: false,
            renames: None,
        };
        // This proof covers short import records, as emitted by lld-link.
        // GNU import libraries instead carry native COFF members.
        let data = bald_pe_implib::lld_link_import_library(
            bald_coff_types::IMAGE_FILE_MACHINE_AMD64,
            b"provider.dll",
            &[export],
            false,
        )
        .unwrap();
        let parsed = bald_test_support_par::par(|par| Archive::parse(par, &data)).unwrap();
        let body = parsed
            .members
            .iter()
            .find_map(|(_, member)| match member {
                Member::Import(body)
                    if bald_coff_archive::parse_short_import(body).is_ok_and(|import| import.name == "value") =>
                {
                    Some(*body)
                }
                Member::Coff(_) | Member::Thin(_) | Member::Import(_) | Member::Meta => None,
            })
            .unwrap();
        let import = || Archive {
            members: vec![(1, Member::Import(body))],
            names: vec!["import".into()],
            index: vec![(b"__imp_value", 1)],
            sorted_index: Default::default(),
        };
        let real = |name: &'static [u8]| Archive {
            members: vec![(1, Member::Coff(b"real"))],
            names: vec!["real".into()],
            index: vec![(name, 1)],
            sorted_index: Default::default(),
        };
        let expected = vec![(super::name_key(b"value"), super::name_key(b"__imp_value"), b"__imp_value".to_vec())];
        assert_eq!(candidates(&[("import".into(), import())], &[], true).1, expected);
        assert!(candidates(&[("import".into(), import())], &["PROVIDER.DLL".into()], true).1.is_empty());
        for archives in [
            vec![("real".into(), real(b"value")), ("import".into(), import())],
            vec![("import".into(), import()), ("real".into(), real(b"value"))],
        ] {
            assert_eq!(candidates(&archives, &[], true).1, expected);
        }
        assert!(
            candidates(&[("real".into(), real(b"__imp_value")), ("import".into(), import())], &[], true).1.is_empty()
        );
        assert!(candidates(&[("import".into(), import())], &[], false).1.is_empty());
    }
}
