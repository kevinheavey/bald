#![forbid(unsafe_code)]

//! How much of the libraries an edit rebuilt changed, told while they are read.
//!
//! Cargo rebuilds each library that depends on the crate edited, and few of their members are others than they were: on
//! Zed 2.4 GB were hashed, and each member proved against the image, to be told that 200 MB of them had changed, seven
//! times what a patch places sooner than a full link. The full link noted what each member it read hashes to, so the
//! libraries read first can say so.
use bald_elf_archive_patch::regular_members;
use bald_input_cache_format::{CacheHeader, Loaded};
use bald_input_name::MetadataIdentity;
use rustc_hash::FxHashMap;
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};

/// What a member's bytes count as in a link of an image of a size, if not each as one.
pub type Cost = Option<(fn(&[u8], usize) -> usize, usize)>;

/// The bytes of the members found changed, up to `most`.
pub struct Noted<'l> {
    of: (&'l Path, &'l Loaded<'l>),
    most: u64,
    cost: Cost,
    /// The key of a member that is the same in every build, by its key in the cache.
    stable: fn(&str) -> String,
    members: bald_par::RaceOnce<FxHashMap<String, u64>>,
    changed: AtomicU64,
}

impl<'l> Noted<'l> {
    /// For the link that `loaded`, the cache at `cache`, records.
    pub fn new(cache: &'l Path, loaded: &'l Loaded<'l>, (most, cost): (u64, Cost), stable: fn(&str) -> String) -> Self {
        let members = bald_par::RaceOnce::new();
        Self { of: (cache, loaded), most, cost, stable, members, changed: AtomicU64::new(0) }
    }

    /// Read what the link noted, for libraries of `bytes` in all: `add` counts nothing before. Not where they are within
    /// the limit whatever changed. After a patch the notes are another image's, and there are none.
    pub fn expect(&self, par: &bald_par::Par, bytes: u64) {
        if bytes <= self.most {
            return;
        }
        self.members.get_or_init(par, |par| {
            let (cache, loaded) = self.of;
            let scope = [&loaded.generation[..], CacheHeader::output_identity_patch(loaded.output()).bytes()].concat();
            let noted = bald_input_member_hashes::load_agreed(par, cache, &scope, self.stable);
            noted.into_iter().collect()
        });
    }

    /// Count the members of the library `archive`, by its name in the cache, that are not what the link noted. Its bytes
    /// `data` hash to `hash`. A member the link did not note counts for nothing.
    pub fn add(&self, archive: &str, data: &[u8], hash: u64) {
        let Some(noted) = self.members.get().filter(|noted| !noted.is_empty() && data.starts_with(b"!<arch>\n")) else {
            return;
        };
        let hash = bald_input_fingerprint::archive::member_hash(data, hash);
        let changed = |&(name, member): &(&str, &[u8])| {
            let key = (self.stable)(&format!("{archive}({name})"));
            noted.get(&key).is_some_and(|&was| was != hash(member))
        };
        let cost =
            |(_, member): (&str, &[u8])| self.cost.map_or(member.len(), |(cost, size)| cost(member, size)) as u64;
        let bytes = regular_members(data).unwrap_or_default().into_iter().filter(changed).map(cost).sum();
        self.changed.fetch_add(bytes, Ordering::Relaxed);
    }

    /// The bytes that changed, and the limit, once they are past it.
    pub fn exceeded(&self) -> Option<(u64, u64)> {
        let changed = self.changed.load(Ordering::Relaxed);
        (changed > self.most).then_some((changed, self.most))
    }
}

/// The members of an archive, `archive` in the cache and at `disk`, whose size is not the one the link recorded
/// for them: their bytes, and how many they are. A member it did not
/// record, or one of the same size, counts for nothing: this is the least
/// an edit rebuilt.
///
/// `rustc` names a codegen unit's object after the session that built it,
/// so every member of a library it rebuilds has another name than the link
/// recorded: such a member is told by its name in every build.
pub fn resized(
    loaded: &Loaded<'_>,
    (archive, disk, observed): (&str, &str, Option<MetadataIdentity>),
    cost: impl Fn(&[u8]) -> usize,
) -> (u64, usize) {
    let mapped = bald_input_patch_bytes::InputBytes::map(disk, observed, u64::MAX);
    let Some((bytes, _)) = mapped else {
        return (0, 0);
    };
    let members = regular_members(&bytes).unwrap_or_default();
    let unit = bald_rustc_unit_name::unit_name;
    // The recorded members by their unit names, if any member has one of
    // its own; a unit two members share tells neither.
    let units = std::cell::OnceCell::new();
    let recorded = || {
        let mut units: FxHashMap<String, Option<u64>> = FxHashMap::default();
        for (key, entry) in loaded.index.iter() {
            let member = std::str::from_utf8(key).ok().and_then(|key| key.strip_prefix(archive));
            if let Some(member) = member.and_then(|member| member.strip_prefix('(')?.strip_suffix(')')) {
                units.entry(unit(member).into_owned()).and_modify(|size| *size = None).or_insert(Some(entry.size));
            }
        }
        units
    };
    let was = |name: &str| match loaded.index.get(format!("{archive}({name})").as_bytes()) {
        Some(entry) => Some(entry.size),
        None => {
            Some(unit(name)).filter(|unit| unit != name).and_then(|unit| *units.get_or_init(recorded).get(&*unit)?)
        }
    };
    let resized = members.iter().filter(|(name, data)| was(name).is_some_and(|size| size != data.len() as u64));
    resized.fold((0, 0), |(bytes, count), (_, data)| (bytes + cost(data) as u64, count + 1))
}
