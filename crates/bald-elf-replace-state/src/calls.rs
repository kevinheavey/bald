//! Sparse source identities and contributor counts for GNU PIE call binding.

use bald_binary_read::endian::{ByteOrder, Le};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
pub type Identity = (u32, u64, u64);
const MAGIC: &[u8; 8] = b"BALDHCLS";
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Proof {
    aliases: Vec<(Identity, u32)>,
    groups: Vec<(u32, u32, bool)>,
}
impl Proof {
    fn new(sources: impl Iterator<Item = (Identity, u32, u32, bool)>) -> Option<Self> {
        let (mut aliases, mut groups) = (BTreeMap::new(), BTreeMap::<u32, (BTreeSet<_>, bool)>::new());
        for (source, target, owner, fixed) in sources {
            if aliases.insert(source, target).is_some_and(|old| old != target) {
                return None;
            }
            let group = groups.entry(target).or_default();
            group.0.insert((owner, source));
            group.1 |= fixed;
        }
        Some(Self {
            aliases: aliases.into_iter().collect(),
            groups: groups
                .into_iter()
                .map(|(id, (owners, fixed))| Some((id, u32::try_from(owners.len()).ok()?, fixed)))
                .collect::<Option<_>>()?,
        })
    }
    /// Whether the saved link has any hidden-call source identities.
    pub fn is_empty(&self) -> bool {
        self.aliases.is_empty()
    }
    pub fn contains(&self, source: &Identity) -> bool {
        self.aliases.binary_search_by_key(source, |&(key, _)| key).is_ok()
    }
    pub fn session(self) -> Session {
        Session { proof: self, pending: bald_par::Once::new() }
    }
}
type Deltas = Vec<(u32, i32, Option<Identity>)>;
/// One immutable proof shared by all attempts, including image callbacks.
pub struct Session {
    proof: Proof,
    pending: bald_par::Once<Deltas>,
}
/// Dropping an unaccepted attempt leaves the session unchanged.
pub struct Changes<'a> {
    owner: &'a Session,
    deltas: Deltas,
}
impl Changes<'_> {
    pub fn first_calls(&self) -> impl Iterator<Item = Identity> {
        self.deltas.iter().filter_map(|d| d.2)
    }
    pub fn accept(self) -> Result<(), &'static str> {
        self.owner.pending.set(self.deltas).map_err(|_| "GNU hidden-call changes already accepted")
    }
}
impl Session {
    pub fn proof(&self) -> &Proof {
        &self.proof
    }
    pub fn finish(self) -> Option<Update> {
        Some(Update(self.proof, self.pending.into_inner()?))
    }
    /// Aggregate deltas by group. Also report sources whose target changes
    /// between zero callers and some callers, changing its GNU binding.
    pub fn changes(&self, changes: &[(Identity, i32)]) -> Result<(Changes<'_>, Vec<(Identity, bool)>), String> {
        let mut sources = BTreeMap::<Identity, i32>::new();
        for &(key, delta) in changes {
            let total = sources.entry(key).or_default();
            *total = total.checked_add(delta).ok_or("GNU hidden-call source delta overflows")?;
        }
        let mut groups = BTreeMap::<u32, i32>::new();
        let mut fresh = Vec::new();
        let next = self.proof.groups.last().map_or(Some(0), |&(id, _, _)| id.checked_add(1));
        let mut next = next.ok_or("too many call groups")?;
        for (key, delta) in sources.into_iter().filter(|&(_, delta)| delta != 0) {
            match self.proof.aliases.binary_search_by_key(&key, |&(key, _)| key) {
                Ok(alias) => {
                    let total = groups.entry(self.proof.aliases[alias].1).or_default();
                    *total = total.checked_add(delta).ok_or("GNU hidden-call group delta overflows")?;
                }
                Err(_) if delta > 0 => {
                    fresh.push((next, delta, Some(key)));
                    next = next.checked_add(1).ok_or("too many call groups")?;
                }
                Err(_) => return Err("a call the link did not record to a hidden GNU PIE target goes".into()),
            }
        }
        let groups: Vec<_> = groups.into_iter().filter(|&(_, delta)| delta != 0).collect();
        let mut turned = Vec::new();
        for &(id, delta) in &groups {
            let index = self
                .proof
                .groups
                .binary_search_by_key(&id, |&(id, _, _)| id)
                .map_err(|_| "the GNU hidden-call group is missing")?;
            let (_, count, fixed) = self.proof.groups[index];
            let next = i64::from(count) + i64::from(delta);
            if next < 0 || next > i64::from(u32::MAX) {
                return Err("changed calls to a hidden GNU PIE target need a full link".into());
            }
            if !fixed && (count == 0) != (next == 0) {
                let sources = self.proof.aliases.iter().filter(|&&(_, group)| group == id);
                turned.extend(sources.map(|&(source, _)| (source, next > 0)));
            }
        }
        let deltas = groups.into_iter().map(|(id, delta)| (id, delta, None)).chain(fresh).collect();
        Ok((Changes { owner: self, deltas }, turned))
    }
}
pub struct Update(Proof, Deltas);
impl Update {
    pub fn commit(mut self) -> Proof {
        self.0.apply(&self.1);
        self.0
    }
}
impl Proof {
    fn apply(&mut self, changes: &[(u32, i32, Option<Identity>)]) {
        for &(id, delta, fresh) in changes {
            if let Some(source) = fresh {
                let count = u32::try_from(delta).expect("proved first call");
                let at = self.aliases.partition_point(|&(key, _)| key < source);
                self.aliases.insert(at, (source, id));
                let at = self.groups.partition_point(|&(group, _, _)| group < id);
                self.groups.insert(at, (id, count, false));
                continue;
            }
            let index = self.groups.binary_search_by_key(&id, |&(id, _, _)| id).expect("proved group");
            self.groups[index].1 =
                u32::try_from(i64::from(self.groups[index].1) + i64::from(delta)).expect("proved count");
        }
    }
    fn encode(&self, generation: [u8; 16]) -> Vec<u8> {
        let mut bytes = MAGIC.to_vec();
        bytes.extend_from_slice(&generation);
        bytes.extend_from_slice(&(self.aliases.len() as u32).to_le_bytes());
        bytes.extend_from_slice(&(self.groups.len() as u32).to_le_bytes());
        for &((len, hash, confirm), group) in &self.aliases {
            bytes.extend_from_slice(&len.to_le_bytes());
            bytes.extend_from_slice(&hash.to_le_bytes());
            bytes.extend_from_slice(&confirm.to_le_bytes());
            bytes.extend_from_slice(&group.to_le_bytes());
        }
        for &(group, count, fixed) in &self.groups {
            bytes.extend_from_slice(&group.to_le_bytes());
            bytes.extend_from_slice(&count.to_le_bytes());
            bytes.extend_from_slice(&u32::from(fixed).to_le_bytes());
        }
        let check = bald_input_cache_check::blob_check(&bytes);
        bytes.extend_from_slice(&check.to_le_bytes());
        bytes
    }
    fn decode(bytes: &[u8], generation: &[u8; 16]) -> Option<Self> {
        let end = bytes.len().checked_sub(4)?;
        let u32_at = |at| Le::read::<u32>(bytes, at);
        let u64_at = |at| Le::read::<u64>(bytes, at);
        if bytes.get(..8)? != MAGIC
            || bytes.get(8..24)? != generation
            || bald_input_cache_check::blob_check(bytes.get(..end)?) != u32_at(end)?
        {
            return None;
        }
        let (aliases, groups) = (u32_at(24)? as usize, u32_at(28)? as usize);
        let grouped = 32usize.checked_add(aliases.checked_mul(24)?)?;
        if grouped.checked_add(groups.checked_mul(12)?)? != end {
            return None;
        }
        let aliases: Vec<_> = (0..aliases)
            .map(|i| {
                let at = 32 + i * 24;
                Some(((u32_at(at)?, u64_at(at + 4)?, u64_at(at + 12)?), u32_at(at + 20)?))
            })
            .collect::<Option<_>>()?;
        let groups: Vec<_> = (0..groups)
            .map(|i| {
                let at = grouped + i * 12;
                Some((
                    u32_at(at)?,
                    u32_at(at + 4)?,
                    match u32_at(at + 8)? {
                        0 => false,
                        1 => true,
                        _ => return None,
                    },
                ))
            })
            .collect::<Option<_>>()?;
        if !aliases.windows(2).all(|p| p[0].0 < p[1].0)
            || !groups.windows(2).all(|p| p[0].0 < p[1].0)
            || aliases.iter().any(|&(_, id)| groups.binary_search_by_key(&id, |&(id, _, _)| id).is_err())
        {
            return None;
        }
        Some(Self { aliases, groups })
    }
    pub fn save(&self, cache: &Path, generation: [u8; 16]) {
        let path = bald_input_cache_io::side_file(cache, ".elf-hidden-calls");
        bald_input_cache_io::write_side_record(&path, self.encode(generation));
    }
}
/// An explicit empty proof distinguishes no sensitive calls from missing provenance.
pub fn write(cache: &Path, generation: [u8; 16], sources: impl Iterator<Item = (Identity, u32, u32, bool)>) {
    match Proof::new(sources) {
        Some(proof) => proof.save(cache, generation),
        None => {
            let _ = invalidate(cache);
        }
    }
}
pub fn read(cache: &Path, generation: &[u8; 16]) -> Result<Proof, String> {
    let bytes = std::fs::read(bald_input_cache_io::side_file(cache, ".elf-hidden-calls"))
        .map_err(|_| "the GNU hidden-call proof is missing or unreadable")?;
    Proof::decode(&bytes, generation).ok_or_else(|| "the GNU hidden-call proof is stale or damaged".into())
}
/// Before a changed-count output transaction, absence makes interruption fail closed.
pub fn invalidate(cache: &Path) -> Result<(), String> {
    std::fs::remove_file(bald_input_cache_io::side_file(cache, ".elf-hidden-calls"))
        .map_err(|_| "the GNU hidden-call proof cannot be invalidated".into())
}
