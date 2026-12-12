use bald_input_cache_state::CacheRecorder;
use bald_input_types::CacheRecordId;
use rustc_hash::FxHashMap;
use std::collections::BTreeMap;

pub struct Source<'a, T> {
    pub path: String,
    pub member: String,
    pub data: &'a [u8],
    pub record: Option<CacheRecordId>,
    pub payload: T,
}
pub struct Group<T> {
    pub placement: [u8; 16],
    pub content_hash: u64,
    pub members: Vec<(String, T)>,
}
mod pending {
    use super::{CacheRecordId, CacheRecorder, Group};

    // Keep the outgoing member buffer intact. Only push can extend either column.
    pub(super) struct Pending<T> {
        members: Vec<(String, T)>,
        records: Vec<Option<CacheRecordId>>,
    }
    impl<T> Pending<T> {
        pub(super) fn new() -> Self {
            Self { members: Vec::new(), records: Vec::new() }
        }
        pub(super) fn push(&mut self, name: String, payload: T, record: Option<CacheRecordId>) {
            self.members.push((name, payload));
            self.records.push(record);
        }
        pub(super) fn finish(self, cache: CacheRecorder<'_>, content_hash: u64) -> Option<Group<T>> {
            self.finish_with(content_hash, |id| {
                cache.with_record_jobs(id, |jobs| {
                    crate::object(jobs.iter().map(|job| (job.section.index(), job.output_offset)))
                })
            })
        }
        fn finish_with(
            self,
            content_hash: u64,
            mut lookup: impl FnMut(CacheRecordId) -> Option<[u8; 16]>,
        ) -> Option<Group<T>> {
            let mut keys = Vec::with_capacity(self.records.len());
            for (record, (member, _)) in self.records.iter().zip(&self.members) {
                keys.push((member.as_str(), lookup((*record)?)?));
            }
            Some(Group { placement: crate::group(keys), content_hash, members: self.members })
        }
    }
    #[test]
    fn repeated_names_keep_payload_order_and_record_identity() {
        let mut pending = Pending::new();
        for (name, id) in [("a", 3), ("", 2), ("a", 1)] {
            pending.push(name.into(), id, CacheRecordId::from_index(id));
        }
        let buffer = pending.members.as_ptr();
        let group = pending.finish_with(42, |id| Some([id.index() as u8; 16])).unwrap();
        assert_eq!(group.members.as_ptr(), buffer);
        assert_eq!(group.members[0].1, 3);
        assert_eq!(group.placement, crate::group(vec![("a", [1; 16]), ("a", [3; 16]), ("", [2; 16])]));
        let mut missing = Pending::new();
        missing.push(String::new(), (), None);
        assert!(missing.finish_with(0, |_| panic!()).is_none());
    }
}
use pending::Pending;
pub fn record<T: Send>(cache: CacheRecorder<'_>, sources: Vec<Source<'_, T>>, emit: impl FnMut(Group<T>)) {
    // Grouped under the notes' lock, emitted after it.
    let found: Vec<Group<T>> = cache.read().with_recorded_inputs(|notes| {
        let by_path: FxHashMap<_, _> = notes.iter().map(|note| (note.path.as_str(), note)).collect();
        let mut by_data = None;
        let mut groups: BTreeMap<&str, Pending<T>> = BTreeMap::new();
        for source in sources {
            let note = by_path
                .get(source.path.as_str())
                .copied()
                .filter(|note| !note.data.starts_with(bald_ar::THIN_MAGIC))
                .or_else(|| {
                    let by_data = by_data.get_or_insert_with(|| {
                        notes
                            .iter()
                            .map(|note| ((note.data.as_ptr() as usize, note.data.len()), note))
                            .collect::<FxHashMap<_, _>>()
                    });
                    by_data.get(&(source.data.as_ptr() as usize, source.data.len())).copied()
                });
            let Some(note) = note else { continue };
            let member = if note.path == source.path { source.member } else { String::new() };
            groups.entry(note.path.as_str()).or_insert_with(Pending::new).push(member, source.payload, source.record);
        }
        let mut found = Vec::new();
        for (path, group) in groups {
            let Some(note) = by_path.get(path) else {
                continue;
            };
            let hash = note.content_hash.unwrap_or_else(|| bald_input_fingerprint::probe_hash(note.data));
            if let Some(group) = group.finish(cache, hash) {
                found.push(group);
            }
        }
        found
    });
    found.into_iter().for_each(emit);
}
