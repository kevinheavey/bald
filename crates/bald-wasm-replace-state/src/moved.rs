//! A small note tied to the original placement state by its checksum.
//! In-place patches keep the original member names, including offsets,
//! even across archive rebuilds. Keep both hashes so we can check the
//! entire chain back to the full link when a re-place needs the state.
use super::{Checksum, Cursor, State, moved_path};
use bald_failure::Failure;
use std::collections::BTreeMap;
use std::path::Path;

const STAMP: &[u8; 8] = b"BWAMOVE1";
const MEMBERS: &[u8; 8] = b"BWAMOVE2";

pub(super) struct Note {
    pub output: (u64, u64),
    members: BTreeMap<String, (u64, u64)>,
}

impl Note {
    pub fn read(cache: &Path, sum: [u8; 8], original: (u64, u64)) -> Option<Self> {
        let base = Self { output: original, members: BTreeMap::new() };
        let note = match bald_input_cache_io::read_regular(&moved_path(cache)) {
            Ok(bytes) => bytes,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Some(base),
            Err(_) => return None,
        };
        let mut input = Cursor::new(Checksum::unseal(&note)?);
        let tag = input.take(8)?;
        if input.take(8)? != sum {
            // A full link replaced the state before removing the old note.
            return Some(base);
        }
        let output = (input.word()?, input.word()?);
        let mut members = BTreeMap::new();
        if tag == MEMBERS {
            for _ in 0..input.count::<24>()? {
                let name = input.string()?;
                let (from, to) = (input.word()?, input.word()?);
                if from == 0 || to == 0 || members.insert(name, (from, to)).is_some() {
                    return None;
                }
            }
        } else if tag != STAMP {
            return None;
        }
        input.is_done().then_some(Self { output, members })
    }

    pub fn apply(self, mut state: State) -> Option<State> {
        state.output = self.output;
        if !self.members.is_empty() {
            let mut found = hashbrown::HashSet::new();
            for object in &mut state.objects {
                if let Some(&(from, to)) = self.members.get(&object.name) {
                    if object.content != from || !found.insert(&object.name) {
                        return None;
                    }
                    object.content = to;
                }
            }
            (found.len() == self.members.len()).then_some(())?;
        }
        Some(state)
    }

    pub fn save(
        mut self,
        cache: &Path,
        sum: [u8; 8],
        original: (u64, u64),
        output: &Path,
        changes: Vec<(String, u64, u64)>,
    ) -> Result<(), Failure> {
        for (name, before, after) in changes {
            let (before, after) = (before.max(1), after.max(1));
            let (first, last) = self.members.remove(&name).unwrap_or((before, before));
            if before != last {
                return Err(Failure::Malformed);
            }
            if after != first {
                self.members.insert(name, (first, after));
            }
        }
        let (_, identity) = bald_input_cache_io::stat_path(output).ok_or(Failure::Malformed)?;
        self.output = (identity.size, identity.mtime_ns);
        // On a coarse clock the output may have its original stamp. A
        // missing note must not then resurrect the original member hashes.
        if self.output == original && !self.members.is_empty() {
            let bytes = bald_input_cache_io::read_regular(&State::path(cache)).map_err(|_| Failure::Malformed)?;
            (bytes.last_chunk() == Some(&sum)).then_some(()).ok_or(Failure::Malformed)?;
            self.apply(State::decode(&bytes).ok_or(Failure::Malformed)?).ok_or(Failure::Malformed)?.save(cache);
            return Ok(());
        }
        let mut note = Checksum::new(&[]);
        note.bytes(if self.members.is_empty() { STAMP } else { MEMBERS });
        note.bytes(&sum);
        note.word(self.output.0);
        note.word(self.output.1);
        if !self.members.is_empty() {
            note.num(self.members.len());
            for (name, (from, to)) in self.members {
                note.blob(name.as_bytes());
                note.word(from);
                note.word(to);
            }
        }
        bald_atomic_write::replace(&moved_path(cache), &note.seal()).map_err(|_| Failure::Io)
    }
}
