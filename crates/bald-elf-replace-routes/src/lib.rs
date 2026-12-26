//! Where a link that sends branches to branches on (`--branch-to-branch`)
//! sent them, kept beside the cache for the re-placing patch.
//!
//! The link rewrites a call to a function that only jumps on into a call to
//! where that jump goes, in objects a patch does not lay out again. Should
//! an edit move or change that destination, those calls still go to its old
//! address. So a full link records each destination, and a patch that
//! moves code holding one leaves a jump there to where it goes, or links
//! in full.

use bald_binary_read::endian::{ByteOrder, Le};
use std::path::{Path, PathBuf};

const MAGIC: &[u8; 8] = b"BALDROUT";

/// The addresses one full link's redirected branches go to, sorted.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Routes {
    destinations: Vec<u64>,
}

fn path(cache: &Path) -> PathBuf {
    bald_input_cache_io::side_file(cache, ".elf-routes")
}

impl Routes {
    pub fn new(mut destinations: Vec<u64>) -> Self {
        destinations.sort_unstable();
        destinations.dedup();
        Self { destinations }
    }

    pub fn is_empty(&self) -> bool {
        self.destinations.is_empty()
    }

    /// The destinations in `start..start + size`.
    pub fn within(&self, start: u64, size: u64) -> &[u64] {
        let first = self.destinations.partition_point(|&at| at < start);
        let end = self.destinations.partition_point(|&at| at < start.saturating_add(size));
        &self.destinations[first..end.max(first)]
    }

    fn encode(&self, generation: [u8; 16]) -> Vec<u8> {
        let mut bytes = MAGIC.to_vec();
        bytes.extend_from_slice(&generation);
        for destination in &self.destinations {
            bytes.extend_from_slice(&destination.to_le_bytes());
        }
        let check = bald_input_cache_check::blob_check(&bytes);
        bytes.extend_from_slice(&check.to_le_bytes());
        bytes
    }

    fn decode(bytes: &[u8], generation: &[u8; 16]) -> Option<Self> {
        let (bytes, check) = bytes.split_last_chunk::<4>()?;
        if bald_input_cache_check::blob_check(bytes).to_le_bytes() != *check {
            return None;
        }
        if bytes.get(..8)? != MAGIC || bytes.get(8..24)? != generation {
            return None;
        }
        let words = bytes.get(24..)?;
        if words.len() % 8 != 0 {
            return None;
        }
        let destinations = (0..words.len() / 8).map(|i| Le::read::<u64>(words, i * 8)).collect::<Option<Vec<_>>>()?;
        destinations.is_sorted().then_some(Self { destinations })
    }

    /// Leave beside `cache` the destinations of the full link that records
    /// `generation`. A link with none leaves no record: the room record
    /// says so (`bald_elf_replace_room::EmptyTables::routes`).
    pub fn write(&self, cache: &Path, generation: [u8; 16]) {
        bald_input_cache_io::write_side_record(&path(cache), self.encode(generation));
    }

    /// The destinations of the full link whose cache has `generation`:
    /// none when the room record knows there were none, `None` when
    /// they are unknown.
    pub fn read_with_empty(snapshot: bald_elf_replace_room::TableSnapshot<'_>) -> Option<Self> {
        let Some((cache, generation)) = snapshot.route_source() else {
            return Some(Self::default());
        };
        Self::decode(&bald_input_cache_io::read_regular(&path(cache)).ok()?, generation)
    }
}

/// Only generation-checked destinations, or an explicitly disabled forwarding pass.
pub struct ValidatedBranchRoutes(Option<Routes>);
impl ValidatedBranchRoutes {
    pub fn destinations(&self) -> Option<&Routes> {
        self.0.as_ref()
    }

    /// What a patch of that link must respect: the destinations if it sent
    /// branches on (`coded`), a patch leaving their code or a jump to
    /// where it moves; an error when they are unknown.
    pub fn for_patch(snapshot: bald_elf_replace_room::TableSnapshot<'_>, coded: bool) -> Result<Self, &'static str> {
        if !coded {
            return Ok(Self(None));
        }
        let routes = Routes::read_with_empty(snapshot);
        Ok(Self(Some(routes.ok_or("the link sent branches on to destinations its record does not tell")?)))
    }
}

#[cfg(test)]
mod tests {
    use super::Routes;

    #[test]
    fn destinations_round_trip_and_answer_for_ranges() {
        let routes = Routes::new(vec![0x2000, 0x1000, 0x2000, 0x3010]);
        assert_eq!(routes.within(0x1000, 1), [0x1000]);
        assert_eq!(routes.within(0x1000, 0x2011), [0x1000, 0x2000, 0x3010]);
        assert_eq!(routes.within(0x1ff0, 0x20), [0x2000]);
        assert!(routes.within(0x1001, 0xfff).is_empty() && routes.within(0x3000, 0x10).is_empty());
        assert!(routes.within(0x1000, 0).is_empty() && routes.within(0x3011, 100).is_empty());
        let directory = tempfile::tempdir().unwrap();
        let cache = directory.path().join("out.bald-cache");
        use super::ValidatedBranchRoutes;
        use bald_elf_replace_room::{EmptyTables, NoRoutes, Room, snapshot, write_with_tables};
        let unknown = snapshot(&cache, &[1; 16]).1;
        assert_eq!(Routes::read_with_empty(unknown), None);
        assert!(ValidatedBranchRoutes::for_patch(unknown, true).is_err());
        assert!(ValidatedBranchRoutes::for_patch(unknown, false).unwrap().destinations().is_none());
        let empty = EmptyTables { routes: Some(NoRoutes), ..EmptyTables::default() };
        write_with_tables(&cache, [1; 16], Room::default(), empty);
        let first = snapshot(&cache, &[1; 16]).1;
        assert_eq!(Routes::read_with_empty(first), Some(Routes::default()));
        routes.write(&cache, [2; 16]);
        let second = snapshot(&cache, &[2; 16]).1;
        assert_eq!(ValidatedBranchRoutes::for_patch(second, true).unwrap().destinations(), Some(&routes));
        assert_eq!(Routes::read_with_empty(first), Some(Routes::default()));
        assert!(ValidatedBranchRoutes::for_patch(snapshot(&cache, &[3; 16]).1, true).is_err());
        let whole = std::fs::read(super::path(&cache)).unwrap();
        for at in 0..whole.len() {
            let mut damaged = whole.clone();
            damaged[at] ^= 4;
            std::fs::write(super::path(&cache), &damaged).unwrap();
            assert_eq!(Routes::read_with_empty(second), None, "byte {at}");
        }
    }
}
