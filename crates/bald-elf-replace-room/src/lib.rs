//! Where a full `--incremental` link left room that the loader protects,
//! kept beside the cache for the re-placing patch.
//!
//! The loader makes one range of an image read-only once it has relocated
//! it: the tables of addresses a program never writes (`.data.rel.ro`, the
//! global offset table). A patch segment is outside it, so what a patch put
//! there of such data stayed writable for the life of the process, as a
//! full link's never is. The link leaves zeros at the end of its global
//! offset table instead, inside the range, and notes where: nothing in the
//! image tells them from the table's own slots.
//!
//! The link also leaves room after its unwind records and after their
//! search table, unnamed address space and a hole in the file, so that a
//! first patch appends to them where they are: it moved both, most of a
//! million records of a large image, to have room at all.

use bald_binary_read::endian::{ByteOrder, Le};
use std::path::{Path, PathBuf};

const MAGIC: &[u8; 8] = b"BALDROOM";
/// The record with the checksum it ends in: a patch writes where the
/// record says, so one damaged on disk is read as none.
const LEN: usize = 93;

/// The loader protects this area even when no capacity remains.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Protected {
    pub address: u64,
    pub capacity: u64,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Unwind {
    pub frame: u64,
    pub header: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RelaCapacity(pub std::num::NonZeroU64);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RelrCapacity(pub std::num::NonZeroU64);

/// The room a full link left.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Room {
    /// The start and size of the room the loader protects, at the end of
    /// the global offset table.
    pub protected: Option<Protected>,
    /// How many bytes `.eh_frame` and `.eh_frame_hdr` may each come to
    /// where they are.
    pub unwind: Option<Unwind>,
    /// How many bytes `.rela.dyn` may come to where it is.
    pub relocations: Option<RelaCapacity>,
    /// How many bytes `.relr.dyn` may.
    pub packed: Option<RelrCapacity>,
    /// How many bytes `.init_array` and `.fini_array` may each come to
    /// where they are: 0 for one with no room.
    pub arrays: [u64; 2],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NoKept;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NoZeroed;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NoRoutes;

/// Empty cold placement tables whose absence is certified by this generation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct EmptyTables {
    pub kept: Option<NoKept>,
    pub zeroed: Option<NoZeroed>,
    /// The link sent no branch on to another's destination
    /// (`bald_elf_replace_routes`).
    pub routes: Option<NoRoutes>,
}

fn path(cache: &Path) -> PathBuf {
    bald_input_cache_io::side_file(cache, ".elf-room")
}

/// Leave beside `cache` the `room` the link that records `generation`
/// left; no record, where it left none.
pub fn write(cache: &Path, generation: [u8; 16], room: Room) {
    write_with_tables(cache, generation, room, EmptyTables::default());
}

pub fn write_with_tables(cache: &Path, generation: [u8; 16], room: Room, empty: EmptyTables) {
    let path = path(cache);
    if room == Room::default() && empty == EmptyTables::default() {
        let _ = std::fs::remove_file(&path);
        return;
    }
    let mut record = MAGIC.to_vec();
    record.extend_from_slice(&generation);
    // A table with room has some size: no capacity is none.
    let tables = (room.relocations.map_or(0, |size| size.0.get()), room.packed.map_or(0, |size| size.0.get()));
    let pairs = [
        room.protected.map(|p| (p.address, p.capacity)),
        room.unwind.map(|u| (u.frame, u.header)),
        Some(tables).filter(|&tables| tables != (0, 0)),
        Some(room.arrays.into()).filter(|&arrays| arrays != (0, 0)),
    ];
    record.push(
        u8::from(pairs[0].is_some())
            | u8::from(pairs[1].is_some()) << 1
            | u8::from(pairs[2].is_some()) << 2
            | u8::from(empty.kept.is_some()) << 3
            | u8::from(empty.zeroed.is_some()) << 4
            | u8::from(empty.routes.is_some()) << 5
            | u8::from(pairs[3].is_some()) << 6,
    );
    for (first, second) in pairs.map(Option::unwrap_or_default) {
        record.extend_from_slice(&first.to_le_bytes());
        record.extend_from_slice(&second.to_le_bytes());
    }
    record.extend_from_slice(&bald_input_cache_check::blob_check(&record).to_le_bytes());
    bald_input_cache_io::write_side_record(&path, record);
}

/// The room the full link whose cache has `generation` left.
pub fn read(cache: &Path, generation: &[u8; 16]) -> Room {
    read_with_tables(cache, generation).0
}

/// A read-side certificate. Its cache, generation and absence flags always
/// come from the same room read, even with two snapshots live at once.
#[derive(Clone, Copy)]
pub struct TableSnapshot<'a> {
    cache: &'a Path,
    generation: &'a [u8; 16],
    empty: EmptyTables,
}

impl<'a> TableSnapshot<'a> {
    /// No side-file read is needed when this generation certified no routes.
    pub fn route_source(self) -> Option<(&'a Path, &'a [u8; 16])> {
        self.empty.routes.is_none().then_some((self.cache, self.generation))
    }

    /// Read the chains only when the room did not certify an empty table.
    #[inline]
    pub fn kept_source(self) -> Option<(&'a Path, &'a [u8; 16])> {
        self.empty.kept.is_none().then_some((self.cache, self.generation))
    }

    /// Even a certified empty table is registered under this generation.
    #[inline]
    pub fn zeroed_source(self) -> (&'a [u8; 16], Option<&'a Path>) {
        (self.generation, self.empty.zeroed.is_none().then_some(self.cache))
    }
}

pub fn snapshot<'a>(cache: &'a Path, generation: &'a [u8; 16]) -> (Room, TableSnapshot<'a>) {
    let (room, empty) = read_with_tables(cache, generation);
    (room, TableSnapshot { cache, generation, empty })
}

pub fn read_with_tables(cache: &Path, generation: &[u8; 16]) -> (Room, EmptyTables) {
    let read = || {
        let record = bald_input_cache_io::read_regular(&path(cache)).ok().filter(|record| record.len() == LEN)?;
        let (record, check) = record.split_at(LEN - 4);
        (bald_input_cache_check::blob_check(record).to_le_bytes() == *check).then_some(())?;
        let word = |at: usize| Le::read::<u64>(record, at);
        (record[..8] == *MAGIC && record[8..24] == *generation).then_some(())?;
        let pair = |bit: u8, at: usize| Some((record[24] & bit != 0).then_some((word(at)?, word(at + 8)?)));
        let (relocations, packed) = pair(4, 57)?.unwrap_or_default();
        let arrays = pair(64, 73)?.unwrap_or_default().into();
        let empty = EmptyTables {
            kept: (record[24] & 8 != 0).then_some(NoKept),
            zeroed: (record[24] & 16 != 0).then_some(NoZeroed),
            routes: (record[24] & 32 != 0).then_some(NoRoutes),
        };
        Some((
            Room {
                protected: pair(1, 25)?.map(|(address, capacity)| Protected { address, capacity }),
                unwind: pair(2, 41)?.map(|(frame, header)| Unwind { frame, header }),
                relocations: std::num::NonZeroU64::new(relocations).map(RelaCapacity),
                packed: std::num::NonZeroU64::new(packed).map(RelrCapacity),
                arrays,
            },
            empty,
        ))
    };
    read().unwrap_or_default()
}

#[test]
fn the_room_is_read_by_the_link_that_left_it() {
    let directory = tempfile::tempdir().unwrap();
    let cache = directory.path().join("out.bald-cache");
    assert_eq!(read(&cache, &[1; 16]), Room::default());
    for room in [
        Room { protected: Some(Protected { address: 0x4000, capacity: 0x800 }), ..Room::default() },
        Room { unwind: Some(Unwind { frame: 0x9000, header: 0x300 }), ..Room::default() },
        Room {
            protected: Some(Protected { address: 0x4000, capacity: 0 }),
            unwind: Some(Unwind { frame: 0x9000, header: 0x300 }),
            relocations: Some(RelaCapacity(0x180.try_into().unwrap())),
            packed: None,
            arrays: [0x88, 0],
        },
        Room { packed: Some(RelrCapacity(0x40.try_into().unwrap())), ..Room::default() },
        Room { arrays: [0x88, 0x90], ..Room::default() },
        Room {
            relocations: Some(RelaCapacity(0x180.try_into().unwrap())),
            packed: Some(RelrCapacity(0x40.try_into().unwrap())),
            ..Room::default()
        },
    ] {
        write(&cache, [1; 16], room);
        assert_eq!(read(&cache, &[1; 16]), room);
        assert_eq!(read(&cache, &[2; 16]), Room::default());
    }
    // A record damaged on disk is no record.
    let room = Room {
        protected: Some(Protected { address: 0x4000, capacity: 0x800 }),
        unwind: Some(Unwind { frame: 0x9000, header: 0x300 }),
        ..Room::default()
    };
    write(&cache, [1; 16], room);
    let whole = std::fs::read(path(&cache)).unwrap();
    for at in 0..whole.len() {
        let mut damaged = whole.clone();
        damaged[at] ^= 4;
        std::fs::write(path(&cache), &damaged).unwrap();
        assert_eq!(read(&cache, &[1; 16]), Room::default(), "byte {at}");
    }
    std::fs::write(path(&cache), &whole).unwrap();
    assert_eq!(read(&cache, &[1; 16]), room);
    write(&cache, [1; 16], Room::default());
    assert_eq!(read(&cache, &[1; 16]), Room::default());
}

#[test]
fn only_the_complete_generation_certifies_empty_placement_tables() {
    let directory = tempfile::tempdir().unwrap();
    let cache = directory.path().join("out.cache");
    let room = Room { unwind: Some(Unwind { frame: 10, header: 12 }), ..Room::default() };
    for kept in [false, true] {
        for (zeroed, routes) in [(false, false), (true, false), (false, true), (true, true)] {
            let empty = EmptyTables {
                kept: kept.then_some(NoKept),
                zeroed: zeroed.then_some(NoZeroed),
                routes: routes.then_some(NoRoutes),
            };
            write_with_tables(&cache, [3; 16], room, empty);
            assert_eq!(read_with_tables(&cache, &[3; 16]), (room, empty));
            let (_, tables) = snapshot(&cache, &[3; 16]);
            assert_eq!(tables.kept_source().is_none(), kept);
            assert_eq!(tables.zeroed_source().1.is_none(), zeroed);
            assert_eq!(tables.route_source().is_none(), routes);
            assert_eq!(read_with_tables(&cache, &[4; 16]), Default::default());
            let mut bytes = std::fs::read(path(&cache)).unwrap();
            bytes[24] ^= 16;
            std::fs::write(path(&cache), bytes).unwrap();
            assert_eq!(read_with_tables(&cache, &[3; 16]), Default::default());
        }
    }
    write(&cache, [3; 16], room);
    assert_eq!(read_with_tables(&cache, &[3; 16]), (room, EmptyTables::default()));
}
