#![forbid(unsafe_code)]

//! Where a patch writes what it puts at an address.
use bald_elf_replace_elf::Writes;

/// Bytes that a patch adds to one of its segments, from `start` on in memory
/// and from `offset` on in the file. They are written in one piece.
pub struct Room {
    start: u64,
    offset: u64,
    bytes: Vec<u8>,
}

impl Room {
    /// `size` bytes, each `fill` until something is put there.
    pub fn new(start: u64, offset: u64, size: usize, fill: u8) -> Self {
        Self { start, offset, bytes: vec![fill; size] }
    }

    /// Where the bytes are in memory, and how many there are.
    pub fn place(&self) -> (u64, u64) {
        (self.start, self.bytes.len() as u64)
    }

    #[inline]
    fn holds(&self, address: u64) -> bool {
        self.start <= address && address - self.start < self.bytes.len() as u64
    }
}

/// Put `bytes` at `address`: in the room that holds it, or else where the
/// image has the address in its file (`offset_of`).
#[inline]
pub fn put(
    rooms: &mut [Room],
    offset_of: impl Fn(u64) -> Result<u64, String>,
    writes: &mut Writes,
    address: u64,
    bytes: &[u8],
) -> Result<(), String> {
    if bytes.is_empty() {
        return Ok(());
    }
    let Some(n) = rooms.iter().position(|room| room.holds(address)) else {
        writes.put(offset_of(address)?, bytes.to_vec());
        return Ok(());
    };
    let room = &mut rooms[n];
    let at = usize::try_from(address - room.start).map_err(|_| "bad address")?;
    let end = at.checked_add(bytes.len()).filter(|&end| end <= room.bytes.len());
    room.bytes[at..end.ok_or("a section overruns its segment")?].copy_from_slice(bytes);
    Ok(())
}

/// Write the rooms with what was put there.
pub fn finish(rooms: Vec<Room>, writes: &mut Writes) {
    for room in rooms {
        writes.put(room.offset, room.bytes);
    }
}
