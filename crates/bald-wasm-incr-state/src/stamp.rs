use bald_input_name::MetadataIdentity;

/// An output as a link left it: its identity, and its ctime (Windows' handle
/// ChangeTime), which an in-place edit moves even when it puts the mtime
/// back. Taken as the relink cache records the output (`OutputStat`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OutputStamp {
    pub identity: MetadataIdentity,
    pub ctime_ns: u64,
}

impl OutputStamp {
    pub fn new(identity: MetadataIdentity, ctime_ns: u64) -> Self {
        Self { identity, ctime_ns }
    }

    pub fn words(self) -> [u64; 5] {
        let MetadataIdentity { size, mtime_ns, inode, device } = self.identity;
        [size, mtime_ns, inode, device, self.ctime_ns]
    }

    /// Decode the five little-endian words in a snapshot's header.
    pub fn read(bytes: &[u8]) -> Option<Self> {
        let mut input = bald_cache_codec::Cursor::new(bytes);
        let mut words = [0; 5];
        for word in &mut words {
            *word = input.word()?;
        }
        input.is_done().then(|| Self::from_words(words))
    }

    pub fn from_words([size, mtime_ns, inode, device, ctime_ns]: [u64; 5]) -> Self {
        Self { identity: MetadataIdentity { size, mtime_ns, inode, device }, ctime_ns }
    }
}
