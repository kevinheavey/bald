//! The output a link left, as the full-link cache records it: its file
//! identity, its ctime and, on filesystems with coarse timestamps, a digest
//! of its bytes.
use bald_binary_read::endian::{ByteOrder, Le};
use bald_binary_read::read_u64_le as rd_u64;
use bald_input_name::MetadataIdentity;

/// Bytes of [`OutputDigest::encode`]: [kind, offset, digest], padded.
pub const DIGEST_FIELD_LEN: usize = 40;
/// Bytes of [`CacheOutputIdentity::encode`]: five words, then the digest.
pub const ENCODED_LEN: usize = 40 + DIGEST_FIELD_LEN;
/// The output as a link left it: its identity, and its ctime, which an
/// in-place edit moves even when it puts the mtime back.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CacheOutputIdentity {
    size: u64,
    mtime_ns: u64,
    inode: u64,
    device: u64,
    ctime_ns: u64,
    digest: Option<OutputDigest>,
}
/// A digest of the output's bytes (`bald_output_digest`), recorded with its
/// identity on a filesystem with coarse timestamps: an in-place rewrite at
/// the same size later in their tick leaves every time as it was.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OutputDigest {
    /// Where a content-hash build ID sits in the output, hashed as zeros:
    /// the ID is then this digest, and recording it costs no pass.
    build_id_at: Option<u64>,
    bytes: [u8; OUTPUT_DIGEST_LEN],
}

pub const OUTPUT_DIGEST_LEN: usize = 20;

impl OutputDigest {
    pub fn new(build_id_at: Option<u64>, bytes: [u8; OUTPUT_DIGEST_LEN]) -> Self {
        Self { build_id_at, bytes }
    }

    pub fn build_id_at(self) -> Option<u64> {
        self.build_id_at
    }

    pub fn bytes(self) -> [u8; OUTPUT_DIGEST_LEN] {
        self.bytes
    }

    /// [kind (0 none, 1 whole output, 2 build ID zeroed), offset, digest].
    pub fn encode(digest: Option<Self>) -> [u8; DIGEST_FIELD_LEN] {
        let mut bytes = [0u8; DIGEST_FIELD_LEN];
        if let Some(digest) = digest {
            bytes[0] = 1 + digest.build_id_at.is_some() as u8;
            Le::put_at::<u64>(bytes.as_mut_slice(), 8, digest.build_id_at.unwrap_or(0));
            bytes[16..36].copy_from_slice(&digest.bytes);
        }
        bytes
    }

    /// Only what `encode` writes: a damaged kind must not turn a digest that
    /// a proof needs into none.
    pub fn decode(field: &[u8; DIGEST_FIELD_LEN]) -> Option<Option<Self>> {
        let offset = rd_u64(field, 8)?;
        let bytes = field[16..36].try_into().ok()?;
        let digest = match field[0] {
            0 => None,
            1 => Some(Self::new(None, bytes)),
            2 => Some(Self::new(Some(offset), bytes)),
            _ => return None,
        };
        (Self::encode(digest) == *field).then_some(digest)
    }
}

impl CacheOutputIdentity {
    pub fn new(identity: MetadataIdentity, ctime_ns: u64) -> Self {
        Self {
            size: identity.size,
            mtime_ns: identity.mtime_ns,
            inode: identity.inode,
            device: identity.device,
            ctime_ns,
            digest: None,
        }
    }

    /// Whether the times show a filesystem tick (see
    /// `bald_input_name::timestamp_tick`): a rewrite within it would not
    /// move them, so only the digest proves the output unchanged.
    pub fn coarse(self) -> bool {
        // Windows has no ctime: there the mtime, which bald sets, shows it.
        let changed = if cfg!(windows) { self.mtime_ns } else { self.ctime_ns };
        let since = std::time::Duration::from_nanos(changed);
        !bald_input_name::timestamp_tick(since).is_zero()
    }

    pub fn ctime_ns(self) -> u64 {
        self.ctime_ns
    }

    pub fn digest(self) -> Option<OutputDigest> {
        self.digest
    }

    pub fn with_digest(self, digest: Option<OutputDigest>) -> Self {
        Self { digest, ..self }
    }

    /// An identity no file has (no size reaches `u64::MAX`), for an output
    /// the cache must not vouch for: every proof's identity check misses,
    /// while the input tables recorded with it stay usable.
    pub fn disowned(self) -> Self {
        Self { size: u64::MAX, digest: None, ..self }
    }

    /// Unix only: Windows metadata has no change time, so its outputs are
    /// recorded from a handle (`bald_output_stat::OutputStat`).
    #[cfg(unix)]
    pub fn of(metadata: &std::fs::Metadata, identity: MetadataIdentity) -> Self {
        Self::new(identity, bald_input_name::change_time_ns(metadata))
    }

    pub fn identity(self) -> MetadataIdentity {
        MetadataIdentity { size: self.size, mtime_ns: self.mtime_ns, inode: self.inode, device: self.device }
    }

    /// Size, mtime, ctime, inode and device as little-endian words, then
    /// the digest field: the cache header's output field.
    pub fn encode(self) -> [u8; ENCODED_LEN] {
        let mut bytes = [0u8; ENCODED_LEN];
        bytes[40..].copy_from_slice(&OutputDigest::encode(self.digest));
        for (i, value) in [self.size, self.mtime_ns, self.ctime_ns, self.inode, self.device].into_iter().enumerate() {
            Le::put_at::<u64>(bytes.as_mut_slice(), i * 8, value);
        }
        bytes
    }
}

#[cfg(test)]
mod tests {
    use super::{DIGEST_FIELD_LEN, OutputDigest};

    #[test]
    fn a_damaged_digest_is_another_digest_or_refused_but_never_none() {
        let digests = [None, Some(0), Some(0x1234)].map(|at| OutputDigest::new(at, [0x5a; 20]));
        for digest in digests.map(Some).into_iter().chain([None]) {
            let field = OutputDigest::encode(digest);
            assert_eq!(OutputDigest::decode(&field), Some(digest));
            for bit in 0..DIGEST_FIELD_LEN * 8 {
                let mut damaged = field;
                damaged[bit / 8] ^= 1 << (bit % 8);
                let read = OutputDigest::decode(&damaged);
                assert_ne!(read, Some(digest), "bit {bit}");
                assert_ne!(read, Some(None), "bit {bit}");
            }
        }
    }
}
