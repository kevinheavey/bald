use bald_binary_read::endian::{ByteOrder, Le};
use bald_input_cache_state::CacheRead;
use bald_par::{Once, Par};
use bald_relink_reuse::{Key, Session};
use rayon::prelude::*;
use std::sync::Arc;

struct Hit<'a> {
    session: &'a Session,
    key: [u8; 16],
    bytes: Arc<[u8]>,
}
impl<'a> Hit<'a> {
    fn direct(session: &'a Session, key: [u8; 16]) -> Option<Self> {
        let bytes = session.probe_plan(bald_relink_reuse::PlanPhase::Compression, key)?;
        Some(Self { session, key, bytes })
    }
    fn referenced(session: &'a Session, key: [u8; 16]) -> Option<Self> {
        Some(Self { session, key, bytes: session.retained(key)? })
    }
    fn accept(self) {
        self.session.accept_plan(bald_relink_reuse::PlanPhase::Compression, self.key, self.bytes);
    }
}

enum Piece {
    Owned(Vec<u8>),
    Shared(Arc<[u8]>),
    Buffered(Arc<Vec<u8>>),
}
impl std::ops::Deref for Piece {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        match self {
            Self::Owned(bytes) => bytes,
            Self::Shared(bytes) => bytes,
            Self::Buffered(bytes) => bytes,
        }
    }
}

pub struct Cache<'link> {
    configuration: Option<(CacheRead<'link>, bald_relink_reuse::ReuseStore)>,
    session: Once<Option<Arc<Session>>>,
    minimum: usize,
    stats: bool,
}
impl<'link> Cache<'link> {
    /// Enable by the caller's incremental option, independent of raw patch slots.
    /// Every key proves the complete transformed bytes and codec parameters.
    pub fn new(cache: CacheRead<'link>, stats: bool, kind: bald_relink_reuse::ReuseStore, enabled: bool) -> Self {
        Self { configuration: enabled.then_some((cache, kind)), session: Once::new(), minimum: 8192, stats }
    }
    pub fn disabled() -> Self {
        Self { configuration: None, session: Once::new(), minimum: 8192, stats: false }
    }
    fn for_data(&self, data: &[u8]) -> Option<&Arc<Session>> {
        // At this size, recompression is cheaper than persistent cache I/O.
        if data.len() < self.minimum {
            return None;
        }
        self.session
            .get_or_init(|| self.configuration.and_then(|(cache, kind)| Session::open_proven(cache, kind)))
            .as_ref()
    }
    /// Keep independent allocations for direct writes into an ELF image.
    /// Cached pieces may borrow their records, so keep copying those into
    /// an owned stream before the cache closes.
    pub fn zlib_parts(&self, par: &Par, data: &[u8], level: u8) -> Vec<Vec<u8>> {
        if data.len() > super::SHARD && self.for_data(data).is_none() {
            super::zlib_parts(par, data, level)
        } else {
            vec![self.zlib(par, data, level)]
        }
    }

    pub fn zstd_parts(&self, par: &Par, data: &[u8]) -> Vec<Vec<u8>> {
        if data.len() > super::SHARD && self.for_data(data).is_none() {
            super::zstd_parts(par, data)
        } else {
            vec![self.zstd(par, data)]
        }
    }

    /// GCC's libbacktrace requires one frame with the single-segment
    /// bit and a content size. Keep large sections on the parallel path.
    pub fn zstd_debug_parts(&self, par: &Par, data: &[u8]) -> Vec<Vec<u8>> {
        if data.is_empty() || data.len() > 1 << super::SEGMENT_LOG {
            return self.zstd_parts(par, data);
        }
        let Some(session) = self.for_data(data) else {
            return vec![super::single_segment(data)];
        };
        // The same bytes may also occur as a shard in a larger section.
        let mut key = Key::with_capacity(48);
        key.bytes(b"zstd-single-segment");
        key.bytes(data);
        let frame = Self::piece::<1>(session, key.finish(), data, || super::single_segment(data));
        vec![match frame {
            Piece::Owned(bytes) => bytes,
            Piece::Shared(bytes) => bytes.to_vec(),
            Piece::Buffered(bytes) => Arc::unwrap_or_clone(bytes),
        }]
    }

    pub fn zlib(&self, par: &bald_par::Par, data: &[u8], level: u8) -> Vec<u8> {
        let Some(session) = self.for_data(data) else {
            return super::zlib(par, data, level);
        };
        Self::cached_zlib(par, data, level, session)
    }
    #[inline(never)]
    fn cached_zlib(par: &Par, data: &[u8], level: u8, session: &Session) -> Vec<u8> {
        let shards = if data.is_empty() { vec![data] } else { data.chunks(super::SHARD).collect() };
        let pieces: Vec<Piece> = par
            .iter(&shards)
            .enumerate()
            .map(|(i, shard)| {
                let finish = i + 1 == shards.len();
                let mut key = Key::default();
                key.bytes(b"zlib-shard");
                key.word(u64::from(level));
                key.word(u64::from(finish));
                key.bytes(shard);
                Self::piece::<5>(session, key.finish(), shard, || {
                    let mut bytes = Vec::with_capacity(shard.len() / 2 + 68);
                    bytes.extend_from_slice(&adler2::adler32_slice(shard).to_le_bytes());
                    super::raw_deflate_into(shard, level, finish, &mut bytes);
                    bytes
                })
            })
            .collect();
        let mut out = Vec::with_capacity(pieces.iter().map(|p| p.len() - 4).sum::<usize>() + 6);
        out.extend_from_slice(&super::zlib_header(level));
        let mut adler = 1;
        for (piece, shard) in pieces.iter().zip(shards) {
            let checksum = Le::get_at::<u32>(piece, 0);
            out.extend_from_slice(&piece[4..]);
            adler = super::adler32_combine(adler, checksum, shard.len());
        }
        out.extend_from_slice(&adler.to_be_bytes());
        out
    }
    pub fn zstd(&self, par: &bald_par::Par, data: &[u8]) -> Vec<u8> {
        let Some(session) = self.for_data(data) else {
            return super::zstd(par, data);
        };
        Self::cached_zstd(par, data, session)
    }
    #[inline(never)]
    fn cached_zstd(par: &Par, data: &[u8], session: &Session) -> Vec<u8> {
        let shards = if data.is_empty() { vec![data] } else { data.chunks(super::SHARD).collect() };
        if !session.warm {
            // Keep cold compression's allocation and instruction stream intact;
            // derive and publish cache records only after all frames are encoded.
            let frames: Vec<Vec<u8>> = par.iter(&shards).map(|shard| super::compress_frame(shard)).collect();
            let out = frames.concat();
            par.into_iter(frames).zip(shards).for_each(|(frame, shard)| {
                Self::piece::<1>(session, Self::zstd_key(shard), shard, || frame);
            });
            return out;
        }
        let frames: Vec<Piece> = par
            .iter(&shards)
            .map(|shard| Self::piece::<1>(session, Self::zstd_key(shard), shard, || super::compress_frame(shard)))
            .collect();
        let mut out = Vec::with_capacity(frames.iter().map(|f| f.len()).sum());
        for frame in frames {
            out.extend_from_slice(&frame);
        }
        out
    }
    fn zstd_key(shard: &[u8]) -> [u8; 16] {
        let mut key = Key::default();
        key.bytes(b"zstd-shard");
        key.bytes(shard);
        key.finish()
    }
    fn reference_key(key: [u8; 16]) -> [u8; 16] {
        let mut reference = Key::with_capacity(64);
        reference.bytes(b"compression-input-references");
        reference.bytes(&key);
        reference.finish()
    }
    fn piece<const MINIMUM: usize>(
        session: &Session,
        key: [u8; 16],
        source: &[u8],
        build: impl FnOnce() -> Vec<u8>,
    ) -> Piece {
        if let Some(hit) = Hit::direct(session, key)
            && hit.bytes.len() >= MINIMUM
            && hit.bytes.len() <= source.len().saturating_mul(2).saturating_add(4096)
        {
            let bytes = hit.bytes.clone();
            hit.accept();
            return Piece::Shared(bytes);
        }
        let reference = session.warm.then(|| Self::reference_key(key));
        if let Some(reference) = reference
            && let Some(hit) = Hit::referenced(session, reference)
            && let Some(bytes) = super::store::unpack(source, &hit.bytes, MINIMUM)
        {
            hit.accept();
            return Piece::Owned(bytes);
        }
        let bytes = build();
        if let Some(stored) = super::store::pack(source, &bytes) {
            let reference = reference.unwrap_or_else(|| Self::reference_key(key));
            session.record_shared(reference, Arc::from(stored));
            Piece::Owned(bytes)
        } else {
            Piece::Buffered(session.record_owned(key, bytes))
        }
    }
}
impl Drop for Cache<'_> {
    fn drop(&mut self) {
        if let Some(Some(session)) = self.session.get() {
            session.save_current();
            if self.stats {
                session.report_plans();
            }
        }
    }
}

#[cfg(test)]
mod tests;
