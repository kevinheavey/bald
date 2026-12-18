pub mod lookup;
pub mod names;
use bald_layout_bin_script::ContribRank;
use bald_parallel_write::{assume_init_prefix, assume_init_prefix_mut};

bald_id::define_u32_id! {
    /// Index of one file-local output-name chunk.
    pub struct ChunkId;
}

bald_id::define_u32_id! {
    /// Ordinal in this file's retained merge sections, before the serial fold.
    pub struct FileMergeId;
}

/// Per-section binning verdict from the parallel classification pass.
#[derive(Clone, Copy)]
pub enum SecClass {
    Dropped,
    Merge(FileMergeId),
    EhFrame,
    Property,
    /// `.riscv.attributes`: consumed into one synthetic merged section.
    RiscvAttrs,
    /// Placed in the file-local chunk `chunk` at `rel` bytes past its base.
    /// `rel` is u32: one file's sections of one output name summing past
    /// 4GiB is rejected at pack time.
    Normal {
        chunk: ChunkId,
        rel: u32,
    },
}

/// A `SecClass` in the 12 bytes its per-section tables store: the tag and
/// the chunk share one word, so a chunk index is limited to `u32::MAX - 5`.
/// All-zero bytes are `Dropped`, so a fresh zeroed table already drops every
/// section and only the sections a file keeps touch memory. Twelve bytes,
/// aligned to 4, are a placement's: binning rewrites a file's table into
/// its placements in place.
#[derive(Clone, Copy, bytemuck::Zeroable, bytemuck::Pod)]
#[repr(C)]
pub struct PackedClass {
    code: u32,
    rel: u32,
    spare: u32,
}

impl PackedClass {
    const NORMAL: u32 = 5;
    /// Chunk indices this encoding can hold.
    pub const MAX_CHUNKS: usize = (u32::MAX - Self::NORMAL) as usize;

    #[inline]
    pub fn new(class: SecClass) -> Self {
        let (code, rel) = match class {
            SecClass::Dropped => (0, 0),
            SecClass::Merge(id) => (1, id.get()),
            SecClass::EhFrame => (2, 0),
            SecClass::Property => (3, 0),
            SecClass::RiscvAttrs => (4, 0),
            SecClass::Normal { chunk, rel } => {
                debug_assert!((chunk.get() as usize) < Self::MAX_CHUNKS);
                (chunk.get() + Self::NORMAL, rel)
            }
        };
        Self { code, rel, spare: 0 }
    }

    #[inline]
    pub fn get(self) -> SecClass {
        match self.code {
            0 => SecClass::Dropped,
            1 => SecClass::Merge(FileMergeId::from_u32(self.rel)),
            2 => SecClass::EhFrame,
            3 => SecClass::Property,
            4 => SecClass::RiscvAttrs,
            code => SecClass::Normal { chunk: ChunkId::from_u32(code - Self::NORMAL), rel: self.rel },
        }
    }
}

const _: [(); 12] = [(); std::mem::size_of::<PackedClass>()];

/// One file's contribution to one output section: every same-named placed
/// section of the file, laid out relative to a base the serial fold aligns
/// to `align` (the members' max, so member-level `align_up`s stay exact).
#[derive(Clone, Copy)]
pub struct Chunk<'link> {
    name: &'link [u8],
    /// The script input spec that claimed these sections; `ORPHAN` when
    /// no script did. Chunks split on it so one output section's
    /// contributions can be replayed in the script's order.
    pub rank: ContribRank,
    /// sh_flags of the file's first contributor (creation flags for get_sec).
    pub first_flags: u64,
    /// OR of allocation, write, execution and TLS flags over all contributors.
    pub wx: u64,
    sh_type: u32,
    pub size: u64,
    /// The fold can use the maximum without revalidating each file.
    ///
    /// ```compile_fail,E0308
    /// fn set_raw(chunk: &mut bald_layout_bin_chunks::Chunk<'_>, raw: u64) {
    ///     chunk.align = raw;
    /// }
    /// ```
    pub align: bald_arithmetic::Pow2Alignment,
}

impl<'link> Chunk<'link> {
    /// The first contributor fixes the output name and seeds the merged type.
    /// Both must come from the same classification, even when no merge follows.
    #[inline]
    pub fn first(
        section: bald_layout_bin_names::FoldedSection<'link>,
        rank: ContribRank,
        first_flags: u64,
        wx: u64,
        size: u64,
        align: bald_arithmetic::Pow2Alignment,
    ) -> Self {
        let (name, sh_type) = section.parts();
        Self { name, rank, first_flags, wx, sh_type, size, align }
    }

    #[inline]
    pub fn name(&self) -> &'link [u8] {
        self.name
    }

    /// Only the typed merge may change a chunk's output type.
    ///
    /// ```compile_fail,E0616
    /// fn reset(chunk: &mut bald_layout_bin_chunks::Chunk<'_>, raw: u32) {
    ///     chunk.sh_type = raw;
    /// }
    /// ```
    #[inline]
    pub fn sh_type(&self) -> u32 {
        self.sh_type
    }
}

/// Files contribute to a handful of output names, so an inline array covers
/// virtually every object without a heap Vec per file; the rare exotic file
/// spills to a Vec. The inline slots are `MaybeUninit` so constructing and
/// moving a `FileBin` does not initialize or copy all of them.
///
/// Only `push` may advance the initialized prefix.
///
/// ```compile_fail
/// use bald_layout_bin_chunks::Chunks;
/// let chunks = Chunks::Inline([const { std::mem::MaybeUninit::uninit() }; 8], 1);
/// ```
#[repr(transparent)]
pub struct Chunks<'link>(Storage<'link>);

#[expect(
    clippy::large_enum_variant,
    reason = "inline storage avoids a measured heap allocation and copy for nearly every input file"
)]
enum Storage<'link> {
    Inline([std::mem::MaybeUninit<Chunk<'link>>; Chunks::INLINE], usize),
    Spilled(Vec<Chunk<'link>>),
}

impl<'link> Default for Chunks<'link> {
    fn default() -> Self {
        Self::new()
    }
}

impl<'link> Chunks<'link> {
    const INLINE: usize = 8;

    pub fn new() -> Self {
        Self(Storage::Inline([const { std::mem::MaybeUninit::uninit() }; Self::INLINE], 0))
    }

    pub fn as_slice(&self) -> &[Chunk<'link>] {
        match &self.0 {
            // SAFETY: `push` initialized every slot below `n`.
            Storage::Inline(arr, n) => unsafe { assume_init_prefix(arr, *n) },
            Storage::Spilled(v) => v,
        }
    }

    pub fn as_mut_slice(&mut self) -> &mut [Chunk<'link>] {
        match &mut self.0 {
            // SAFETY: `push` initialized every slot below `n`.
            Storage::Inline(arr, n) => unsafe { assume_init_prefix_mut(arr, *n) },
            Storage::Spilled(v) => v,
        }
    }

    pub fn push(&mut self, c: Chunk<'link>) -> usize {
        match &mut self.0 {
            Storage::Inline(arr, n) => {
                if *n < Self::INLINE {
                    arr[*n].write(c);
                    *n += 1;
                    return *n - 1;
                }
                // SAFETY: all `INLINE` slots are initialized (`n` is full).
                let full = unsafe { assume_init_prefix(arr, *n) };
                let mut v = Vec::with_capacity(Self::INLINE * 2);
                v.extend_from_slice(full);
                v.push(c);
                let idx = v.len() - 1;
                self.0 = Storage::Spilled(v);
                idx
            }
            Storage::Spilled(v) => {
                v.push(c);
                v.len() - 1
            }
        }
    }
}
