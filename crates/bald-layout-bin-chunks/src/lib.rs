#![forbid(unsafe_code)]

pub mod lookup;
pub mod names;
use bald_layout_bin_script::ContribRank;
use smallvec::SmallVec;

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
    Normal {
        chunk: ChunkId,
        rel: u64,
    },
}

/// Register form of a classification. The tag and the chunk share one
/// word. The next two words carry the full offset or a merge index.
/// This has the same layout as a decoded placement. [Classes] compresses
/// both representations with the same per-file offset table.
#[derive(Clone, Copy, bytemuck::Zeroable, bytemuck::Pod)]
#[repr(C)]
pub struct PackedClass {
    code: u32,
    low: u32,
    high: u32,
}

/// Reuse each file's placement storage for the earlier binning pass.
/// The file starts with every class dropped. During conversion each
/// visited slot is decoded before its offset storage is overwritten.
#[derive(Default)]
pub struct Classes(bald_layout_placement::Placements);

impl Classes {
    pub fn dropped(len: usize) -> Self {
        Self(bald_layout_placement::Placements::dropped(len))
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.0.len()
    }
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    #[inline(always)]
    pub fn set(&mut self, index: usize, class: PackedClass) {
        self.0.set(index, bytemuck::cast(class));
    }

    #[inline(always)]
    pub fn get(&self, index: usize) -> SecClass {
        let class: PackedClass = bytemuck::cast(self.0.at(index));
        class.get()
    }

    /// Visit every non-dropped class once. A skipped slot must already
    /// be zero, the common encoding for a dropped class and placement.
    #[inline]
    pub fn place(
        mut self,
        indices: impl Iterator<Item = usize>,
        mut place: impl FnMut(&mut PackedClass),
    ) -> bald_layout_placement::Placements {
        for i in indices {
            let mut slot = bytemuck::cast(self.0.at(i));
            place(&mut slot);
            self.set(i, slot);
        }
        self.0
    }
}

impl PackedClass {
    const NORMAL: u32 = 5;
    /// Chunk indices this encoding can hold.
    pub const MAX_CHUNKS: usize = (u32::MAX - Self::NORMAL) as usize;

    #[inline]
    pub fn new(class: SecClass) -> Self {
        let (code, rel): (u32, u64) = match class {
            SecClass::Dropped => (0, 0),
            SecClass::Merge(id) => (1, u64::from(id.get())),
            SecClass::EhFrame => (2, 0),
            SecClass::Property => (3, 0),
            SecClass::RiscvAttrs => (4, 0),
            SecClass::Normal { chunk, rel } => {
                debug_assert!((chunk.get() as usize) < Self::MAX_CHUNKS);
                (chunk.get() + Self::NORMAL, rel)
            }
        };
        Self { code, low: rel as u32, high: (rel >> 32) as u32 }
    }

    #[inline]
    pub fn get(self) -> SecClass {
        match self.code {
            0 => SecClass::Dropped,
            1 => SecClass::Merge(FileMergeId::from_u32(self.low)),
            2 => SecClass::EhFrame,
            3 => SecClass::Property,
            4 => SecClass::RiscvAttrs,
            code => SecClass::Normal {
                chunk: ChunkId::from_u32(code - Self::NORMAL),
                rel: u64::from(self.high) << 32 | u64::from(self.low),
            },
        }
    }
}

const _: [(); 12] = [(); std::mem::size_of::<PackedClass>()];

/// The OS and processor section flags. LLD keeps every contributor's in the
/// output section.
pub const PRIVATE_FLAGS: u64 = 0xfff0_0000;

/// A run of one file's same-named placed sections, laid out relative to a
/// base the serial fold aligns to `align`. No member is aligned more than the
/// first: a stricter one starts another run, or the fold would align the
/// members before it too and leave a gap no reference linker leaves.
#[derive(Clone, Copy)]
pub struct Chunk<'link> {
    name: &'link [u8],
    /// The script input spec that claimed these sections; `ORPHAN` when
    /// no script did. Chunks split on it so one output section's
    /// contributions can be replayed in the script's order.
    pub rank: ContribRank,
    /// sh_flags of the file's first contributor (creation flags for get_sec).
    pub first_flags: u64,
    /// OR of allocation, write, execution, TLS, merge and (for LLD) private
    /// flags over all contributors.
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
    /// On a name's first run, its latest run if that is another one.
    latest: Option<std::num::NonZeroU32>,
    /// It follows another run of its name. Lookups must only find the first
    /// run, the one that knows the latest.
    continued: bool,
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
        Self { name, rank, first_flags, wx, sh_type, size, align, latest: None, continued: false }
    }

    /// The run that follows this one from a section aligned to `align`.
    #[inline]
    pub fn next_run(&self, align: bald_arithmetic::Pow2Alignment) -> Self {
        Self { size: 0, align, latest: None, continued: true, ..*self }
    }

    /// Put a section at the end of this run and return its offset in the run.
    #[inline(always)]
    pub fn reserve(&mut self, align: bald_arithmetic::Pow2Alignment, advance: u64) -> Result<u64, &'static str> {
        let start = align.checked_align_up(self.size).ok_or("input section alignment overflows u64")?;
        self.size = start.checked_add(advance).ok_or("input section size overflows u64")?;
        Ok(start)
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

/// The latest run of the name whose first run is `first`, and the run that
/// has to follow it if a section aligned to `align` is too strict for it.
#[inline(always)]
pub fn choose_run<'link>(
    runs: &[Chunk<'link>],
    first: usize,
    align: bald_arithmetic::Pow2Alignment,
) -> (usize, Option<Chunk<'link>>) {
    // Aeneas can match a copied field, not one inside the slice.
    let latest = runs[first].latest;
    let latest = match latest {
        Some(latest) => latest.get() as usize,
        None => first,
    };
    let run = &runs[latest];
    (latest, if align.get() > run.align.get() { Some(run.next_run(align)) } else { None })
}

/// Keep the usual handful of output chunks inline. Only files with more
/// than eight contributions need a heap allocation.
#[derive(Default)]
#[repr(transparent)]
pub struct Chunks<'link>(SmallVec<[Chunk<'link>; 8]>);

impl<'link> Chunks<'link> {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn as_slice(&self) -> &[Chunk<'link>] {
        &self.0
    }

    pub fn as_mut_slice(&mut self) -> &mut [Chunk<'link>] {
        &mut self.0
    }

    /// Start another run of `first`'s name.
    pub fn continue_run(&mut self, first: usize, run: Chunk<'link>) -> usize {
        let index = self.push(run);
        self.as_mut_slice()[first].latest = match u32::try_from(index) {
            Ok(index) => std::num::NonZeroU32::new(index),
            Err(_) => None,
        };
        index
    }

    pub fn push(&mut self, c: Chunk<'link>) -> usize {
        let index = self.0.len();
        self.0.push(c);
        index
    }
}
