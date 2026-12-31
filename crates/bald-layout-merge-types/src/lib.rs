use anyhow::Result;
use bald_address_domains::{FileOffset, Lma};
use bald_elf_types::{PF_R, PF_W, PF_X, SHF_EXECINSTR, SHF_WRITE, SHT_NOBITS};
use bald_error::InternalErrorExt as _;
use bald_global_name::ShortBytes;
use bald_input_storage::LinkStorage;
use bald_merge_radix::{BLOCK_BUCKETS, FRAG_BUCKET_SHIFT, PreparedOffsetMap};
use bald_merge_starts::{FragStarts, StringTable};
use bald_output_section_bits::{BackendMetadata, HostedInputs, ScriptInputPolicy};
use bald_parallel_write::SeededOnce;
use rayon::iter::ParallelIterator;

bald_id::define_u32_id! {
    /// Index of one finalized SHF_MERGE fragment map.
    pub struct MergeMapId;
}

bald_id::define_u32_id! {
    /// Index of a real ELF output section. Layout bounds the number of
    /// sections before using the unchecked conversion from usize.
    #[derive(bytemuck::Zeroable)]
    pub struct OutputSectionId;
}

/// An output section carrying SHF_LINK_ORDER and the output section it
/// describes. Both values are output-section identities, not ELF indices;
/// the output writer translates them only when it emits section headers.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LinkOrderTarget {
    pub section: OutputSectionId,
    pub target: OutputSectionId,
}

const _: [(); std::mem::size_of::<(u32, u32)>()] = [(); std::mem::size_of::<LinkOrderTarget>()];

bald_id::id_indexes!(OutputSectionId => OutputSection);

/// A biased script command or combined backend owner in the same four-byte slot.
/// Only `OutputSection::combine_with` constructs a tagged host.
///
/// ```compile_fail,E0308
/// fn replace(section: &mut bald_layout_merge_types::OutputSection) {
///     section.script_command = std::num::NonZeroU32::new(1 << 31);
/// }
/// ```
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SectionOrigin(std::num::NonZeroU32);

const _: [(); 4] = [(); std::mem::size_of::<Option<SectionOrigin>>()];

/// A command index after excluding combined output hosts.
#[derive(Clone, Copy)]
pub struct ScriptCommandId(usize);
impl ScriptCommandId {
    #[inline]
    pub fn lookup<T>(self, commands: &[T]) -> &T {
        &commands[self.0]
    }
}

impl SectionOrigin {
    const HOST: u32 = 1 << 31;

    #[inline]
    pub fn command(index: usize) -> Self {
        assert!(index < (Self::HOST - 1) as usize, "script command overlaps combined host tag");
        Self(std::num::NonZeroU32::new(index as u32 + 1).unwrap())
    }

    fn host(id: OutputSectionId) -> Self {
        assert!(id.get() < Self::HOST - 1);
        Self(std::num::NonZeroU32::new(Self::HOST | (id.get() + 1)).unwrap())
    }
}

#[derive(Clone)]
pub struct OutputSection {
    pub name: Box<[u8]>,
    pub flags: u64,
    pub sh_type: u32,
    pub script_command: Option<SectionOrigin>,
    pub align: u64,
    pub size: u64,
    /// SHF_MERGE record size retained by partial links; final links emit zero.
    pub entsize: u64,
    pub addr: u64,
    /// Assigned LOAD address; differs from `addr` only under a script's `AT`.
    pub lma: Lma,
    /// Assigned file offset (for NOBITS: position where it would start).
    pub offset: FileOffset,
    /// Built-in ordering ranks (currently 0 through 100).
    pub rank: u16,
    /// GNU NUMA node; meaningful only with SHF_GNU_MBIND.
    pub mbind_node: u16,
    pub inputs: HostedInputs,
    /// The first live description of this name, used by named script expressions.
    pub script_name_primary: bool,
    pub backend_metadata: BackendMetadata,
    pub script_input_policy: ScriptInputPolicy,
}

impl OutputSection {
    #[inline]
    pub fn set_metadata_alignment(&mut self, alignment: u64) {
        self.backend_metadata = BackendMetadata::metadata(
            alignment,
            self.sh_type == bald_elf_types::SHT_PROGBITS && self.name.as_ref() == b".note.gnu.property",
        );
        self.align = self.align.max(self.script_input_policy.subalign().unwrap_or(alignment));
    }

    #[inline]
    pub fn backend_alignment(&self) -> u64 {
        self.backend_metadata.alignment().unwrap_or(self.align)
    }

    #[inline]
    pub fn set_generated_alignment(&mut self, alignment: u64) {
        self.backend_metadata = BackendMetadata::generated(alignment, self.size == 0);
        self.align = self.align.max(alignment);
    }

    #[inline]
    pub fn backend_type(&self) -> u32 {
        if !self.backend_metadata.produced() {
            return self.sh_type;
        }
        match self.name.as_ref() {
            b".note.gnu.property" if self.backend_metadata.progbits_property() => bald_elf_types::SHT_PROGBITS,
            name if name.starts_with(b".note") => bald_elf_types::SHT_NOTE,
            b".gnu.attributes" => 0x6fff_fff5,
            b".riscv.attributes" | b".ARM.attributes" => bald_elf_types::SHT_RISCV_ATTRIBUTES,
            _ => self.sh_type,
        }
    }

    #[inline]
    pub fn allocated_script_inputs(&self) -> bool {
        self.script_input_policy.allocated()
    }

    #[inline]
    pub fn remember_script_input_type(&mut self, kind: Option<u32>) {
        self.script_input_policy.set_input_type(kind);
    }

    #[inline]
    pub fn script_input_type(&self) -> Option<u32> {
        self.script_input_policy.input_type(self.sh_type)
    }

    /// Script commands and combined hosts share one biased index and a host tag.
    pub fn set_script_index(&mut self, command: usize) {
        self.script_command = Some(SectionOrigin::command(command));
    }

    pub fn script_index(&self) -> Option<usize> {
        self.script_id().map(|id| id.0)
    }
    /// A linker-made section of `name` that no script description produced.
    pub fn linker_made(&self, name: &[u8]) -> bool {
        self.script_index().is_none() && self.backend_metadata.produced() && self.name.as_ref() == name
    }
    #[inline]
    pub fn script_id(&self) -> Option<ScriptCommandId> {
        self.script_command
            .filter(|origin| origin.0.get() & SectionOrigin::HOST == 0)
            .map(|origin| ScriptCommandId((origin.0.get() - 1) as usize))
    }
    /// Combined payloads retain independent writer spans without another ELF header.
    pub fn combined_host(&self) -> Option<OutputSectionId> {
        self.script_command
            .filter(|origin| origin.0.get() & SectionOrigin::HOST != 0)
            .and_then(|origin| (origin.0.get() & !SectionOrigin::HOST).checked_sub(1))
            .map(OutputSectionId::from_u32)
    }
    pub fn combine_with<const TAIL: bool>(&mut self, host: OutputSectionId) {
        self.script_command = Some(SectionOrigin::host(host));
        self.inputs.set_combined_tail(TAIL);
        self.script_name_primary = false;
    }
    pub fn ignores_input_contents(&self) -> bool {
        self.inputs.cleared()
    }
    pub fn is_nobits(&self) -> bool {
        self.sh_type == SHT_NOBITS
    }
    pub fn perm(&self) -> LoadPermissions {
        segment_perm(self.flags)
    }
    /// LLD honors ARM/AArch64's execute-only contributor guarantee, including
    /// when a script places the section. GNU retains readable LOAD segments.
    #[inline]
    pub fn perm_for(&self, lld: bool) -> u32 {
        let flags = self.perm().bits();
        if lld && self.flags & 0x2000_0000 != 0 { flags & !PF_R } else { flags }
    }
}

#[cfg(target_pointer_width = "64")]
const _: [(); 88] = [(); std::mem::size_of::<OutputSection>()];

/// Readable LOAD permissions inferred from sections, before execute-only
/// handling or explicit script flags.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(transparent)]
pub struct LoadPermissions(u32);
impl LoadPermissions {
    pub const READ: Self = Self(PF_R);
    pub const READ_WRITE: Self = Self(PF_R | PF_W);
    pub const READ_EXECUTE: Self = Self(PF_R | PF_X);
    pub const fn bits(self) -> u32 {
        self.0
    }
}

pub fn segment_perm(flags: u64) -> LoadPermissions {
    let mut p = PF_R;
    if flags & SHF_WRITE != 0 {
        p |= PF_W;
    }
    if flags & SHF_EXECINSTR != 0 {
        p |= PF_X;
    }
    LoadPermissions(p)
}

/// One fragment of a mergeable input section: where it came from, where the
/// deduplicated copy lives, and whether this input is the one that first
/// defined it (the owner writes the output bytes; duplicates write nothing).
#[derive(Clone, Copy, bytemuck::Zeroable)]
pub struct MergeFrag {
    pub in_off: u32,
    pub out_off: u32,
    pub len: u32,
    pub owned: bool,
    /// The dedup shard whose region `out_off` starts in, until rebased. It
    /// fills padding, and lets the rebase walk each table in order instead
    /// of scattering through it shard by shard.
    pub shard: u8,
}

const _: [(); 16] = [(); std::mem::size_of::<MergeFrag>()];

/// One already-deduplicated SHF_MERGE copy. Link storage retains the source
/// mapping, and distinct records own disjoint output ranges.
#[derive(Clone, Copy)]
pub struct MergeWrite<'link> {
    /// Never empty.
    src: ShortBytes<'link>,
    pub out_off: u32,
}

const _: [(); 16] = [(); std::mem::size_of::<MergeWrite<'static>>()];

impl<'link> MergeWrite<'link> {
    /// Scanned fragments already have a u32 byte count. Keep this check
    /// inline so callers slicing with that count pay only for nonemptiness.
    #[inline]
    pub fn new(src: &'link [u8], out_off: u32) -> Self {
        Self::try_new(src, out_off).expect("merge fragment must have a nonzero u32 length")
    }

    #[inline]
    pub fn try_new(src: &'link [u8], out_off: u32) -> Option<Self> {
        let src = ShortBytes::try_new(src)?;
        (!src.is_empty()).then_some(Self { src, out_off })
    }

    #[inline]
    pub fn bytes(&self) -> &[u8] {
        self.src.get()
    }

    /// Combine consecutive copies only inside this input's write stream.
    /// Reborrow the entire joined range from `data`: two adjacent addresses
    /// alone do not prove that their bytes belong to the same allocation.
    #[inline]
    pub fn push_coalesced(self, writes: &mut Vec<Self>, first_write: usize, data: &'link [u8]) {
        debug_assert!(first_write <= writes.len());
        if writes.len() > first_write
            && let Some(last) = writes.last_mut()
            && last.out_off.checked_add(last.src.len()) == Some(self.out_off)
            && last.bytes().as_ptr_range().end == self.bytes().as_ptr()
            && let Some(len) = last.src.len().checked_add(self.src.len())
            && let Some(start) = last.bytes().as_ptr().addr().checked_sub(data.as_ptr().addr())
            && let Some(joined) = data.get(start..).and_then(|tail| tail.get(..len as usize))
        {
            *last = Self::new(joined, last.out_off);
        } else {
            writes.push(self);
        }
    }
}

#[derive(Clone)]
pub struct MergeWriteGroup<'link> {
    pub outsec: OutputSectionId,
    writes: Vec<MergeWrite<'link>>,
    contiguous: bool,
}

impl<'link> MergeWriteGroup<'link> {
    /// The exact interval overwritten by a gap-free validated write stream.
    pub fn contiguous_range(&self) -> Option<(u32, u32)> {
        self.contiguous.then(|| {
            let (first, last) = self.first_and_last();
            (first.out_off, last.out_off + last.src.len())
        })
    }

    #[inline]
    pub fn writes(&self) -> &[MergeWrite<'link>] {
        &self.writes
    }

    #[inline]
    pub fn first_and_last(&self) -> (&MergeWrite<'link>, &MergeWrite<'link>) {
        let first = self.writes.first().expect("nonempty merge write group");
        let last = self.writes.last().expect("nonempty merge write group");
        (first, last)
    }
}

/// Retained merge writes whose relative ranges are non-empty, ordered,
/// disjoint, and contained by their output sections. Keeping the groups
/// behind this capability lets the output hot path use unchecked disjoint
/// slices without re-walking every write after layout has finished.
#[derive(Clone, Default)]
pub struct MergeWritePlan<'link> {
    groups: Vec<MergeWriteGroup<'link>>,
}

impl<'link> MergeWritePlan<'link> {
    /// `clone`, copying each group's writes on the pool.
    pub fn par_clone(&self, par: &bald_par::Par) -> Self {
        use rayon::prelude::*;
        let groups = self.groups.iter().map(|group| MergeWriteGroup {
            outsec: group.outsec,
            writes: par.iter(&group.writes).copied().collect(),
            contiguous: group.contiguous,
        });
        Self { groups: groups.collect() }
    }

    #[inline]
    pub fn groups(&self) -> &[MergeWriteGroup<'link>] {
        &self.groups
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.groups.is_empty()
    }

    /// Append one stream, already at its final offsets (a script's merged
    /// block), to a finished plan. Returns the group's index. Check the
    /// result with [`Self::check_overlaps`].
    pub fn push_group(
        &mut self,
        outsec: OutputSectionId,
        writes: Vec<MergeWrite<'link>>,
        section_size: u64,
    ) -> Result<usize> {
        let group = rebased(outsec, writes, 0, section_size, 0)?;
        self.groups.push(group);
        Ok(self.groups.len() - 1)
    }

    /// Move group `index` into `output` so its first write starts at `first`,
    /// keeping the spacing of its writes.
    pub fn move_group(&mut self, index: usize, output: OutputSectionId, first: u32, section_size: u64) -> Result<()> {
        let group = self.groups.get(index).internal_context("internal error: moved merge group is missing")?;
        let from = group.writes[0].out_off;
        let writes = group.writes.iter().map(|w| MergeWrite { out_off: w.out_off - from, ..*w }).collect();
        self.groups[index] = rebased(output, writes, first, section_size, 0)?;
        Ok(())
    }

    /// Check, once every group is where it belongs, that none overlaps
    /// another in its section.
    pub fn check_overlaps(&self) -> Result<()> {
        let mut ranges: Vec<_> = (self.groups.iter())
            .map(|group| {
                let (first, last) = group.first_and_last();
                (group.outsec, first.out_off, last.out_off + last.src.len())
            })
            .collect();
        ranges.sort_unstable();
        if ranges.array_windows().any(|[(section, _, end), (next, start, _)]| section == next && start < end) {
            return Err(bald_error::internal("internal error: retained merge write ranges overlap"));
        }
        Ok(())
    }
}

/// One stream as a group, moved by `base`; it must ascend from `previous_end`.
fn rebased<'link>(
    outsec: OutputSectionId,
    mut writes: Vec<MergeWrite<'link>>,
    base: u32,
    section_size: u64,
    mut previous_end: u32,
) -> Result<MergeWriteGroup<'link>> {
    let mut written = 0u64;
    for write in &mut writes {
        write.out_off = write
            .out_off
            .checked_add(base)
            .internal_context("internal error: retained merge write offset overflows")?;
        let end = write
            .out_off
            .checked_add(write.src.len())
            .internal_context("internal error: retained merge write range overflows")?;
        if write.out_off < previous_end || u64::from(end) > section_size {
            return Err(bald_error::internal(
                "internal error: retained merge write ranges overlap or exceed their section",
            ));
        }
        written += u64::from(write.src.len());
        previous_end = end;
    }
    let first = writes.first().internal_context("internal error: a merged block has no writes")?;
    let contiguous = written == u64::from(previous_end - first.out_off);
    Ok(MergeWriteGroup { outsec, writes, contiguous })
}

/// Builds a [`MergeWritePlan`] while merge-dedup is already visiting or
/// rebasing every retained write. `section_ends` also proves that separate
/// groups targeting the same output section do not overlap.
pub struct MergeWritePlanBuilder<'link> {
    groups: Vec<MergeWriteGroup<'link>>,
    section_ends: Vec<u32>,
    output_section_count: usize,
}

impl<'link> MergeWritePlanBuilder<'link> {
    pub fn new(output_section_count: usize) -> Self {
        Self { groups: Vec::new(), section_ends: Vec::new(), output_section_count }
    }

    /// Rebase and validate one already-collected write stream in one pass.
    pub fn push_rebased(
        &mut self,
        outsec: OutputSectionId,
        writes: Vec<MergeWrite<'link>>,
        base: u32,
        section_size: u64,
    ) -> Result<()> {
        if writes.is_empty() {
            return Ok(());
        }
        if self.section_ends.is_empty() {
            self.section_ends.resize(self.output_section_count, 0);
        }
        let section_end = self
            .section_ends
            .get_mut(outsec.index())
            .internal_context("internal error: retained merge references missing output section")?;
        let group = rebased(outsec, writes, base, section_size, *section_end)?;
        let last = group.first_and_last().1;
        *section_end = last.out_off + last.src.len();
        self.groups.push(group);
        Ok(())
    }

    /// [`Self::push_rebased`] for each (section, writes, base, section size),
    /// none without writes, in order. The streams of a debug link's string
    /// shards hold millions of writes: each is moved and checked on its own.
    pub fn push_all_rebased(
        &mut self,
        par: &bald_par::Par,
        streams: Vec<(OutputSectionId, Vec<MergeWrite<'link>>, u32, u64)>,
    ) -> Result<()> {
        let groups: Vec<Result<MergeWriteGroup<'link>>> = (par.into_iter(streams))
            .map(|(outsec, writes, base, section_size)| rebased(outsec, writes, base, section_size, 0))
            .collect();
        if self.section_ends.is_empty() {
            self.section_ends.resize(self.output_section_count, 0);
        }
        for group in groups {
            let group = group?;
            let (first, last) = group.first_and_last();
            let section_end = self
                .section_ends
                .get_mut(group.outsec.index())
                .internal_context("internal error: retained merge references missing output section")?;
            if first.out_off < *section_end {
                return Err(bald_error::internal(
                    "internal error: retained merge write ranges overlap or exceed their section",
                ));
            }
            *section_end = last.out_off + last.src.len();
            self.groups.push(group);
        }
        Ok(())
    }

    /// Validate a stream whose offsets are already final. Used only for the
    /// GC-compacted streams rebuilt from fragment maps.
    pub fn push(&mut self, outsec: OutputSectionId, writes: Vec<MergeWrite<'link>>, section_size: u64) -> Result<()> {
        self.push_rebased(outsec, writes, 0, section_size)
    }

    pub fn finish(self) -> MergeWritePlan<'link> {
        MergeWritePlan { groups: self.groups }
    }
}

/// One-time radix storage without enlarging the relocation-hot `FragMap`.
///
/// Before initialization the slot carries the link owner needed by the cold
/// builder. `Once` gives its initializer exclusive access, which lets the
/// builder overwrite those same bytes with the prepared radix. Afterward hot
/// lookups read only the radix; the owner already retains all of its arrays.
type LinkBucket<'link> = SeededOnce<&'link LinkStorage, PreparedOffsetMap<'link>>;

const _: [(); std::mem::size_of::<bald_par::Once<PreparedOffsetMap<'static>>>()] =
    [(); std::mem::size_of::<LinkBucket<'static>>()];
const _: [(); std::mem::align_of::<bald_par::Once<PreparedOffsetMap<'static>>>()] =
    [(); std::mem::align_of::<LinkBucket<'static>>()];

/// A fragment table whose final pass (expanding scan-order dedup results, or
/// adding shard bases) runs on first use. Most tables are first needed by
/// relocation apply, inside the parallel write, rather than on the layout's
/// critical path. Whole-section duplicates share one, so the pass runs once.
pub struct LazyFrags<'link> {
    len: usize,
    /// The table's fragment 0, known before the table is finished: section
    /// symbols name offset zero and must not force the whole table.
    first: Option<MergeFrag>,
    frags: Deferred<'link, FinishedFrags<'link>>,
    /// All that lookups need of a string table, whose full fragments few
    /// links read.
    starts: Option<Box<dyn StringTable<'link> + 'link>>,
}

/// A value made by the first caller to need it.
struct Deferred<'link, T> {
    value: bald_par::Once<T>,
    finish: bald_par::Mutex<Option<Box<dyn FnOnce() -> T + Send + 'link>>>,
}

impl<'link, T: Copy + Send + Sync> Deferred<'link, T> {
    fn new(finish: impl FnOnce() -> T + Send + 'link) -> Self {
        Self { value: bald_par::Once::new(), finish: bald_par::Mutex::new(Some(Box::new(finish))) }
    }

    fn get(&self) -> T {
        *self.value.get_or_init(|| {
            let finish = self.finish.with(Option::take);
            // `Once` admits one initializer, which takes the only closure.
            // If it panics, a retry must not silently publish an empty table.
            finish.expect("merge fragment initializer previously failed")()
        })
    }
}

/// A finished table, and its radix when the pass that finished it built one.
pub type FinishedFrags<'link> = (&'link [MergeFrag], Option<PreparedOffsetMap<'link>>);

impl<'link> LazyFrags<'link> {
    /// Defer a fragment table and its optional prebuilt lookup radix.
    ///
    /// Supply the same fragment count and first fragment as the finished
    /// table. Any prebuilt radix should describe that table. Lookups check
    /// the indices even if the initializer supplies an inconsistent radix.
    pub fn new(
        len: usize,
        first: Option<MergeFrag>,
        finish: impl FnOnce() -> FinishedFrags<'link> + Send + 'link,
    ) -> Self {
        Self { len, first, frags: Deferred::new(finish), starts: None }
    }

    /// Answer lookups from `starts`, which describes the same fragments, and
    /// finish the table only for a caller that reads whole fragments.
    pub fn with_starts(self, starts: impl StringTable<'link> + 'link) -> Self {
        Self { starts: Some(Box::new(starts)), ..self }
    }

    #[inline]
    pub fn get(&self) -> &'link [MergeFrag] {
        self.frags.get().0
    }
}

pub struct FragMap<'link> {
    pub outsec: OutputSectionId,
    source: FragmentSource<'link>,
    /// False when this input is an exact whole-section duplicate sharing the
    /// first occurrence's fragment table. Offset mapping is identical, but
    /// only the representative may emit bytes.
    whole_owner: bool,
    compact_bucket: bool,
    /// Radix accelerator, built LAZILY on the first lookup. Ordinary maps
    /// store one u32 fragment index per bucket. Giant duplicate-heavy maps
    /// use a u16 index relative to one u32 base per 256 buckets, halving the
    /// large hot table without truncating the global fragment index.
    /// Logically, bucket `b` is the index of the last fragment whose `in_off`
    /// is at or below the bucket floor `b << SHIFT` (0 while no fragment
    /// starts that early).
    /// A lookup starts there and walks forward past at most the fragments
    /// inside one 64-byte window, instead of a mispredicting binary search.
    /// Lazy because many links take few or no offset lookups (named merge
    /// symbols resolve through the precomputed value table).
    bucket: LinkBucket<'link>,
}

// A lazy source already publishes its immutable table through LazyFrags.
// Keeping the two cases exclusive also leaves room for the compact radix's
// second slice without growing FragMap.
#[derive(Clone, Copy)]
enum FragmentSource<'link> {
    Eager(&'link [MergeFrag]),
    Lazy(&'link LazyFrags<'link>),
}

#[cfg(target_pointer_width = "64")]
const _: [(); 64] = [(); size_of::<FragMap<'static>>()];

/// An immutable lookup bound to the fragments that supplied its radix.
#[derive(Clone, Copy)]
pub struct PreparedFragments<'link>(Lookup<'link>);

#[derive(Clone, Copy)]
enum Lookup<'link> {
    Table { frags: &'link [MergeFrag], bucket: PreparedOffsetMap<'link> },
    Starts(FragStarts<'link>),
}

impl PreparedFragments<'_> {
    #[inline(always)]
    pub fn map_offset(&self, in_off: u64) -> Result<u64> {
        let (frags, bucket) = match self.0 {
            Lookup::Starts(starts) => return starts.map_offset(in_off).ok_or_else(|| no_frag(in_off)),
            Lookup::Table { frags, bucket } => (frags, bucket),
        };
        let b = (in_off >> FRAG_BUCKET_SHIFT) as usize;
        let Some(start) = bucket.start(b) else {
            return Err(no_frag(in_off));
        };
        let Some((last, prior)) = frags.split_last() else {
            return Err(no_frag(in_off));
        };
        // A bucket can start at the last fragment. Bound the walk once,
        // then compare each fragment with its immediate successor.
        let Some(rest) = prior.get(start..) else {
            return Err(no_frag(in_off));
        };
        for (fragment, next) in rest.iter().zip(&frags[start + 1..]) {
            if u64::from(next.in_off) > in_off {
                let delta = in_off.wrapping_sub(u64::from(fragment.in_off));
                if delta < u64::from(fragment.len) {
                    return Ok(u64::from(fragment.out_off) + delta);
                }
                return Err(no_frag(in_off));
            }
        }
        // Only the final input fragment admits an end label, even if it
        // was deduplicated to an earlier offset in the output.
        let delta = in_off.wrapping_sub(u64::from(last.in_off));
        if delta <= u64::from(last.len) {
            return Ok(u64::from(last.out_off) + delta);
        }
        Err(no_frag(in_off))
    }
}

impl<'link> FragMap<'link> {
    pub fn new(
        storage: &'link LinkStorage,
        outsec: OutputSectionId,
        frags: &'link [MergeFrag],
        compact_bucket: bool,
    ) -> Self {
        Self::with_owner::<true>(storage, outsec, frags, compact_bucket)
    }

    pub fn alias(
        storage: &'link LinkStorage,
        outsec: OutputSectionId,
        frags: &'link [MergeFrag],
        compact_bucket: bool,
    ) -> Self {
        Self::with_owner::<false>(storage, outsec, frags, compact_bucket)
    }

    fn with_owner<const WHOLE_OWNER: bool>(
        storage: &'link LinkStorage,
        outsec: OutputSectionId,
        frags: &'link [MergeFrag],
        compact_bucket: bool,
    ) -> Self {
        assert!(!frags.is_empty(), "fragment maps require a fragment");
        FragMap {
            outsec,
            source: FragmentSource::Eager(frags),
            whole_owner: WHOLE_OWNER,
            compact_bucket,
            bucket: LinkBucket::new(storage),
        }
    }

    /// A map over a table finished on first use. `whole_owner` is false for
    /// a whole-section duplicate sharing the first occurrence's table.
    pub fn lazy(
        storage: &'link LinkStorage,
        outsec: OutputSectionId,
        frags: &'link LazyFrags<'link>,
        compact_bucket: bool,
        whole_owner: bool,
    ) -> Self {
        FragMap {
            outsec,
            source: FragmentSource::Lazy(frags),
            whole_owner,
            compact_bucket,
            bucket: LinkBucket::new(storage),
        }
    }

    /// The same map with its lazy lookup accelerator not yet built.
    pub fn duplicate(&self, storage: &'link LinkStorage) -> Self {
        FragMap {
            outsec: self.outsec,
            source: self.source,
            whole_owner: self.whole_owner,
            compact_bucket: self.compact_bucket,
            bucket: LinkBucket::new(storage),
        }
    }

    #[inline]
    pub fn owns_fragments(&self) -> bool {
        self.whole_owner
    }

    /// The number of fragments, without finishing a lazy table.
    #[inline]
    pub fn fragment_count(&self) -> usize {
        match self.source {
            FragmentSource::Eager(frags) => frags.len(),
            FragmentSource::Lazy(lazy) => lazy.len,
        }
    }

    /// The first fragment, without finishing a lazy table.
    #[inline]
    pub fn first_fragment(&self) -> Option<MergeFrag> {
        match self.source {
            FragmentSource::Lazy(lazy) => lazy.first,
            FragmentSource::Eager(frags) => frags.first().copied(),
        }
    }

    #[inline]
    pub fn fragments(&self) -> &'link [MergeFrag] {
        match self.source {
            FragmentSource::Lazy(lazy) => lazy.get(),
            FragmentSource::Eager(frags) => frags,
        }
    }

    #[inline]
    pub fn map_addr(&self, outsecs: &[OutputSection], in_off: u64) -> Result<u64> {
        Ok(outsecs[self.outsec].addr + self.map_offset(in_off)?)
    }

    /// `map_addr` without the section base, for callers that hoist the base.
    #[inline]
    pub fn map_offset(&self, in_off: u64) -> Result<u64> {
        self.prepare_lookup().map_offset(in_off)
    }

    /// Bind the radix and the fragment slice once for repeated relocations.
    #[inline]
    pub fn prepare_lookup(&self) -> PreparedFragments<'link> {
        self.bind(self.prepare_offset_map())
    }

    #[inline]
    pub fn prepare_offset_map(&self) -> PreparedOffsetMap<'link> {
        match (self.string_table(), self.bucket.get()) {
            (Some(starts), _) => starts.index().radix(),
            (None, Some(bucket)) => bucket,
            (None, None) => self.build_bucket(),
        }
    }

    #[inline]
    pub fn string_table(&self) -> Option<&dyn StringTable<'link>> {
        match self.source {
            FragmentSource::Lazy(lazy) => lazy.starts.as_deref(),
            FragmentSource::Eager(_) => None,
        }
    }

    #[inline]
    fn bind(&self, bucket: PreparedOffsetMap<'link>) -> PreparedFragments<'link> {
        PreparedFragments(match self.string_table() {
            Some(starts) => Lookup::Starts(starts.index().with_radix(bucket)),
            None => Lookup::Table { bucket, frags: self.fragments() },
        })
    }

    /// Use the radix from this map's `prepare_offset_map`. Prefer
    /// `prepare_lookup` to keep the radix paired with its fragment table.
    #[inline]
    pub fn map_offset_prepared(&self, bucket: PreparedOffsetMap<'link>, in_off: u64) -> Result<u64> {
        self.bind(bucket).map_offset(in_off)
    }

    #[cold]
    #[inline(never)]
    fn build_bucket(&self) -> PreparedOffsetMap<'link> {
        self.bucket.get_or_init(|storage| {
            let (frags, built) = match self.source {
                FragmentSource::Lazy(lazy) => lazy.frags.get(),
                FragmentSource::Eager(frags) => (frags, None),
            };
            if let Some(built) = built {
                return built;
            }
            let Some(last) = frags.last() else {
                return PreparedOffsetMap::EMPTY;
            };
            const RANGE: usize = 1 << 14;
            {
                let nb = (last.in_off as usize >> FRAG_BUCKET_SHIFT) + 1;
                // A large index is built in parallel ranges, each starting from a binary search.
                let workers = RadixWorkers::reserve(if nb >= 4 * RANGE { nb.div_ceil(RANGE) } else { 1 });
                let range = if workers.0 == 0 {
                    RANGE
                } else {
                    nb.div_ceil(workers.0 + 1).div_ceil(BLOCK_BUCKETS) * BLOCK_BUCKETS
                };
                if self.compact_bucket {
                    let nc = nb.div_ceil(BLOCK_BUCKETS);
                    let mut fine = vec![0u16; nb];
                    let mut coarse = vec![0u32; nc];
                    let fine_slots = fine.as_mut_slice();
                    let coarse_slots = coarse.as_mut_slice();
                    let fill = |first: usize, fine: &mut [u16], coarse: &mut [u32]| {
                        let mut cursor = cursor(frags, first, frags.len() >= nb * 8);
                        let mut base = 0usize;
                        for (offset, slot) in fine.iter_mut().enumerate() {
                            let bi = first + offset;
                            let fi = cursor(bi);
                            if bi.is_multiple_of(BLOCK_BUCKETS) {
                                base = fi;
                                coarse[offset / BLOCK_BUCKETS] = fi as u32;
                            }
                            let delta = fi - base;
                            // Each bucket spans 64 input bytes and a block spans 256
                            // buckets. Valid merge fragments start at distinct byte
                            // offsets, so even one-byte fragments contribute at most
                            // 16,384 indices within a block.
                            debug_assert!(delta <= u16::MAX as usize);
                            *slot = delta as u16;
                        }
                    };
                    if workers.0 != 0 {
                        std::thread::scope(|scope| {
                            let mut chunks =
                                fine_slots.chunks_mut(range).zip(coarse_slots.chunks_mut(range / BLOCK_BUCKETS));
                            let first = chunks.next().unwrap();
                            for (index, (fine, coarse)) in chunks.enumerate() {
                                bald_execution::threads::spawn_scoped(scope, move || {
                                    fill((index + 1) * range, fine, coarse)
                                });
                            }
                            fill(0, first.0, first.1);
                        });
                    } else {
                        fill(0, fine_slots, coarse_slots);
                    }
                    let fine = storage.retain(fine).as_slice();
                    let coarse = storage.retain(coarse).as_slice();
                    return PreparedOffsetMap::compact(fine, coarse);
                }
                let mut bucket = vec![0u32; nb];
                let slots = bucket.as_mut_slice();
                let fill = |first: usize, slots: &mut [u32]| {
                    let mut cursor = cursor(frags, first, frags.len() >= nb * 8);
                    for (offset, slot) in slots.iter_mut().enumerate() {
                        let fi = cursor(first + offset);
                        *slot = fi as u32;
                    }
                };
                if workers.0 != 0 {
                    std::thread::scope(|scope| {
                        let mut chunks = slots.chunks_mut(range);
                        let first = chunks.next().unwrap();
                        for (index, slots) in chunks.enumerate() {
                            bald_execution::threads::spawn_scoped(scope, move || fill((index + 1) * range, slots));
                        }
                        fill(0, first);
                    });
                } else {
                    fill(0, slots);
                }
                PreparedOffsetMap::wide(storage.retain(bucket).as_slice())
            }
        })
    }
}

// Rayon may steal another lookup while its current job holds this map's Once.
// Isolated fills cannot reenter it. Share one bounded auxiliary thread budget
// across maps, and let competing initializers fill serially rather than wait.
static RADIX_WORKERS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
struct RadixWorkers(usize);
impl RadixWorkers {
    fn reserve(ranges: usize) -> Self {
        use std::sync::atomic::Ordering::Relaxed;
        if ranges <= 1 {
            return Self(0);
        }
        let budget = rayon::current_num_threads().saturating_sub(1);
        let mut reserved = 0;
        if ranges > 1 {
            let _ = RADIX_WORKERS.try_update(Relaxed, Relaxed, |active| {
                reserved = ranges.saturating_sub(1).min(budget.saturating_sub(active));
                Some(active + reserved)
            });
        }
        Self(reserved)
    }
}
impl Drop for RadixWorkers {
    fn drop(&mut self) {
        if self.0 != 0 {
            RADIX_WORKERS.fetch_sub(self.0, std::sync::atomic::Ordering::Relaxed);
        }
    }
}

/// The fragment a walk of the buckets would reach just before bucket
/// `bucket`: the last starting at or before the previous bucket's start, or
/// the first fragment.
fn first_fragment(frags: &[MergeFrag], bucket: usize) -> usize {
    let Some(previous) = bucket.checked_sub(1) else {
        return 0;
    };
    let lim = (previous as u64) << FRAG_BUCKET_SHIFT;
    frags.partition_point(|f| u64::from(f.in_off) <= lim).saturating_sub(1)
}

/// Monotone cursor shared by the buckets in one output partition.
#[inline]
fn cursor(frags: &[MergeFrag], first: usize, dense: bool) -> impl FnMut(usize) -> usize + '_ {
    let mut fi = first_fragment(frags, first);
    let mut remaining = frags[fi + 1..].iter();
    // The sentinel lies above every bucket floor, including the last
    // bucket of a full-width input. A bucket with no new fragment only
    // has to compare its floor to this saved offset.
    let mut next = remaining.next().map_or(u64::MAX, |f| u64::from(f.in_off));
    move |bucket| {
        let lim = (bucket as u64) << FRAG_BUCKET_SHIFT;
        // For dense tables skip eight sorted offsets at once. The first
        // offset is already in next, so remaining[6] is the eighth.
        // nth(7) then loads the next candidate, if there is one.
        if dense {
            while remaining.as_slice().get(6).is_some_and(|f| u64::from(f.in_off) <= lim) {
                fi += 8;
                next = remaining.nth(7).map_or(u64::MAX, |f| u64::from(f.in_off));
            }
        }
        while next <= lim {
            fi += 1;
            next = remaining.next().map_or(u64::MAX, |f| u64::from(f.in_off));
        }
        fi
    }
}

#[cold]
#[inline(never)]
fn no_frag(in_off: u64) -> anyhow::Error {
    anyhow::anyhow!("reference to offset {in_off} does not fall inside any merge fragment")
}

#[cfg(target_pointer_width = "64")]
const _: [(); 88] = [(); std::mem::size_of::<OutputSection>()];

/// Give backend payloads the addresses of their shared output-section span.
pub fn place_combined(outsecs: &mut [OutputSection]) {
    for index in 0..outsecs.len() {
        if let Some(host) = outsecs[index].combined_host() {
            let within =
                if outsecs[index].inputs.combined_tail() { outsecs[host].size - outsecs[index].size } else { 0 };
            outsecs[index].addr = outsecs[host].addr + within;
            outsecs[index].lma = outsecs[host].lma + within;
            outsecs[index].offset = outsecs[host].offset + within;
        }
    }
}
