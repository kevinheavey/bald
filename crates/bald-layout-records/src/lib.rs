use bald_layout_merge_types::OutputSectionId;

pub mod relocations;
pub mod relr;

/// The finalized global records and their prefix of hidden or localized
/// symbols. Only the prefix contributes to the local count in sh_info.
/// No mutable access to the records survives the final partition.
pub struct GlobalSymbols<T> {
    records: Vec<T>,
    local_count: usize,
}

impl<T> Default for GlobalSymbols<T> {
    fn default() -> Self {
        Self { records: Vec::new(), local_count: 0 }
    }
}

impl<T> GlobalSymbols<T> {
    pub fn new(records: Vec<T>, local_count: usize) -> Option<Self> {
        (local_count <= records.len()).then_some(Self { records, local_count })
    }
    pub fn local_count(&self) -> usize {
        self.local_count
    }
}

impl<T> std::ops::Deref for GlobalSymbols<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        &self.records
    }
}

#[test]
fn global_symbol_prefix_is_bounded() {
    for locals in 0..=2 {
        let records = GlobalSymbols::new(vec![1, 2], locals).unwrap();
        assert_eq!(records.local_count(), locals);
        assert_eq!(&*records, &[1, 2]);
    }
    assert!(GlobalSymbols::<u8>::new(Vec::new(), 1).is_none());
}

/// Input indices parallel to local chunks and optional origins parallel to
/// global records. A synthetic chunk occupies one empty index slice.
pub struct RecordedOrigins<'link, T> {
    locals: Vec<&'link [u32]>,
    globals: Vec<Option<T>>,
}
impl<'link, T> RecordedOrigins<'link, T> {
    pub fn new(locals: Vec<&'link [u32]>, globals: Vec<Option<T>>, chunks: usize, records: usize) -> Option<Self> {
        (locals.len() == chunks && globals.len() == records).then_some(Self { locals, globals })
    }
    pub fn local_indices(&self, file: usize) -> &'link [u32] {
        self.locals.get(file).copied().unwrap_or_default()
    }
    pub fn globals(&self) -> &[Option<T>] {
        &self.globals
    }
    pub fn append_synthetic(&mut self) {
        self.locals.push(&[]);
    }
}

#[test]
fn origins_track_both_symbol_lists() {
    assert!(RecordedOrigins::<u32>::new(vec![], vec![], 0, 0).is_some());
    assert!(RecordedOrigins::<u32>::new(vec![&[]], vec![], 0, 0).is_none());
    assert!(RecordedOrigins::<u32>::new(vec![], vec![None], 0, 0).is_none());
    let mut origins = RecordedOrigins::new(vec![&[2]], vec![Some(7), None], 1, 2).unwrap();
    origins.append_synthetic();
    assert_eq!(origins.local_indices(0), &[2]);
    assert_eq!(origins.locals.len(), 2);
    assert!(origins.local_indices(1).is_empty());
    assert_eq!(origins.globals(), &[Some(7), None]);
    assert_eq!(size_of::<Option<RecordedOrigins<'_, u32>>>(), size_of::<(Vec<&[u32]>, Vec<Option<u32>>)>());
}

/// One merged GNU property, including the 16-byte AArch64 PAuth core identity.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct GnuProperty {
    kind: u32,
    value: u32,
    upper: u32,
    payload: Payload,
    /// Second 64-bit payload word for AArch64 PAuth core info.
    tail: u64,
}

// Keep the wire size in the existing 32-bit field and the derived sort
// order unchanged. Only constructors can select the payload width.
#[repr(u32)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Payload {
    Empty = 0,
    Word = 4,
    Wide = 8,
    Pair = 16,
}

impl GnuProperty {
    pub const NO_COPY_ON_PROTECTED: Self = Self { kind: 2, value: 0, upper: 0, payload: Payload::Empty, tail: 0 };
    pub const MEMORY_SEAL: Self = Self { kind: 3, ..Self::NO_COPY_ON_PROTECTED };
    pub const AARCH64_PAUTH: u32 = 0xc000_0001;

    pub const fn kind(&self) -> u32 {
        self.kind
    }

    /// Keep the full maximum during merging, even when writing ELF32.
    pub const fn stack(value: u64, elf32: bool) -> Self {
        Self {
            kind: 1,
            value: value as u32,
            upper: (value >> 32) as u32,
            payload: if elf32 { Payload::Word } else { Payload::Wide },
            tail: 0,
        }
    }

    pub const fn aarch64_pauth(platform: u64, version: u64) -> Self {
        Self {
            kind: Self::AARCH64_PAUTH,
            value: platform as u32,
            upper: (platform >> 32) as u32,
            payload: Payload::Pair,
            tail: version,
        }
    }

    #[inline]
    pub const fn payload_size(&self) -> u32 {
        self.payload as u32
    }

    #[inline]
    pub const fn first(&self) -> u64 {
        (self.upper as u64) << 32 | self.value as u64
    }

    #[inline]
    pub const fn words(&self) -> Option<(u64, u64)> {
        if matches!(self.payload, Payload::Pair) { Some((self.first(), self.tail)) } else { None }
    }

    #[inline]
    pub const fn word(kind: u32, value: u32) -> Option<Self> {
        // Processor-specific numbers can have different payloads. The
        // legacy x86 ISA_1_NEEDED shares its number with AArch64 PAuth.
        if kind <= Self::MEMORY_SEAL.kind {
            return None;
        }
        Some(Self { kind, value, upper: 0, payload: Payload::Word, tail: 0 })
    }

    /// Encode the record into its class-aligned, zero-padded output slice.
    pub fn encode_into(&self, out: &mut [u8], big: bool) {
        out.fill(0);
        let word = |value: u32| {
            if big { value.to_be_bytes() } else { value.to_le_bytes() }
        };
        out[..4].copy_from_slice(&word(self.kind));
        out[4..8].copy_from_slice(&word(self.payload_size()));
        let wide = |value: u64| if big { value.to_be_bytes() } else { value.to_le_bytes() };
        match self.payload {
            Payload::Empty => {}
            Payload::Word => out[8..12].copy_from_slice(&word(self.value)),
            Payload::Wide => out[8..16].copy_from_slice(&wide(self.first())),
            Payload::Pair => {
                out[8..16].copy_from_slice(&wide(self.first()));
                out[16..24].copy_from_slice(&wide(self.tail));
            }
        }
    }

    pub fn encoded_size(&self, elf32: bool) -> u64 {
        8 + u64::from(self.payload_size()).next_multiple_of(if elf32 { 4 } else { 8 })
    }
}

const _: [(); 24] = [(); std::mem::size_of::<GnuProperty>()];

/// One AArch64 range-extension veneer and its final branch target.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Veneer {
    pub address: u64,
    pub target: u64,
    /// The index of the output section holding it, or `u32::MAX` for the
    /// executable one at `address`. OVERLAY members share addresses, so a
    /// veneer in one is found by its section.
    section: u32,
}

impl Veneer {
    #[inline]
    pub const fn new(address: u64, target: u64) -> Self {
        Self { address, target, section: u32::MAX }
    }

    /// None selects the executable section containing this address.
    #[inline]
    pub const fn section(&self) -> Option<OutputSectionId> {
        if self.section == u32::MAX { None } else { Some(OutputSectionId::from_u32(self.section)) }
    }

    /// This veneer, held by output section `section`.
    ///
    /// # Panics
    /// If the index cannot be represented separately from the absent marker.
    #[inline]
    #[must_use]
    pub const fn in_section(self, section: OutputSectionId) -> Self {
        assert!(section.get() != u32::MAX, "veneer section index is not representable");
        Self { section: section.get(), ..self }
    }
}

const _: [(); 24] = [(); std::mem::size_of::<Veneer>()];

/// One contiguous run of ELF note sections emitted as a PT_NOTE segment.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NoteSegment {
    pub offset: bald_address_domains::FileOffset,
    pub address: u64,
    pub size: u64,
    pub align: u64,
}

impl NoteSegment {
    #[inline]
    pub const fn new(offset: bald_address_domains::FileOffset, address: u64, size: u64, align: u64) -> Self {
        Self { offset, address, size, align }
    }
}

const _: [(); 32] = [(); std::mem::size_of::<NoteSegment>()];
